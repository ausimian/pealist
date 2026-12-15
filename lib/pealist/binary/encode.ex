defmodule Pealist.Binary.Encode do
  @moduledoc """
  Apple binary (`bplist00`) property list encoder with bit-exact value-based
  object interning/deduplication and minimal width selection.
  """

  alias Pealist.Data
  alias Pealist.Date
  alias Pealist.Dict
  alias Pealist.EncodeOptions
  alias Pealist.Encoder
  alias Pealist.Internal.Bytes
  alias Pealist.Internal.Utf16
  alias Pealist.Real
  alias Pealist.Uid

  @magic_header "bplist00"
  @header_size 8
  @pow2_64 18_446_744_073_709_551_616

  @spec encode(term(), EncodeOptions.t()) ::
          {:ok, binary()} | {:error, Pealist.Error.encode_error()}
  def encode(val, %EncodeOptions{} = opts \\ %EncodeOptions{}) do
    with {:ok, top_idx, objects_rev, count, _table} <- flatten(val, opts, [], 0, %{}),
         {:ok, ref_width} <- min_width_or_error(count, :too_many_objects),
         objects = :lists.reverse(objects_rev),
         {:ok, body_chunks, offsets, offset_table_offset} <-
           encode_objects(objects, ref_width, @header_size, [], []),
         {:ok, offset_width} <- min_width_or_error(offset_table_offset, :offset_overflow) do
      offset_table = encode_uint_list(offsets, offset_width, [])

      trailer =
        <<0::48, offset_width::8, ref_width::8, count::big-unsigned-integer-size(64),
          top_idx::big-unsigned-integer-size(64),
          offset_table_offset::big-unsigned-integer-size(64)>>

      {:ok, :erlang.iolist_to_binary([@magic_header, body_chunks, offset_table, trailer])}
    end
  end

  defp min_width_or_error(n, error_tag) do
    case Bytes.min_width_1248(n) do
      {:ok, width} -> {:ok, width}
      :error -> {:error, {error_tag, n}}
    end
  end

  defp intern(obj, true, objs_rev, count, table) do
    case Map.fetch(table, obj) do
      {:ok, idx} -> {:ok, idx, objs_rev, count, table}
      :error -> {:ok, count, [obj | objs_rev], count + 1, Map.put(table, obj, count)}
    end
  end

  defp intern(obj, false, objs_rev, count, table) do
    {:ok, count, [obj | objs_rev], count + 1, table}
  end

  defp flatten(val, opts, objs_rev, count, table) do
    val
    |> Encoder.to_plist()
    |> flatten_value(opts, objs_rev, count, table)
  end

  defp flatten_value(val, opts, objs_rev, count, table) when is_boolean(val) do
    intern({:bool, val}, opts.deduplicate, objs_rev, count, table)
  end

  defp flatten_value(val, opts, objs_rev, count, table) when is_integer(val) do
    intern({:int, val}, opts.deduplicate, objs_rev, count, table)
  end

  defp flatten_value(val, opts, objs_rev, count, table) when is_float(val) do
    intern({:real, Bytes.encode_real64_be(val)}, opts.deduplicate, objs_rev, count, table)
  end

  defp flatten_value(%Real{value: v} = val, opts, objs_rev, count, table) do
    if is_float(v) or v in [:nan, :infinity, :neg_infinity] do
      intern({:real, Bytes.encode_real64_be(val)}, opts.deduplicate, objs_rev, count, table)
    else
      {:error, {:unsupported_value, val}}
    end
  end

  defp flatten_value(%Date{seconds_since_2001: secs}, opts, objs_rev, count, table) do
    if is_float(secs) or secs in [:infinity, :neg_infinity, :nan] do
      intern({:date, Bytes.encode_date_secs64_be(secs)}, opts.deduplicate, objs_rev, count, table)
    else
      {:error, {:invalid_date, secs, "invalid date timestamp"}}
    end
  end

  defp flatten_value(%Data{bytes: bs} = val, opts, objs_rev, count, table) do
    if is_binary(bs) do
      intern({:data, bs}, opts.deduplicate, objs_rev, count, table)
    else
      {:error, {:unsupported_value, val}}
    end
  end

  defp flatten_value(%Uid{value: u}, opts, objs_rev, count, table)
       when is_integer(u) and u >= 0 and u < @pow2_64 do
    intern({:uid, u}, opts.deduplicate, objs_rev, count, table)
  end

  defp flatten_value(%Uid{value: u}, _opts, _objs_rev, _count, _table) do
    {:error, {:uid_out_of_range, u}}
  end

  defp flatten_value(val, opts, objs_rev, count, table) when is_binary(val) do
    intern({:string, val}, opts.deduplicate, objs_rev, count, table)
  end

  defp flatten_value(val, opts, objs_rev, count, table) when is_list(val) do
    with {:ok, refs, o1, c1, t1} <- flatten_list(val, val, opts, objs_rev, count, table, []) do
      intern({:array, refs}, opts.deduplicate, o1, c1, t1)
    end
  end

  defp flatten_value(val, opts, objs_rev, count, table) when is_map(val) do
    entries = Dict.to_entries(val, opts.sort_dict_keys)

    with {:ok, key_refs, val_refs, o1, c1, t1} <-
           flatten_entries(entries, opts, objs_rev, count, table, [], []) do
      intern({:dict, key_refs, val_refs}, opts.deduplicate, o1, c1, t1)
    end
  end

  defp flatten_value(val, _opts, _objs_rev, _count, _table) do
    {:error, {:unsupported_value, val}}
  end

  defp flatten_list([], _orig, _opts, objs_rev, count, table, acc),
    do: {:ok, :lists.reverse(acc), objs_rev, count, table}

  defp flatten_list([v | rest], orig, opts, objs_rev, count, table, acc) do
    with {:ok, ref, o1, c1, t1} <- flatten(v, opts, objs_rev, count, table) do
      flatten_list(rest, orig, opts, o1, c1, t1, [ref | acc])
    end
  end

  defp flatten_list(_improper_tail, orig, _opts, _objs_rev, _count, _table, _acc),
    do: {:error, {:unsupported_value, orig}}

  defp flatten_entries([], _opts, objs_rev, count, table, ks, vs),
    do: {:ok, :lists.reverse(ks), :lists.reverse(vs), objs_rev, count, table}

  defp flatten_entries([{k, v} | rest], opts, objs_rev, count, table, ks, vs)
       when is_binary(k) do
    with {:ok, kr, o1, c1, t1} <- intern({:string, k}, opts.deduplicate, objs_rev, count, table),
         {:ok, vr, o2, c2, t2} <- flatten(v, opts, o1, c1, t1) do
      flatten_entries(rest, opts, o2, c2, t2, [kr | ks], [vr | vs])
    end
  end

  defp flatten_entries([{k, _v} | _rest], _opts, _o, _c, _t, _ks, _vs),
    do: {:error, {:unsupported_value, k}}

  defp encode_objects([], _ref_width, cursor, chunks_rev, offsets_rev),
    do: {:ok, :lists.reverse(chunks_rev), :lists.reverse(offsets_rev), cursor}

  defp encode_objects([obj | rest], ref_width, cursor, chunks_rev, offsets_rev) do
    with {:ok, bin} <- encode_flat_obj(obj, ref_width) do
      encode_objects(
        rest,
        ref_width,
        cursor + byte_size(bin),
        [bin | chunks_rev],
        [cursor | offsets_rev]
      )
    end
  end

  defp encode_marker_len(high_tag, len) when len < 15 do
    {:ok, <<Bitwise.bor(high_tag, len)::8>>}
  end

  defp encode_marker_len(high_tag, len) do
    with {:ok, len_bin} <- Bytes.encode_plist_int(len) do
      {:ok, <<Bitwise.bor(high_tag, 0x0F)::8, len_bin::binary>>}
    end
  end

  defp encode_flat_obj({:bool, false}, _ref_width), do: {:ok, <<0x08>>}
  defp encode_flat_obj({:bool, true}, _ref_width), do: {:ok, <<0x09>>}
  defp encode_flat_obj({:int, v}, _ref_width), do: Bytes.encode_plist_int(v)
  defp encode_flat_obj({:real, bits}, _ref_width), do: {:ok, <<0x23, bits::binary>>}
  defp encode_flat_obj({:date, bits}, _ref_width), do: {:ok, <<0x33, bits::binary>>}

  defp encode_flat_obj({:data, bs}, _ref_width) do
    with {:ok, hdr} <- encode_marker_len(0x40, byte_size(bs)) do
      {:ok, <<hdr::binary, bs::binary>>}
    end
  end

  defp encode_flat_obj({:string, s}, _ref_width) do
    cond do
      Utf16.ascii?(s) ->
        with {:ok, hdr} <- encode_marker_len(0x50, byte_size(s)) do
          {:ok, <<hdr::binary, s::binary>>}
        end

      Utf16.valid_utf8?(s) ->
        {code_units, utf16_bytes} = Utf16.encode_be(s)

        with {:ok, hdr} <- encode_marker_len(0x60, code_units) do
          {:ok, <<hdr::binary, utf16_bytes::binary>>}
        end

      true ->
        {:error, {:invalid_utf8, s}}
    end
  end

  defp encode_flat_obj({:uid, u}, _ref_width) do
    w = Bytes.min_uid_width(u)
    marker = Bitwise.bor(0x80, w - 1)
    {:ok, <<marker::8, Bytes.encode_uint_be(u, w)::binary>>}
  end

  defp encode_flat_obj({:array, refs}, ref_width) do
    with {:ok, hdr} <- encode_marker_len(0xA0, length(refs)) do
      body = encode_uint_list(refs, ref_width, [])
      {:ok, <<hdr::binary, body::binary>>}
    end
  end

  defp encode_flat_obj({:dict, key_refs, val_refs}, ref_width) do
    with {:ok, hdr} <- encode_marker_len(0xD0, length(key_refs)) do
      k_body = encode_uint_list(key_refs, ref_width, [])
      v_body = encode_uint_list(val_refs, ref_width, [])
      {:ok, <<hdr::binary, k_body::binary, v_body::binary>>}
    end
  end

  defp encode_uint_list([], _width, acc),
    do: acc |> :lists.reverse() |> :erlang.iolist_to_binary()

  defp encode_uint_list([n | rest], width, acc) do
    encode_uint_list(rest, width, [Bytes.encode_uint_be(n, width) | acc])
  end
end
