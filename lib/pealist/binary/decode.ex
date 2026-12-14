defmodule Pealist.Binary.Decode do
  @moduledoc """
  Total Apple binary (`bplist00`) property list decoder with explicit depth
  limits, active-ancestor cycle detection, and decoded node budgets.
  """

  alias Pealist.Binary.Trailer
  alias Pealist.Data
  alias Pealist.Date
  alias Pealist.DecodeOptions
  alias Pealist.Dict
  alias Pealist.Internal.Bytes
  alias Pealist.Internal.Utf16
  alias Pealist.Uid

  @magic_header "bplist00"
  @header_size 8
  @trailer_size 32
  @min_file_size 40
  @pow2_64 18_446_744_073_709_551_616

  @spec magic_header() :: binary()
  def magic_header, do: @magic_header

  @spec parse_trailer(binary()) :: {:ok, Trailer.t()} | {:error, Pealist.Error.decode_error()}
  def parse_trailer(bytes) when is_binary(bytes) do
    sz = byte_size(bytes)

    with :ok <- check_header(bytes, sz) do
      t_start = sz - @trailer_size

      <<_::binary-size(t_start), _unused::binary-size(5), sort_version::8, offset_int_size::8,
        object_ref_size::8, num_objects::big-unsigned-integer-size(64),
        top_object::big-unsigned-integer-size(64),
        offset_table_offset::big-unsigned-integer-size(64)>> = bytes

      trailer = %Trailer{
        sort_version: sort_version,
        offset_int_size: offset_int_size,
        object_ref_size: object_ref_size,
        num_objects: num_objects,
        top_object: top_object,
        offset_table_offset: offset_table_offset
      }

      validate_trailer(trailer, t_start)
    end
  end

  defp check_header(_bytes, sz) when sz < @min_file_size do
    {:error,
     {:invalid_header,
      "input too small (" <>
        Integer.to_string(sz) <> " bytes; minimum is " <> Integer.to_string(@min_file_size) <> ")"}}
  end

  defp check_header(<<@magic_header, _::binary>>, _sz), do: :ok

  defp check_header(_bytes, _sz) do
    {:error, {:invalid_header, "expected 'bplist00' header"}}
  end

  defp validate_trailer(%Trailer{} = trailer, t_start) do
    offset_table_end = trailer.offset_table_offset + trailer.num_objects * trailer.offset_int_size

    cond do
      trailer.offset_int_size not in 1..8 ->
        {:error,
         {:invalid_trailer,
          "invalid offsetIntSize " <> Integer.to_string(trailer.offset_int_size)}}

      trailer.object_ref_size not in 1..8 ->
        {:error,
         {:invalid_trailer,
          "invalid objectRefSize " <> Integer.to_string(trailer.object_ref_size)}}

      trailer.num_objects == 0 ->
        {:error, {:invalid_trailer, "numObjects must be > 0"}}

      trailer.top_object >= trailer.num_objects ->
        {:error,
         {:invalid_trailer,
          "topObject " <>
            Integer.to_string(trailer.top_object) <>
            " >= numObjects " <> Integer.to_string(trailer.num_objects)}}

      trailer.offset_table_offset < @header_size ->
        {:error, {:invalid_trailer, "offsetTableOffset overlaps header"}}

      offset_table_end > t_start ->
        {:error, {:invalid_trailer, "offset table exceeds trailer start"}}

      true ->
        {:ok, trailer}
    end
  end

  @spec decode(binary(), DecodeOptions.t()) ::
          {:ok, term()} | {:error, Pealist.Error.decode_error()}
  def decode(bytes, %DecodeOptions{} = opts \\ %DecodeOptions{}) when is_binary(bytes) do
    with {:ok, trailer} <- parse_trailer(bytes),
         ctx = %{bytes: bytes, trailer: trailer, opts: opts, limit: trailer.offset_table_offset},
         {:ok, value, _nodes_left} <-
           decode_object(ctx, opts.max_depth, [], trailer.top_object, opts.max_nodes) do
      {:ok, value}
    end
  end

  defp read_object_offset(_bytes, %Trailer{num_objects: num}, obj_idx)
       when obj_idx < 0 or obj_idx >= num do
    {:error, {:invalid_object_ref, obj_idx, num}}
  end

  defp read_object_offset(bytes, %Trailer{} = trailer, obj_idx) do
    entry_pos = trailer.offset_table_offset + obj_idx * trailer.offset_int_size

    with {:ok, off} <- Bytes.read_uint_be(bytes, entry_pos, trailer.offset_int_size) do
      validate_object_offset(off, trailer.offset_table_offset)
    end
  end

  defp validate_object_offset(off, limit) when off < @header_size or off >= limit do
    {:error, {:invalid_offset, off, limit}}
  end

  defp validate_object_offset(off, _limit), do: {:ok, off}

  defp read_length(_bytes, pos, low_nibble, _limit) when low_nibble < 15 do
    {:ok, low_nibble, pos}
  end

  defp read_length(_bytes, pos, 15, limit) when pos >= limit do
    {:error, {:unexpected_eof, pos, "bplist00 extended length marker"}}
  end

  defp read_length(bytes, pos, 15, limit) do
    <<_::binary-size(pos), hi::4, exp::4, _::binary>> = bytes
    read_extended_length(bytes, pos, hi, exp, limit)
  end

  defp read_extended_length(_bytes, pos, hi, _exp, _limit) when hi != 1 do
    {:error, {:invalid_integer, pos, "expected 0x1n extended length marker"}}
  end

  defp read_extended_length(_bytes, pos, 1, exp, _limit) when exp > 4 do
    {:error,
     {:invalid_integer, pos,
      "extended length exponent " <> Integer.to_string(exp) <> " out of range 0..4"}}
  end

  defp read_extended_length(bytes, pos, 1, exp, limit) do
    byte_count = Bitwise.bsl(1, exp)
    payload_pos = pos + 1

    with {:ok, payload} <-
           slice_checked(
             bytes,
             payload_pos,
             byte_count,
             limit,
             "bplist00 extended length payload"
           ),
         {:ok, v} <- Bytes.decode_plist_int(payload, byte_count) do
      validate_nonneg_length(v, payload_pos, payload_pos + byte_count)
    end
  end

  defp validate_nonneg_length(v, pos, _next_pos) when v < 0 do
    {:error, {:invalid_integer, pos, "negative extended length " <> Integer.to_string(v)}}
  end

  defp validate_nonneg_length(v, _pos, next_pos), do: {:ok, v, next_pos}

  defp slice_checked(_bytes, pos, len, limit, label) when pos + len > limit do
    {:error, {:unexpected_eof, pos, label}}
  end

  defp slice_checked(bytes, pos, len, _limit, _label) do
    <<_::binary-size(pos), slice::binary-size(len), _::binary>> = bytes
    {:ok, slice}
  end

  defp read_refs(bytes, %Trailer{} = trailer, pos, count) do
    total_bytes = count * trailer.object_ref_size

    if pos + total_bytes > trailer.offset_table_offset do
      {:error, {:unexpected_eof, pos, "bplist00 object reference array"}}
    else
      <<_::binary-size(pos), refs_bin::binary-size(total_bytes), _::binary>> = bytes
      read_refs_loop(refs_bin, trailer.object_ref_size, trailer.num_objects, [])
    end
  end

  defp read_refs_loop(<<>>, _ref_size, _num_objects, acc), do: {:ok, :lists.reverse(acc)}

  defp read_refs_loop(<<ref::big-unsigned-integer-size(8), rest::binary>>, 1, num_objects, acc),
    do: push_ref(ref, rest, 1, num_objects, acc)

  defp read_refs_loop(<<ref::big-unsigned-integer-size(16), rest::binary>>, 2, num_objects, acc),
    do: push_ref(ref, rest, 2, num_objects, acc)

  defp read_refs_loop(<<ref::big-unsigned-integer-size(24), rest::binary>>, 3, num_objects, acc),
    do: push_ref(ref, rest, 3, num_objects, acc)

  defp read_refs_loop(<<ref::big-unsigned-integer-size(32), rest::binary>>, 4, num_objects, acc),
    do: push_ref(ref, rest, 4, num_objects, acc)

  defp read_refs_loop(<<ref::big-unsigned-integer-size(40), rest::binary>>, 5, num_objects, acc),
    do: push_ref(ref, rest, 5, num_objects, acc)

  defp read_refs_loop(<<ref::big-unsigned-integer-size(48), rest::binary>>, 6, num_objects, acc),
    do: push_ref(ref, rest, 6, num_objects, acc)

  defp read_refs_loop(<<ref::big-unsigned-integer-size(56), rest::binary>>, 7, num_objects, acc),
    do: push_ref(ref, rest, 7, num_objects, acc)

  defp read_refs_loop(<<ref::big-unsigned-integer-size(64), rest::binary>>, 8, num_objects, acc),
    do: push_ref(ref, rest, 8, num_objects, acc)

  defp push_ref(ref, _rest, _ref_size, num_objects, _acc) when ref >= num_objects do
    {:error, {:invalid_object_ref, ref, num_objects}}
  end

  defp push_ref(ref, rest, ref_size, num_objects, acc) do
    read_refs_loop(rest, ref_size, num_objects, [ref | acc])
  end

  defp decode_object(%{opts: opts}, _depth, _active, _obj_idx, nodes_left)
       when nodes_left <= 0 do
    {:error, {:max_nodes_exceeded, opts.max_nodes}}
  end

  defp decode_object(ctx, depth, active, obj_idx, nodes_left) do
    if :lists.member(obj_idx, active) do
      {:error, {:cycle_detected, obj_idx}}
    else
      with {:ok, off} <- read_object_offset(ctx.bytes, ctx.trailer, obj_idx) do
        <<_::binary-size(off), hi::4, lo::4, _::binary>> = ctx.bytes
        state = %{depth: depth, active: active, obj_idx: obj_idx, nodes: nodes_left - 1}
        decode_by_marker(hi, lo, ctx, off, state)
      end
    end
  end

  defp decode_by_marker(10, _lo, %{opts: opts}, _off, %{depth: 0}),
    do: {:error, {:max_depth_exceeded, opts.max_depth}}

  defp decode_by_marker(10, lo, ctx, off, state) do
    with {:ok, count, data_pos} <- read_length(ctx.bytes, off + 1, lo, ctx.limit),
         {:ok, refs} <- read_refs(ctx.bytes, ctx.trailer, data_pos, count) do
      decode_ref_list(ctx, state.depth - 1, [state.obj_idx | state.active], refs, state.nodes, [])
    end
  end

  defp decode_by_marker(13, _lo, %{opts: opts}, _off, %{depth: 0}),
    do: {:error, {:max_depth_exceeded, opts.max_depth}}

  defp decode_by_marker(13, lo, ctx, off, state) do
    with {:ok, count, data_pos} <- read_length(ctx.bytes, off + 1, lo, ctx.limit),
         keys_bytes = count * ctx.trailer.object_ref_size,
         :ok <- check_dict_refs_bounds(data_pos, keys_bytes, ctx.limit),
         {:ok, key_refs} <- read_refs(ctx.bytes, ctx.trailer, data_pos, count),
         {:ok, val_refs} <- read_refs(ctx.bytes, ctx.trailer, data_pos + keys_bytes, count),
         child_state = %{
           depth: state.depth - 1,
           active: [state.obj_idx | state.active],
           dict_off: off
         },
         {:ok, entries, nodes_after} <-
           decode_dict_pairs(ctx, child_state, key_refs, val_refs, state.nodes, []),
         {:ok, dict_val} <- Dict.build(entries, ctx.opts.duplicate_keys, ctx.opts.dict_format) do
      {:ok, dict_val, nodes_after}
    end
  end

  defp decode_by_marker(hi, lo, ctx, off, %{nodes: nodes}) do
    decode_scalar_marker(hi, lo, ctx, off, nodes)
  end

  defp decode_scalar_marker(0, 8, _ctx, _off, nodes), do: {:ok, false, nodes}
  defp decode_scalar_marker(0, 9, _ctx, _off, nodes), do: {:ok, true, nodes}

  defp decode_scalar_marker(0, 0, _ctx, off, _nodes),
    do: {:error, {:unsupported_object, off, "null (0x00)"}}

  defp decode_scalar_marker(0, 15, _ctx, off, _nodes),
    do: {:error, {:unsupported_object, off, "fill (0x0F)"}}

  defp decode_scalar_marker(0, lo, _ctx, off, _nodes),
    do: {:error, {:unknown_marker, off, lo}}

  defp decode_scalar_marker(1, lo, _ctx, off, _nodes) when lo > 4 do
    {:error,
     {:invalid_integer, off,
      "integer exponent " <> Integer.to_string(lo) <> " exceeds 16-byte maximum"}}
  end

  defp decode_scalar_marker(1, lo, ctx, off, nodes) do
    byte_count = Bitwise.bsl(1, lo)

    with {:ok, payload} <-
           slice_checked(ctx.bytes, off + 1, byte_count, ctx.limit, "bplist00 integer payload"),
         {:ok, v} <- Bytes.decode_plist_int(payload, byte_count) do
      {:ok, v, nodes}
    end
  end

  defp decode_scalar_marker(2, 2, ctx, off, nodes) do
    with {:ok, payload} <- slice_checked(ctx.bytes, off + 1, 4, ctx.limit, "bplist00 float32"),
         {:ok, val} <- Bytes.decode_float32_be(payload) do
      {:ok, val, nodes}
    end
  end

  defp decode_scalar_marker(2, 3, ctx, off, nodes) do
    with {:ok, payload} <- slice_checked(ctx.bytes, off + 1, 8, ctx.limit, "bplist00 float64"),
         {:ok, val} <- Bytes.decode_float64_be(payload) do
      {:ok, val, nodes}
    end
  end

  defp decode_scalar_marker(2, lo, _ctx, off, _nodes),
    do:
      {:error, {:invalid_float, off, "unsupported real size exponent " <> Integer.to_string(lo)}}

  defp decode_scalar_marker(3, 3, ctx, off, nodes) do
    with {:ok, payload} <-
           slice_checked(ctx.bytes, off + 1, 8, ctx.limit, "bplist00 date payload"),
         {:ok, secs} <- Bytes.decode_date_secs64_be(payload) do
      {:ok, %Date{seconds_since_2001: secs}, nodes}
    end
  end

  defp decode_scalar_marker(3, lo, _ctx, off, _nodes),
    do:
      {:error,
       {:invalid_date, off, "expected date marker 0x33, got 0x3" <> Integer.to_string(lo, 16)}}

  defp decode_scalar_marker(4, lo, ctx, off, nodes) do
    with {:ok, len, data_pos} <- read_length(ctx.bytes, off + 1, lo, ctx.limit),
         {:ok, payload} <-
           slice_checked(ctx.bytes, data_pos, len, ctx.limit, "bplist00 data payload") do
      {:ok, %Data{bytes: payload}, nodes}
    end
  end

  defp decode_scalar_marker(5, lo, ctx, off, nodes) do
    with {:ok, len, data_pos} <- read_length(ctx.bytes, off + 1, lo, ctx.limit),
         {:ok, payload} <-
           slice_checked(ctx.bytes, data_pos, len, ctx.limit, "bplist00 ASCII string"),
         {:ok, str} <- Utf16.decode_ascii(payload, data_pos) do
      {:ok, str, nodes}
    end
  end

  defp decode_scalar_marker(6, lo, ctx, off, nodes) do
    with {:ok, code_units, data_pos} <- read_length(ctx.bytes, off + 1, lo, ctx.limit),
         {:ok, payload} <-
           slice_checked(
             ctx.bytes,
             data_pos,
             code_units * 2,
             ctx.limit,
             "bplist00 UTF-16BE string"
           ),
         {:ok, str} <- Utf16.decode_be(payload, data_pos) do
      {:ok, str, nodes}
    end
  end

  defp decode_scalar_marker(7, lo, ctx, off, nodes) do
    with {:ok, len, data_pos} <- read_length(ctx.bytes, off + 1, lo, ctx.limit),
         {:ok, slice} <-
           slice_checked(ctx.bytes, data_pos, len, ctx.limit, "bplist00 UTF-8 string"),
         :ok <- validate_utf8(slice, data_pos) do
      {:ok, slice, nodes}
    end
  end

  defp decode_scalar_marker(8, lo, ctx, off, nodes) do
    byte_count = lo + 1

    with {:ok, _payload} <-
           slice_checked(ctx.bytes, off + 1, byte_count, ctx.limit, "bplist00 UID payload"),
         {:ok, v} <- Bytes.read_uint_be(ctx.bytes, off + 1, byte_count),
         :ok <- validate_uid(v, off + 1) do
      {:ok, %Uid{value: v}, nodes}
    end
  end

  defp decode_scalar_marker(12, _lo, _ctx, off, _nodes),
    do: {:error, {:unsupported_object, off, "set (0xCn)"}}

  defp decode_scalar_marker(hi, lo, _ctx, off, _nodes),
    do: {:error, {:unknown_marker, off, hi * 16 + lo}}

  defp validate_utf8(slice, data_pos) do
    if Utf16.valid_utf8?(slice) do
      :ok
    else
      {:error, {:invalid_string, data_pos, "invalid UTF-8 in bplist00 UTF-8 string"}}
    end
  end

  defp validate_uid(v, pos) when v >= @pow2_64 do
    {:error, {:invalid_integer, pos, "UID value exceeds 64-bit unsigned range"}}
  end

  defp validate_uid(_v, _pos), do: :ok

  defp check_dict_refs_bounds(data_pos, keys_bytes, limit)
       when data_pos + 2 * keys_bytes > limit do
    {:error, {:unexpected_eof, data_pos, "bplist00 dict references"}}
  end

  defp check_dict_refs_bounds(_data_pos, _keys_bytes, _limit), do: :ok

  defp decode_ref_list(_ctx, _depth, _active, [], nodes, acc),
    do: {:ok, :lists.reverse(acc), nodes}

  defp decode_ref_list(ctx, depth, active, [ref | rest], nodes, acc) do
    with {:ok, val, next_nodes} <- decode_object(ctx, depth, active, ref, nodes) do
      decode_ref_list(ctx, depth, active, rest, next_nodes, [val | acc])
    end
  end

  defp decode_dict_pairs(_ctx, _state, [], [], nodes, acc),
    do: {:ok, :lists.reverse(acc), nodes}

  defp decode_dict_pairs(ctx, state, [kr | krest], [vr | vrest], nodes, acc) do
    with {:ok, key_val, n1} <- decode_object(ctx, state.depth, state.active, kr, nodes),
         :ok <- ensure_string_key(key_val, state.dict_off),
         {:ok, val, n2} <- decode_object(ctx, state.depth, state.active, vr, n1) do
      decode_dict_pairs(ctx, state, krest, vrest, n2, [{key_val, val} | acc])
    end
  end

  defp ensure_string_key(key, _dict_off) when is_binary(key), do: :ok
  defp ensure_string_key(_key, dict_off), do: {:error, {:non_string_dict_key, dict_off}}
end
