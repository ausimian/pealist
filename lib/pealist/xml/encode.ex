defmodule Pealist.Xml.Encode do
  @moduledoc """
  Apple XML (`plist 1.0`) property list encoder.
  """

  alias Pealist.{Data, Date, Dict, EncodeOptions, Encoder, Real, Uid}
  alias Pealist.Internal.{Base64, Iso8601}

  @xml_header_pretty """
  <?xml version="1.0" encoding="UTF-8"?>
  <!DOCTYPE plist PUBLIC "-//Apple//DTD PLIST 1.0//EN" "http://www.apple.com/DTDs/PropertyList-1.0.dtd">
  <plist version="1.0">
  """

  @xml_header_compact ~s(<?xml version="1.0" encoding="UTF-8"?><!DOCTYPE plist PUBLIC "-//Apple//DTD PLIST 1.0//EN" "http://www.apple.com/DTDs/PropertyList-1.0.dtd"><plist version="1.0">)
  @pow2_64 18_446_744_073_709_551_616

  @spec valid_xml_char?(non_neg_integer()) :: boolean()
  def valid_xml_char?(cp) do
    cp in [0x09, 0x0A, 0x0D] or
      (cp >= 0x20 and cp <= 0xD7FF) or
      (cp >= 0xE000 and cp <= 0xFFFD) or
      (cp >= 0x10000 and cp <= 0x10FFFF)
  end

  @spec escape_xml_text(String.t()) ::
          {:ok, String.t()}
          | {:error, {:invalid_xml_char, non_neg_integer()} | {:invalid_utf8, binary()}}
  def escape_xml_text(s) when is_binary(s), do: escape_loop(s, s, [])

  defp escape_loop(<<>>, _orig, acc),
    do: {:ok, acc |> :lists.reverse() |> :erlang.iolist_to_binary()}

  defp escape_loop(<<cp::utf8, rest::binary>>, orig, acc) do
    if valid_xml_char?(cp) do
      chunk =
        case cp do
          ?& -> "&amp;"
          ?< -> "&lt;"
          ?> -> "&gt;"
          ?\r -> "&#xD;"
          _ -> <<cp::utf8>>
        end

      escape_loop(rest, orig, [chunk | acc])
    else
      {:error, {:invalid_xml_char, cp}}
    end
  end

  defp escape_loop(_invalid, orig, _acc), do: {:error, {:invalid_utf8, orig}}

  @spec encode(term(), EncodeOptions.t()) ::
          {:ok, String.t()} | {:error, Pealist.Error.encode_error()}
  def encode(val, %EncodeOptions{} = opts \\ %EncodeOptions{}) do
    header = if opts.pretty, do: @xml_header_pretty, else: @xml_header_compact
    footer = if opts.pretty, do: "</plist>\n", else: "</plist>"

    with {:ok, body} <- write_value(val, opts, 0) do
      {:ok, :erlang.iolist_to_binary([header, body, footer])}
    end
  end

  defp indent(true, depth), do: String.duplicate("\t", depth)
  defp indent(false, _depth), do: ""

  defp format_real(%Real{value: :nan}), do: "nan"
  defp format_real(%Real{value: :infinity}), do: "inf"
  defp format_real(%Real{value: :neg_infinity}), do: "-inf"
  defp format_real(%Real{value: f}) when is_float(f), do: format_float(f)
  defp format_real(f) when is_float(f), do: format_float(f)

  defp format_float(f) do
    case <<f::big-float-size(64)>> do
      <<1::1, 0::63>> -> "-0.0"
      <<0::64>> -> "0.0"
      _ -> :erlang.float_to_binary(f, [:short])
    end
  end

  defp write_value(val, opts, depth) do
    ind = indent(opts.pretty, depth)
    nl = if opts.pretty, do: "\n", else: ""

    val
    |> Encoder.to_plist()
    |> write_plist_value(opts, depth, ind, nl)
  end

  defp write_plist_value(true, _opts, _depth, ind, nl), do: {:ok, [ind, "<true/>", nl]}
  defp write_plist_value(false, _opts, _depth, ind, nl), do: {:ok, [ind, "<false/>", nl]}

  defp write_plist_value(val, _opts, _depth, ind, nl) when is_integer(val) do
    {:ok, [ind, "<integer>", Integer.to_string(val), "</integer>", nl]}
  end

  defp write_plist_value(val, _opts, _depth, ind, nl) when is_float(val) do
    {:ok, [ind, "<real>", format_real(val), "</real>", nl]}
  end

  defp write_plist_value(%Real{value: v} = val, _opts, _depth, ind, nl) do
    if is_float(v) or v in [:nan, :infinity, :neg_infinity] do
      {:ok, [ind, "<real>", format_real(val), "</real>", nl]}
    else
      {:error, {:unsupported_value, val}}
    end
  end

  defp write_plist_value(val, _opts, _depth, ind, nl) when is_binary(val) do
    with {:ok, esc} <- escape_xml_text(val) do
      {:ok, [ind, "<string>", esc, "</string>", nl]}
    end
  end

  defp write_plist_value(%Date{} = val, _opts, _depth, ind, nl) do
    with {:ok, iso} <- Iso8601.format(val) do
      {:ok, [ind, "<date>", iso, "</date>", nl]}
    end
  end

  defp write_plist_value(%Data{bytes: <<>>}, _opts, _depth, ind, nl) do
    {:ok, [ind, "<data></data>", nl]}
  end

  defp write_plist_value(%Data{bytes: bs} = val, opts, _depth, ind, _nl) do
    cond do
      not is_binary(bs) ->
        {:error, {:unsupported_value, val}}

      opts.pretty ->
        wrapped = Base64.encode_wrapped(bs, 68, ind)
        {:ok, [ind, "<data>\n", wrapped, "\n", ind, "</data>\n"]}

      true ->
        {:ok, ["<data>", Base64.encode(bs), "</data>"]}
    end
  end

  defp write_plist_value(%Uid{value: u}, _opts, _depth, _ind, _nl)
       when not is_integer(u) or u < 0 or u >= @pow2_64 do
    {:error, {:uid_out_of_range, u}}
  end

  defp write_plist_value(
         %Uid{value: u},
         %EncodeOptions{encode_uid_as_xml_dict: true} = opts,
         depth,
         ind,
         nl
       ) do
    inner = indent(opts.pretty, depth + 1)

    {:ok,
     [
       ind,
       "<dict>",
       nl,
       inner,
       "<key>CF$UID</key>",
       nl,
       inner,
       "<integer>",
       Integer.to_string(u),
       "</integer>",
       nl,
       ind,
       "</dict>",
       nl
     ]}
  end

  defp write_plist_value(
         %Uid{value: u},
         %EncodeOptions{encode_uid_as_xml_dict: false},
         _depth,
         _ind,
         _nl
       ) do
    {:error, {:uid_not_supported_in_xml, u}}
  end

  defp write_plist_value([], _opts, _depth, ind, nl), do: {:ok, [ind, "<array/>", nl]}

  defp write_plist_value(val, opts, depth, ind, nl) when is_list(val) do
    with {:ok, items_io} <- write_array_items(val, val, opts, depth + 1, []) do
      {:ok, [ind, "<array>", nl, items_io, ind, "</array>", nl]}
    end
  end

  defp write_plist_value(val, opts, depth, ind, nl) when is_map(val) do
    case Dict.to_entries(val, opts.sort_dict_keys) do
      [] ->
        {:ok, [ind, "<dict/>", nl]}

      entries ->
        write_nonempty_dict(entries, opts, depth, ind, nl)
    end
  end

  defp write_plist_value(val, _opts, _depth, _ind, _nl) do
    {:error, {:unsupported_value, val}}
  end

  defp write_nonempty_dict(entries, opts, depth, ind, nl) do
    with {:ok, entries_io} <- write_dict_entries(entries, opts, depth + 1, []) do
      {:ok, [ind, "<dict>", nl, entries_io, ind, "</dict>", nl]}
    end
  end

  defp write_array_items([], _orig, _opts, _depth, acc), do: {:ok, :lists.reverse(acc)}

  defp write_array_items([v | rest], orig, opts, depth, acc) do
    with {:ok, item_io} <- write_value(v, opts, depth) do
      write_array_items(rest, orig, opts, depth, [item_io | acc])
    end
  end

  defp write_array_items(_improper_tail, orig, _opts, _depth, _acc),
    do: {:error, {:unsupported_value, orig}}

  defp write_dict_entries([], _opts, _depth, acc), do: {:ok, :lists.reverse(acc)}

  defp write_dict_entries([{k, v} | rest], opts, depth, acc) when is_binary(k) do
    ind = indent(opts.pretty, depth)
    nl = if opts.pretty, do: "\n", else: ""

    with {:ok, esc_key} <- escape_xml_text(k),
         {:ok, val_io} <- write_value(v, opts, depth) do
      entry_io = [ind, "<key>", esc_key, "</key>", nl, val_io]
      write_dict_entries(rest, opts, depth, [entry_io | acc])
    end
  end

  defp write_dict_entries([{k, _v} | _rest], _opts, _depth, _acc),
    do: {:error, {:unsupported_value, k}}
end
