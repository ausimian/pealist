defmodule Pealist.Xml.Lexer do
  @moduledoc """
  Total XML 1.0 lexer for Apple Property List documents.

  Handles UTF-8 BOM, XML declarations/PIs, DOCTYPE (including `[...]` internal
  subsets), comments, CDATA sections, XML entities & numeric character
  references, CRLF/CR normalization, and 1-based line/column diagnostics.
  """

  alias Pealist.Xml.Pos

  @type token ::
          {:open_tag, String.t(), boolean(), non_neg_integer()}
          | {:close_tag, String.t(), non_neg_integer()}
          | {:text, String.t(), non_neg_integer()}

  @spec pos_to_xml_pos(binary(), non_neg_integer()) :: Pos.t()
  def pos_to_xml_pos(bytes, offset) do
    limit = min(offset, byte_size(bytes))
    slice = binary_part(bytes, 0, limit)
    {line, col} = count_line_col(slice, 1, 1)
    %Pos{byte_offset: offset, line: line, col: col}
  end

  defp count_line_col(<<>>, line, col), do: {line, col}
  defp count_line_col(<<?\n, rest::binary>>, line, _col), do: count_line_col(rest, line + 1, 1)
  defp count_line_col(<<_::8, rest::binary>>, line, col), do: count_line_col(rest, line, col + 1)

  @spec tokenize(binary()) :: {:ok, [token()]} | {:error, Pealist.Error.decode_error()}
  def tokenize(bytes) when is_binary(bytes) do
    start =
      case bytes do
        <<0xEF, 0xBB, 0xBF, _::binary>> -> 3
        _ -> 0
      end

    lex(bytes, start, byte_size(bytes), [])
  end

  defp lex(_bytes, pos, sz, acc) when pos >= sz, do: {:ok, :lists.reverse(acc)}

  defp lex(bytes, pos, sz, acc) do
    case :binary.at(bytes, pos) do
      ?< -> lex_markup(bytes, pos, sz, acc)
      _ -> read_text_and_continue(bytes, pos, sz, acc)
    end
  end

  defp lex_markup(bytes, pos, sz, acc) do
    cond do
      starts_with_at?(bytes, pos, sz, "<!--") ->
        lex_comment(bytes, pos, sz, acc)

      starts_with_at?(bytes, pos, sz, "<![CDATA[") ->
        lex_cdata(bytes, pos, sz, acc)

      starts_with_at?(bytes, pos, sz, "<!DOCTYPE") or starts_with_at?(bytes, pos, sz, "<!doctype") ->
        lex_doctype(bytes, pos, sz, acc)

      next_byte_is?(bytes, pos, sz, ??) ->
        lex_pi(bytes, pos, sz, acc)

      next_byte_is?(bytes, pos, sz, ?/) ->
        lex_close_tag(bytes, pos, sz, acc)

      true ->
        lex_open_tag(bytes, pos, sz, acc)
    end
  end

  defp next_byte_is?(bytes, pos, sz, expected) do
    pos + 1 < sz and :binary.at(bytes, pos + 1) == expected
  end

  defp lex_comment(bytes, pos, sz, acc) do
    case find_delim(bytes, pos + 4, sz, "-->") do
      {:ok, next_pos} -> lex(bytes, next_pos, sz, acc)
      :error -> {:error, {:xml_syntax, pos_to_xml_pos(bytes, pos), "unterminated XML comment"}}
    end
  end

  defp lex_cdata(bytes, pos, sz, acc) do
    case find_delim(bytes, pos + 9, sz, "]]>") do
      {:ok, next_pos} ->
        content = binary_part(bytes, pos + 9, next_pos - 3 - (pos + 9))
        emit_cdata(bytes, pos, next_pos, sz, content, acc)

      :error ->
        {:error, {:xml_syntax, pos_to_xml_pos(bytes, pos), "unterminated CDATA section"}}
    end
  end

  defp emit_cdata(bytes, pos, next_pos, sz, content, acc) do
    if String.valid?(content) do
      lex(bytes, next_pos, sz, [{:text, content, pos + 9} | acc])
    else
      {:error, {:xml_syntax, pos_to_xml_pos(bytes, pos), "invalid UTF-8 in CDATA"}}
    end
  end

  defp lex_doctype(bytes, pos, sz, acc) do
    case skip_doctype(bytes, pos + 9, sz, 0, nil) do
      {:ok, next_pos} -> lex(bytes, next_pos, sz, acc)
      :error -> {:error, {:xml_syntax, pos_to_xml_pos(bytes, pos), "unterminated DOCTYPE"}}
    end
  end

  defp lex_pi(bytes, pos, sz, acc) do
    case find_delim(bytes, pos + 2, sz, "?>") do
      {:ok, next_pos} ->
        lex(bytes, next_pos, sz, acc)

      :error ->
        {:error, {:xml_syntax, pos_to_xml_pos(bytes, pos), "unterminated processing instruction"}}
    end
  end

  defp lex_close_tag(bytes, pos, sz, acc) do
    with {:ok, name, name_end} <- read_name(bytes, pos + 2, sz),
         after_ws = skip_ws(bytes, name_end, sz),
         :ok <- expect_close_gt(bytes, after_ws, sz, name) do
      lex(bytes, after_ws + 1, sz, [{:close_tag, name, pos} | acc])
    end
  end

  defp expect_close_gt(bytes, pos, sz, name) do
    if pos < sz and :binary.at(bytes, pos) == ?> do
      :ok
    else
      {:error, {:xml_syntax, pos_to_xml_pos(bytes, pos), "expected '>' to close </#{name}>"}}
    end
  end

  defp lex_open_tag(bytes, pos, sz, acc) do
    with {:ok, name, name_end} <- read_name(bytes, pos + 1, sz),
         {:ok, self_closing, next_pos} <- read_tag_rest(bytes, name_end, sz, nil, pos) do
      lex(bytes, next_pos, sz, [{:open_tag, name, self_closing, pos} | acc])
    end
  end

  defp starts_with_at?(bytes, pos, sz, prefix) do
    plen = byte_size(prefix)
    pos + plen <= sz and binary_part(bytes, pos, plen) === prefix
  end

  defp find_delim(bytes, pos, sz, delim) do
    case :binary.match(bytes, delim, scope: {pos, sz - pos}) do
      {found_pos, len} -> {:ok, found_pos + len}
      :nomatch -> :error
    end
  end

  defp skip_doctype(_bytes, pos, sz, _depth, _quote) when pos >= sz, do: :error

  defp skip_doctype(bytes, pos, sz, depth, q) when not is_nil(q) do
    if :binary.at(bytes, pos) == q do
      skip_doctype(bytes, pos + 1, sz, depth, nil)
    else
      skip_doctype(bytes, pos + 1, sz, depth, q)
    end
  end

  defp skip_doctype(bytes, pos, sz, depth, nil) do
    case :binary.at(bytes, pos) do
      b when b in [?", ?'] -> skip_doctype(bytes, pos + 1, sz, depth, b)
      ?[ -> skip_doctype(bytes, pos + 1, sz, depth + 1, nil)
      ?] -> skip_doctype(bytes, pos + 1, sz, max(depth - 1, 0), nil)
      ?> when depth == 0 -> {:ok, pos + 1}
      _ -> skip_doctype(bytes, pos + 1, sz, depth, nil)
    end
  end

  defp skip_ws(bytes, pos, sz) when pos < sz do
    if :binary.at(bytes, pos) in [32, 9, 10, 13] do
      skip_ws(bytes, pos + 1, sz)
    else
      pos
    end
  end

  defp skip_ws(_bytes, pos, _sz), do: pos

  defp name_byte?(b) do
    (b >= ?A and b <= ?Z) or (b >= ?a and b <= ?z) or (b >= ?0 and b <= ?9) or
      b in [?_, ?:, ?-, ?.] or b >= 128
  end

  defp read_name(bytes, start, sz) do
    stop = scan_name(bytes, start, sz)

    if stop == start do
      {:error, {:xml_syntax, pos_to_xml_pos(bytes, start), "expected XML tag name"}}
    else
      name = binary_part(bytes, start, stop - start)

      if String.valid?(name) do
        {:ok, name, stop}
      else
        {:error, {:xml_syntax, pos_to_xml_pos(bytes, start), "invalid UTF-8 in XML tag name"}}
      end
    end
  end

  defp scan_name(bytes, pos, sz) when pos < sz do
    if name_byte?(:binary.at(bytes, pos)), do: scan_name(bytes, pos + 1, sz), else: pos
  end

  defp scan_name(_bytes, pos, _sz), do: pos

  defp read_tag_rest(bytes, pos, sz, _quote, tag_start) when pos >= sz do
    {:error, {:xml_syntax, pos_to_xml_pos(bytes, tag_start), "unterminated XML start tag"}}
  end

  defp read_tag_rest(bytes, pos, sz, q, tag_start) when not is_nil(q) do
    if :binary.at(bytes, pos) == q do
      read_tag_rest(bytes, pos + 1, sz, nil, tag_start)
    else
      read_tag_rest(bytes, pos + 1, sz, q, tag_start)
    end
  end

  defp read_tag_rest(bytes, pos, sz, nil, tag_start) do
    case :binary.at(bytes, pos) do
      b when b in [?", ?'] ->
        read_tag_rest(bytes, pos + 1, sz, b, tag_start)

      ?/ ->
        if pos + 1 < sz and :binary.at(bytes, pos + 1) == ?> do
          {:ok, true, pos + 2}
        else
          {:error,
           {:xml_syntax, pos_to_xml_pos(bytes, pos), "expected '>' after '/' in self-closing tag"}}
        end

      ?> ->
        {:ok, false, pos + 1}

      ?< ->
        {:error, {:xml_syntax, pos_to_xml_pos(bytes, pos), "unexpected '<' inside start tag"}}

      _ ->
        read_tag_rest(bytes, pos + 1, sz, nil, tag_start)
    end
  end

  defp read_text_and_continue(bytes, start, sz, acc) do
    with {:ok, text, next_pos} <- read_text(bytes, start, start, sz) do
      lex(bytes, next_pos, sz, [{:text, text, start} | acc])
    end
  end

  defp read_text(bytes, start, pos, sz) when pos >= sz do
    finish_text(bytes, start, binary_part(bytes, start, pos - start), pos)
  end

  defp read_text(bytes, start, pos, sz) do
    case :binary.at(bytes, pos) do
      ?< ->
        finish_text(bytes, start, binary_part(bytes, start, pos - start), pos)

      b when b in [?&, ?\r] ->
        prefix = binary_part(bytes, start, pos - start)
        read_text_slow(bytes, start, pos, sz, [prefix])

      _ ->
        read_text(bytes, start, pos + 1, sz)
    end
  end

  defp read_text_slow(bytes, start, pos, sz, chunks_rev) when pos >= sz do
    combined = chunks_rev |> :lists.reverse() |> :erlang.iolist_to_binary()
    finish_text(bytes, start, combined, pos)
  end

  defp read_text_slow(bytes, start, pos, sz, chunks_rev) do
    case :binary.at(bytes, pos) do
      ?< ->
        combined = chunks_rev |> :lists.reverse() |> :erlang.iolist_to_binary()
        finish_text(bytes, start, combined, pos)

      ?& ->
        with {:ok, semi_pos} <- find_semi(bytes, pos + 1, sz, pos),
             ent <- binary_part(bytes, pos + 1, semi_pos - (pos + 1)),
             {:ok, resolved} <- decode_entity(ent, bytes, pos) do
          read_text_slow(bytes, start, semi_pos + 1, sz, [resolved | chunks_rev])
        end

      ?\r ->
        next = if pos + 1 < sz and :binary.at(bytes, pos + 1) == ?\n, do: pos + 2, else: pos + 1
        read_text_slow(bytes, start, next, sz, ["\n" | chunks_rev])

      _ ->
        run_end = scan_plain(bytes, pos + 1, sz)
        chunk = binary_part(bytes, pos, run_end - pos)
        read_text_slow(bytes, start, run_end, sz, [chunk | chunks_rev])
    end
  end

  defp scan_plain(bytes, pos, sz) when pos < sz do
    if :binary.at(bytes, pos) in [?<, ?&, ?\r], do: pos, else: scan_plain(bytes, pos + 1, sz)
  end

  defp scan_plain(_bytes, pos, _sz), do: pos

  defp find_semi(bytes, pos, sz, ent_start) when pos >= sz do
    {:error, {:xml_syntax, pos_to_xml_pos(bytes, ent_start), "unterminated XML entity"}}
  end

  defp find_semi(bytes, pos, sz, ent_start) do
    case :binary.at(bytes, pos) do
      ?; ->
        {:ok, pos}

      b when b in [?<, ?&] ->
        {:error, {:xml_syntax, pos_to_xml_pos(bytes, ent_start), "unterminated XML entity"}}

      _ ->
        find_semi(bytes, pos + 1, sz, ent_start)
    end
  end

  defp decode_entity("amp", _bytes, _off), do: {:ok, "&"}
  defp decode_entity("lt", _bytes, _off), do: {:ok, "<"}
  defp decode_entity("gt", _bytes, _off), do: {:ok, ">"}
  defp decode_entity("quot", _bytes, _off), do: {:ok, "\""}
  defp decode_entity("apos", _bytes, _off), do: {:ok, "'"}

  defp decode_entity(<<"#x", hex::binary>>, bytes, off), do: decode_char_ref(hex, 16, bytes, off)
  defp decode_entity(<<"#X", hex::binary>>, bytes, off), do: decode_char_ref(hex, 16, bytes, off)
  defp decode_entity(<<"#", dec::binary>>, bytes, off), do: decode_char_ref(dec, 10, bytes, off)

  defp decode_entity(other, bytes, off) do
    {:error, {:xml_syntax, pos_to_xml_pos(bytes, off), "unknown XML entity &#{other};"}}
  end

  defp decode_char_ref(digits, base, bytes, off) do
    case Integer.parse(digits, base) do
      {cp, ""} when (cp >= 0 and cp <= 0xD7FF) or (cp >= 0xE000 and cp <= 0x10FFFF) ->
        {:ok, <<cp::utf8>>}

      _ ->
        {:error,
         {:xml_syntax, pos_to_xml_pos(bytes, off), "invalid character reference &#{digits};"}}
    end
  end

  defp finish_text(bytes, start, bin, pos) do
    if String.valid?(bin) do
      {:ok, bin, pos}
    else
      {:error, {:xml_syntax, pos_to_xml_pos(bytes, start), "invalid UTF-8 in XML text"}}
    end
  end
end
