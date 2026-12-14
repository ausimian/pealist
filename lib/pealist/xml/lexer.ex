defmodule Pealist.Xml.Lexer do
  @moduledoc """
  Total XML 1.0 lexer for Apple Property List documents.

  Handles UTF-8 BOM, XML declarations/PIs, DOCTYPE (including `[...]` internal
  subsets), comments, CDATA sections, XML entities & numeric character
  references, CRLF/CR normalization, and 1-based line/column diagnostics.
  """

  alias Pealist.Internal.Utf16
  alias Pealist.Xml.Pos

  @type token ::
          {:open_tag, String.t(), boolean(), non_neg_integer()}
          | {:close_tag, String.t(), non_neg_integer()}
          | {:text, String.t(), non_neg_integer()}

  defguardp is_name_byte(b)
            when (b >= ?A and b <= ?Z) or (b >= ?a and b <= ?z) or (b >= ?0 and b <= ?9) or
                   b in [?_, ?:, ?-, ?.] or b >= 128

  @spec pos_to_xml_pos(binary(), non_neg_integer()) :: Pos.t()
  def pos_to_xml_pos(bytes, offset) do
    sz = byte_size(bytes)
    limit = if offset < sz, do: offset, else: sz
    <<slice::binary-size(limit), _::binary>> = bytes
    {line, col} = count_line_col(slice, 1, 1)
    %Pos{byte_offset: offset, line: line, col: col}
  end

  defp count_line_col(<<>>, line, col), do: {line, col}
  defp count_line_col(<<?\n, rest::binary>>, line, _col), do: count_line_col(rest, line + 1, 1)
  defp count_line_col(<<_::8, rest::binary>>, line, col), do: count_line_col(rest, line, col + 1)

  @spec tokenize(binary()) :: {:ok, [token()]} | {:error, Pealist.Error.decode_error()}
  def tokenize(bytes) when is_binary(bytes) do
    case bytes do
      <<0xEF, 0xBB, 0xBF, rest::binary>> -> lex(rest, bytes, 3, [])
      _ -> lex(bytes, bytes, 0, [])
    end
  end

  defp slice_bytes(bytes, off, len) do
    <<_::binary-size(off), slice::binary-size(len), _::binary>> = bytes
    slice
  end

  defp lex(<<>>, _bytes, _pos, acc), do: {:ok, :lists.reverse(acc)}

  defp lex(<<?<, tail::binary>>, bytes, pos, acc) do
    lex_markup(tail, bytes, pos, acc)
  end

  defp lex(<<?&, tail::binary>>, bytes, pos, acc) do
    read_entity(tail, bytes, pos + 1, pos, pos, [], acc)
  end

  defp lex(<<?\r, ?\n, tail::binary>>, bytes, pos, acc) do
    read_text_slow(tail, bytes, pos + 2, pos, ["\n"], acc)
  end

  defp lex(<<?\r, tail::binary>>, bytes, pos, acc) do
    read_text_slow(tail, bytes, pos + 1, pos, ["\n"], acc)
  end

  defp lex(<<_::8, tail::binary>>, bytes, pos, acc) do
    read_text(tail, bytes, pos + 1, pos, acc)
  end

  defp lex_markup(<<"!--", tail::binary>>, bytes, pos, acc) do
    skip_comment(tail, bytes, pos + 4, pos, acc)
  end

  defp lex_markup(<<"![CDATA[", tail::binary>>, bytes, pos, acc) do
    read_cdata(tail, bytes, pos + 9, pos, acc)
  end

  defp lex_markup(<<"!DOCTYPE", tail::binary>>, bytes, pos, acc) do
    skip_doctype(tail, bytes, pos + 9, 0, nil, pos, acc)
  end

  defp lex_markup(<<"!doctype", tail::binary>>, bytes, pos, acc) do
    skip_doctype(tail, bytes, pos + 9, 0, nil, pos, acc)
  end

  defp lex_markup(<<"?", tail::binary>>, bytes, pos, acc) do
    skip_pi(tail, bytes, pos + 2, pos, acc)
  end

  defp lex_markup(<<"/", tail::binary>>, bytes, pos, acc) do
    scan_close_tag_name(tail, bytes, pos + 2, pos + 2, pos, acc)
  end

  defp lex_markup(rest, bytes, pos, acc) do
    scan_open_tag_name(rest, bytes, pos + 1, pos + 1, pos, acc)
  end

  defp skip_comment(<<>>, bytes, _pos, comment_start, _acc) do
    {:error, {:xml_syntax, pos_to_xml_pos(bytes, comment_start), "unterminated XML comment"}}
  end

  defp skip_comment(<<"-->", tail::binary>>, bytes, pos, _comment_start, acc) do
    lex(tail, bytes, pos + 3, acc)
  end

  defp skip_comment(<<_::8, tail::binary>>, bytes, pos, comment_start, acc) do
    skip_comment(tail, bytes, pos + 1, comment_start, acc)
  end

  defp read_cdata(<<>>, bytes, _pos, cdata_start, _acc) do
    {:error, {:xml_syntax, pos_to_xml_pos(bytes, cdata_start), "unterminated CDATA section"}}
  end

  defp read_cdata(<<"]]>", tail::binary>>, bytes, pos, cdata_start, acc) do
    content_start = cdata_start + 9
    content = slice_bytes(bytes, content_start, pos - content_start)

    if Utf16.valid_utf8?(content) do
      lex(tail, bytes, pos + 3, [{:text, content, content_start} | acc])
    else
      {:error, {:xml_syntax, pos_to_xml_pos(bytes, cdata_start), "invalid UTF-8 in CDATA"}}
    end
  end

  defp read_cdata(<<_::8, tail::binary>>, bytes, pos, cdata_start, acc) do
    read_cdata(tail, bytes, pos + 1, cdata_start, acc)
  end

  defp skip_pi(<<>>, bytes, _pos, pi_start, _acc) do
    {:error,
     {:xml_syntax, pos_to_xml_pos(bytes, pi_start), "unterminated processing instruction"}}
  end

  defp skip_pi(<<"?>", tail::binary>>, bytes, pos, _pi_start, acc) do
    lex(tail, bytes, pos + 2, acc)
  end

  defp skip_pi(<<_::8, tail::binary>>, bytes, pos, pi_start, acc) do
    skip_pi(tail, bytes, pos + 1, pi_start, acc)
  end

  defp skip_doctype(<<>>, bytes, _pos, _depth, _quote, doctype_start, _acc) do
    {:error, {:xml_syntax, pos_to_xml_pos(bytes, doctype_start), "unterminated DOCTYPE"}}
  end

  defp skip_doctype(<<b::8, tail::binary>>, bytes, pos, depth, q, doctype_start, acc)
       when not is_nil(q) do
    if b == q do
      skip_doctype(tail, bytes, pos + 1, depth, nil, doctype_start, acc)
    else
      skip_doctype(tail, bytes, pos + 1, depth, q, doctype_start, acc)
    end
  end

  defp skip_doctype(<<b::8, tail::binary>>, bytes, pos, depth, nil, doctype_start, acc) do
    case b do
      b when b in [?", ?'] ->
        skip_doctype(tail, bytes, pos + 1, depth, b, doctype_start, acc)

      ?[ ->
        skip_doctype(tail, bytes, pos + 1, depth + 1, nil, doctype_start, acc)

      ?] ->
        next_depth = if depth > 0, do: depth - 1, else: 0
        skip_doctype(tail, bytes, pos + 1, next_depth, nil, doctype_start, acc)

      ?> when depth == 0 ->
        lex(tail, bytes, pos + 1, acc)

      _ ->
        skip_doctype(tail, bytes, pos + 1, depth, nil, doctype_start, acc)
    end
  end

  defp scan_close_tag_name(<<b::8, tail::binary>>, bytes, pos, name_start, tag_start, acc)
       when is_name_byte(b) do
    scan_close_tag_name(tail, bytes, pos + 1, name_start, tag_start, acc)
  end

  defp scan_close_tag_name(rest, bytes, pos, name_start, tag_start, acc) do
    if pos == name_start do
      {:error, {:xml_syntax, pos_to_xml_pos(bytes, name_start), "expected XML tag name"}}
    else
      name = slice_bytes(bytes, name_start, pos - name_start)

      if Utf16.valid_utf8?(name) do
        skip_close_tag_ws(rest, bytes, pos, name, tag_start, acc)
      else
        {:error,
         {:xml_syntax, pos_to_xml_pos(bytes, name_start), "invalid UTF-8 in XML tag name"}}
      end
    end
  end

  defp skip_close_tag_ws(<<b::8, tail::binary>>, bytes, pos, name, tag_start, acc)
       when b in [32, 9, 10, 13] do
    skip_close_tag_ws(tail, bytes, pos + 1, name, tag_start, acc)
  end

  defp skip_close_tag_ws(<<?>, tail::binary>>, bytes, pos, name, tag_start, acc) do
    lex(tail, bytes, pos + 1, [{:close_tag, name, tag_start} | acc])
  end

  defp skip_close_tag_ws(_rest, bytes, pos, name, _tag_start, _acc) do
    {:error, {:xml_syntax, pos_to_xml_pos(bytes, pos), "expected '>' to close </" <> name <> ">"}}
  end

  defp scan_open_tag_name(<<b::8, tail::binary>>, bytes, pos, name_start, tag_start, acc)
       when is_name_byte(b) do
    scan_open_tag_name(tail, bytes, pos + 1, name_start, tag_start, acc)
  end

  defp scan_open_tag_name(rest, bytes, pos, name_start, tag_start, acc) do
    if pos == name_start do
      {:error, {:xml_syntax, pos_to_xml_pos(bytes, name_start), "expected XML tag name"}}
    else
      name = slice_bytes(bytes, name_start, pos - name_start)

      if Utf16.valid_utf8?(name) do
        read_tag_rest(rest, bytes, pos, nil, name, tag_start, acc)
      else
        {:error,
         {:xml_syntax, pos_to_xml_pos(bytes, name_start), "invalid UTF-8 in XML tag name"}}
      end
    end
  end

  defp read_tag_rest(<<>>, bytes, _pos, _quote, _name, tag_start, _acc) do
    {:error, {:xml_syntax, pos_to_xml_pos(bytes, tag_start), "unterminated XML start tag"}}
  end

  defp read_tag_rest(<<b::8, tail::binary>>, bytes, pos, q, name, tag_start, acc)
       when not is_nil(q) do
    if b == q do
      read_tag_rest(tail, bytes, pos + 1, nil, name, tag_start, acc)
    else
      read_tag_rest(tail, bytes, pos + 1, q, name, tag_start, acc)
    end
  end

  defp read_tag_rest(<<b::8, tail::binary>>, bytes, pos, nil, name, tag_start, acc)
       when b in [?", ?'] do
    read_tag_rest(tail, bytes, pos + 1, b, name, tag_start, acc)
  end

  defp read_tag_rest(<<?/, ?>, tail::binary>>, bytes, pos, nil, name, tag_start, acc) do
    lex(tail, bytes, pos + 2, [{:open_tag, name, true, tag_start} | acc])
  end

  defp read_tag_rest(<<?/, _::binary>>, bytes, pos, nil, _name, _tag_start, _acc) do
    {:error,
     {:xml_syntax, pos_to_xml_pos(bytes, pos), "expected '>' after '/' in self-closing tag"}}
  end

  defp read_tag_rest(<<?>, tail::binary>>, bytes, pos, nil, name, tag_start, acc) do
    lex(tail, bytes, pos + 1, [{:open_tag, name, false, tag_start} | acc])
  end

  defp read_tag_rest(<<?<, _::binary>>, bytes, pos, nil, _name, _tag_start, _acc) do
    {:error, {:xml_syntax, pos_to_xml_pos(bytes, pos), "unexpected '<' inside start tag"}}
  end

  defp read_tag_rest(<<_::8, tail::binary>>, bytes, pos, nil, name, tag_start, acc) do
    read_tag_rest(tail, bytes, pos + 1, nil, name, tag_start, acc)
  end

  defp read_text(<<>>, bytes, pos, text_start, acc) do
    text = slice_bytes(bytes, text_start, pos - text_start)

    if Utf16.valid_utf8?(text) do
      {:ok, :lists.reverse([{:text, text, text_start} | acc])}
    else
      {:error, {:xml_syntax, pos_to_xml_pos(bytes, text_start), "invalid UTF-8 in XML text"}}
    end
  end

  defp read_text(<<?<, tail::binary>>, bytes, pos, text_start, acc) do
    text = slice_bytes(bytes, text_start, pos - text_start)

    if Utf16.valid_utf8?(text) do
      lex_markup(tail, bytes, pos, [{:text, text, text_start} | acc])
    else
      {:error, {:xml_syntax, pos_to_xml_pos(bytes, text_start), "invalid UTF-8 in XML text"}}
    end
  end

  defp read_text(<<?&, tail::binary>>, bytes, pos, text_start, acc) do
    prefix = slice_bytes(bytes, text_start, pos - text_start)
    read_entity(tail, bytes, pos + 1, pos, text_start, [prefix], acc)
  end

  defp read_text(<<?\r, ?\n, tail::binary>>, bytes, pos, text_start, acc) do
    prefix = slice_bytes(bytes, text_start, pos - text_start)
    read_text_slow(tail, bytes, pos + 2, text_start, ["\n", prefix], acc)
  end

  defp read_text(<<?\r, tail::binary>>, bytes, pos, text_start, acc) do
    prefix = slice_bytes(bytes, text_start, pos - text_start)
    read_text_slow(tail, bytes, pos + 1, text_start, ["\n", prefix], acc)
  end

  defp read_text(<<_::8, tail::binary>>, bytes, pos, text_start, acc) do
    read_text(tail, bytes, pos + 1, text_start, acc)
  end

  defp read_text_slow(<<>>, bytes, _pos, text_start, chunks_rev, acc) do
    combined = chunks_rev |> :lists.reverse() |> :erlang.iolist_to_binary()

    if Utf16.valid_utf8?(combined) do
      {:ok, :lists.reverse([{:text, combined, text_start} | acc])}
    else
      {:error, {:xml_syntax, pos_to_xml_pos(bytes, text_start), "invalid UTF-8 in XML text"}}
    end
  end

  defp read_text_slow(<<?<, tail::binary>>, bytes, pos, text_start, chunks_rev, acc) do
    combined = chunks_rev |> :lists.reverse() |> :erlang.iolist_to_binary()

    if Utf16.valid_utf8?(combined) do
      lex_markup(tail, bytes, pos, [{:text, combined, text_start} | acc])
    else
      {:error, {:xml_syntax, pos_to_xml_pos(bytes, text_start), "invalid UTF-8 in XML text"}}
    end
  end

  defp read_text_slow(<<?&, tail::binary>>, bytes, pos, text_start, chunks_rev, acc) do
    read_entity(tail, bytes, pos + 1, pos, text_start, chunks_rev, acc)
  end

  defp read_text_slow(<<?\r, ?\n, tail::binary>>, bytes, pos, text_start, chunks_rev, acc) do
    read_text_slow(tail, bytes, pos + 2, text_start, ["\n" | chunks_rev], acc)
  end

  defp read_text_slow(<<?\r, tail::binary>>, bytes, pos, text_start, chunks_rev, acc) do
    read_text_slow(tail, bytes, pos + 1, text_start, ["\n" | chunks_rev], acc)
  end

  defp read_text_slow(<<_::8, tail::binary>>, bytes, pos, text_start, chunks_rev, acc) do
    read_plain_run(tail, bytes, pos + 1, pos, text_start, chunks_rev, acc)
  end

  defp read_plain_run(<<>>, bytes, pos, run_start, text_start, chunks_rev, acc) do
    chunk = slice_bytes(bytes, run_start, pos - run_start)
    combined = [chunk | chunks_rev] |> :lists.reverse() |> :erlang.iolist_to_binary()

    if Utf16.valid_utf8?(combined) do
      {:ok, :lists.reverse([{:text, combined, text_start} | acc])}
    else
      {:error, {:xml_syntax, pos_to_xml_pos(bytes, text_start), "invalid UTF-8 in XML text"}}
    end
  end

  defp read_plain_run(<<?<, tail::binary>>, bytes, pos, run_start, text_start, chunks_rev, acc) do
    chunk = slice_bytes(bytes, run_start, pos - run_start)
    combined = [chunk | chunks_rev] |> :lists.reverse() |> :erlang.iolist_to_binary()

    if Utf16.valid_utf8?(combined) do
      lex_markup(tail, bytes, pos, [{:text, combined, text_start} | acc])
    else
      {:error, {:xml_syntax, pos_to_xml_pos(bytes, text_start), "invalid UTF-8 in XML text"}}
    end
  end

  defp read_plain_run(<<?&, tail::binary>>, bytes, pos, run_start, text_start, chunks_rev, acc) do
    chunk = slice_bytes(bytes, run_start, pos - run_start)
    read_entity(tail, bytes, pos + 1, pos, text_start, [chunk | chunks_rev], acc)
  end

  defp read_plain_run(
         <<?\r, ?\n, tail::binary>>,
         bytes,
         pos,
         run_start,
         text_start,
         chunks_rev,
         acc
       ) do
    chunk = slice_bytes(bytes, run_start, pos - run_start)
    read_text_slow(tail, bytes, pos + 2, text_start, ["\n", chunk | chunks_rev], acc)
  end

  defp read_plain_run(<<?\r, tail::binary>>, bytes, pos, run_start, text_start, chunks_rev, acc) do
    chunk = slice_bytes(bytes, run_start, pos - run_start)
    read_text_slow(tail, bytes, pos + 1, text_start, ["\n", chunk | chunks_rev], acc)
  end

  defp read_plain_run(<<_::8, tail::binary>>, bytes, pos, run_start, text_start, chunks_rev, acc) do
    read_plain_run(tail, bytes, pos + 1, run_start, text_start, chunks_rev, acc)
  end

  defp read_entity(<<>>, bytes, _pos, ent_start, _text_start, _chunks_rev, _acc) do
    {:error, {:xml_syntax, pos_to_xml_pos(bytes, ent_start), "unterminated XML entity"}}
  end

  defp read_entity(<<?;, tail::binary>>, bytes, pos, ent_start, text_start, chunks_rev, acc) do
    ent_body_start = ent_start + 1
    ent = slice_bytes(bytes, ent_body_start, pos - ent_body_start)

    with {:ok, resolved} <- decode_entity(ent, bytes, ent_start) do
      read_text_slow(tail, bytes, pos + 1, text_start, [resolved | chunks_rev], acc)
    end
  end

  defp read_entity(<<b::8, _::binary>>, bytes, _pos, ent_start, _text_start, _chunks_rev, _acc)
       when b in [?<, ?&] do
    {:error, {:xml_syntax, pos_to_xml_pos(bytes, ent_start), "unterminated XML entity"}}
  end

  defp read_entity(<<_::8, tail::binary>>, bytes, pos, ent_start, text_start, chunks_rev, acc) do
    read_entity(tail, bytes, pos + 1, ent_start, text_start, chunks_rev, acc)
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
    {:error, {:xml_syntax, pos_to_xml_pos(bytes, off), "unknown XML entity &" <> other <> ";"}}
  end

  defp decode_char_ref(digits, base, bytes, off) do
    case parse_char_ref_digits(digits, base, 0, false) do
      {:ok, cp} when (cp >= 0 and cp <= 0xD7FF) or (cp >= 0xE000 and cp <= 0x10FFFF) ->
        {:ok, <<cp::utf8>>}

      _ ->
        {:error,
         {:xml_syntax, pos_to_xml_pos(bytes, off),
          "invalid character reference &" <> digits <> ";"}}
    end
  end

  defp parse_char_ref_digits(<<>>, _base, acc, true), do: {:ok, acc}
  defp parse_char_ref_digits(<<>>, _base, _acc, false), do: :error
  defp parse_char_ref_digits(_rest, _base, acc, _has_digits) when acc > 0x10FFFF, do: :error

  defp parse_char_ref_digits(<<d::8, rest::binary>>, 10, acc, _has_digits)
       when d >= ?0 and d <= ?9 do
    parse_char_ref_digits(rest, 10, acc * 10 + (d - ?0), true)
  end

  defp parse_char_ref_digits(<<d::8, rest::binary>>, 16, acc, _has_digits)
       when d >= ?0 and d <= ?9 do
    parse_char_ref_digits(rest, 16, acc * 16 + (d - ?0), true)
  end

  defp parse_char_ref_digits(<<d::8, rest::binary>>, 16, acc, _has_digits)
       when d >= ?a and d <= ?f do
    parse_char_ref_digits(rest, 16, acc * 16 + (d - ?a + 10), true)
  end

  defp parse_char_ref_digits(<<d::8, rest::binary>>, 16, acc, _has_digits)
       when d >= ?A and d <= ?F do
    parse_char_ref_digits(rest, 16, acc * 16 + (d - ?A + 10), true)
  end

  defp parse_char_ref_digits(_other, _base, _acc, _has_digits), do: :error
end
