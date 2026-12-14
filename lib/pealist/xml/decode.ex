defmodule Pealist.Xml.Decode do
  @moduledoc """
  Total Apple XML (`plist 1.0`) property list decoder.
  """

  alias Pealist.{Data, DecodeOptions, Dict, Real, Uid}
  alias Pealist.Internal.{Base64, Iso8601}
  alias Pealist.Xml.Lexer

  @pow2_64 18_446_744_073_709_551_616

  @spec decode(binary(), DecodeOptions.t()) ::
          {:ok, term()} | {:error, Pealist.Error.decode_error()}
  def decode(bytes, %DecodeOptions{} = opts \\ %DecodeOptions{}) when is_binary(bytes) do
    with {:ok, tokens} <- Lexer.tokenize(bytes),
         {:ok, rest} <- expect_plist_open(bytes, skip_ws(tokens)),
         {:ok, value, after_val, _nodes} <-
           parse_value(bytes, rest, opts, opts.max_depth, opts.max_nodes),
         {:ok, tail} <- expect_plist_close(bytes, skip_ws(after_val)),
         :ok <- expect_eof(bytes, skip_ws(tail)) do
      {:ok, value}
    end
  end

  defp expect_plist_open(_bytes, [{:open_tag, "plist", false, _off} | rest]), do: {:ok, rest}

  defp expect_plist_open(bytes, [{:open_tag, "plist", true, off} | _]),
    do: {:error, {:xml_syntax, Lexer.pos_to_xml_pos(bytes, off), "empty <plist/> document"}}

  defp expect_plist_open(bytes, [{:open_tag, name, _, off} | _]),
    do:
      {:error, {:unexpected_tag, Lexer.pos_to_xml_pos(bytes, off), "<plist>", "<" <> name <> ">"}}

  defp expect_plist_open(bytes, [{:close_tag, name, off} | _]),
    do:
      {:error,
       {:unexpected_tag, Lexer.pos_to_xml_pos(bytes, off), "<plist>", "</" <> name <> ">"}}

  defp expect_plist_open(bytes, [{:text, _, off} | _]),
    do:
      {:error, {:xml_syntax, Lexer.pos_to_xml_pos(bytes, off), "unexpected text before <plist>"}}

  defp expect_plist_open(bytes, []),
    do: {:error, {:unexpected_tag, eof_pos(bytes), "<plist>", "EOF"}}

  defp expect_plist_close(_bytes, [{:close_tag, "plist", _coff} | tail]), do: {:ok, tail}

  defp expect_plist_close(bytes, [{:open_tag, name, _, toff} | _]),
    do:
      {:error,
       {:unexpected_tag, Lexer.pos_to_xml_pos(bytes, toff), "</plist>", "<" <> name <> ">"}}

  defp expect_plist_close(bytes, [{:close_tag, name, toff} | _]),
    do:
      {:error,
       {:unexpected_tag, Lexer.pos_to_xml_pos(bytes, toff), "</plist>", "</" <> name <> ">"}}

  defp expect_plist_close(bytes, [{:text, _, toff} | _]),
    do:
      {:error,
       {:xml_syntax, Lexer.pos_to_xml_pos(bytes, toff), "unexpected text before </plist>"}}

  defp expect_plist_close(bytes, []),
    do: {:error, {:unexpected_tag, eof_pos(bytes), "</plist>", "EOF"}}

  defp expect_eof(_bytes, []), do: :ok

  defp expect_eof(bytes, [{:open_tag, name, _, toff} | _]),
    do: {:error, {:unexpected_tag, Lexer.pos_to_xml_pos(bytes, toff), "EOF", "<" <> name <> ">"}}

  defp expect_eof(bytes, [{:close_tag, name, toff} | _]),
    do: {:error, {:unexpected_tag, Lexer.pos_to_xml_pos(bytes, toff), "EOF", "</" <> name <> ">"}}

  defp expect_eof(bytes, [{:text, _, toff} | _]),
    do: {:error, {:xml_syntax, Lexer.pos_to_xml_pos(bytes, toff), "unexpected trailing text"}}

  defp ws_only?(<<>>), do: true
  defp ws_only?(<<b::8, rest::binary>>) when b in [32, 9, 10, 13], do: ws_only?(rest)
  defp ws_only?(_), do: false

  defp skip_ws([{:text, s, off} | rest]) do
    if ws_only?(s), do: skip_ws(rest), else: [{:text, s, off} | rest]
  end

  defp skip_ws(tokens), do: tokens

  defp eof_pos(bytes), do: Lexer.pos_to_xml_pos(bytes, byte_size(bytes))

  defp collect_text(bytes, tokens, expected, acc \\ [])

  defp collect_text(bytes, [], expected, _acc),
    do: {:error, {:unexpected_tag, eof_pos(bytes), "</" <> expected <> ">", "EOF"}}

  defp collect_text(bytes, [{:text, s, _} | rest], expected, acc),
    do: collect_text(bytes, rest, expected, [s | acc])

  defp collect_text(_bytes, [{:close_tag, expected, _} | rest], expected, acc),
    do: {:ok, acc |> :lists.reverse() |> :erlang.iolist_to_binary(), rest}

  defp collect_text(bytes, [{:close_tag, other, off} | _], expected, _acc),
    do:
      {:error,
       {:unexpected_tag, Lexer.pos_to_xml_pos(bytes, off), "</" <> expected <> ">",
        "</" <> other <> ">"}}

  defp collect_text(bytes, [{:open_tag, other, _, off} | _], expected, _acc),
    do:
      {:error,
       {:unexpected_tag, Lexer.pos_to_xml_pos(bytes, off), "</" <> expected <> ">",
        "<" <> other <> ">"}}

  defp parse_value(_bytes, _tokens, opts, _depth, nodes) when nodes <= 0,
    do: {:error, {:max_nodes_exceeded, opts.max_nodes}}

  defp parse_value(bytes, tokens, opts, depth, nodes) do
    next_nodes = nodes - 1

    case skip_ws(tokens) do
      [{:open_tag, name, self_closing, off} | rest] ->
        parse_open(bytes, name, self_closing, off, rest, opts, depth, next_nodes)

      [{:close_tag, name, off} | _] ->
        {:error,
         {:unexpected_tag, Lexer.pos_to_xml_pos(bytes, off), "plist value", "</" <> name <> ">"}}

      [{:text, _, off} | _] ->
        {:error,
         {:xml_syntax, Lexer.pos_to_xml_pos(bytes, off), "unexpected text outside element"}}

      [] ->
        {:error, {:unexpected_tag, eof_pos(bytes), "plist value", "EOF"}}
    end
  end

  defp parse_open(_bytes, "true", true, _off, rest, _opts, _depth, nodes),
    do: {:ok, true, rest, nodes}

  defp parse_open(bytes, "true", false, off, rest, _opts, _depth, nodes) do
    with {:ok, txt, rem_toks} <- collect_text(bytes, rest, "true") do
      if ws_only?(txt),
        do: {:ok, true, rem_toks, nodes},
        else: {:error, {:xml_syntax, Lexer.pos_to_xml_pos(bytes, off), "<true> must be empty"}}
    end
  end

  defp parse_open(_bytes, "false", true, _off, rest, _opts, _depth, nodes),
    do: {:ok, false, rest, nodes}

  defp parse_open(bytes, "false", false, off, rest, _opts, _depth, nodes) do
    with {:ok, txt, rem_toks} <- collect_text(bytes, rest, "false") do
      if ws_only?(txt),
        do: {:ok, false, rem_toks, nodes},
        else: {:error, {:xml_syntax, Lexer.pos_to_xml_pos(bytes, off), "<false> must be empty"}}
    end
  end

  defp parse_open(_bytes, "string", true, _off, rest, _opts, _depth, nodes),
    do: {:ok, "", rest, nodes}

  defp parse_open(bytes, "string", false, _off, rest, _opts, _depth, nodes) do
    with {:ok, txt, rem_toks} <- collect_text(bytes, rest, "string") do
      {:ok, txt, rem_toks, nodes}
    end
  end

  defp parse_open(_bytes, "data", true, _off, rest, _opts, _depth, nodes),
    do: {:ok, %Data{bytes: <<>>}, rest, nodes}

  defp parse_open(bytes, "data", false, off, rest, _opts, _depth, nodes) do
    with {:ok, txt, rem_toks} <- collect_text(bytes, rest, "data"),
         {:ok, bs} <- Base64.decode(txt, off) do
      {:ok, %Data{bytes: bs}, rem_toks, nodes}
    end
  end

  defp parse_open(_bytes, "date", true, off, _rest, _opts, _depth, _nodes),
    do: {:error, {:invalid_date, off, "empty <date/> element"}}

  defp parse_open(bytes, "date", false, off, rest, _opts, _depth, nodes) do
    with {:ok, txt, rem_toks} <- collect_text(bytes, rest, "date"),
         {:ok, dt} <- Iso8601.parse(txt, off) do
      {:ok, dt, rem_toks, nodes}
    end
  end

  defp parse_open(_bytes, "integer", true, off, _rest, _opts, _depth, _nodes),
    do: {:error, {:invalid_integer, off, "empty <integer/> element"}}

  defp parse_open(bytes, "integer", false, off, rest, _opts, _depth, nodes) do
    with {:ok, txt, rem_toks} <- collect_text(bytes, rest, "integer"),
         {:ok, v} <- parse_xml_int(txt, off) do
      {:ok, v, rem_toks, nodes}
    end
  end

  defp parse_open(_bytes, "real", true, off, _rest, _opts, _depth, _nodes),
    do: {:error, {:invalid_float, off, "empty <real/> element"}}

  defp parse_open(bytes, "real", false, off, rest, _opts, _depth, nodes) do
    with {:ok, txt, rem_toks} <- collect_text(bytes, rest, "real"),
         {:ok, v} <- parse_xml_real(txt, off) do
      {:ok, v, rem_toks, nodes}
    end
  end

  defp parse_open(_bytes, "array", true, _off, rest, _opts, _depth, nodes),
    do: {:ok, [], rest, nodes}

  defp parse_open(_bytes, "array", false, _off, _rest, opts, 0, _nodes),
    do: {:error, {:max_depth_exceeded, opts.max_depth}}

  defp parse_open(bytes, "array", false, _off, rest, opts, depth, nodes) do
    parse_array_items(bytes, rest, opts, depth - 1, nodes, [])
  end

  defp parse_open(_bytes, "dict", true, _off, rest, opts, _depth, nodes) do
    {:ok, dict_val} = Dict.build([], opts.duplicate_keys, opts.dict_format)
    {:ok, dict_val, rest, nodes}
  end

  defp parse_open(_bytes, "dict", false, _off, _rest, opts, 0, _nodes),
    do: {:error, {:max_depth_exceeded, opts.max_depth}}

  defp parse_open(bytes, "dict", false, _off, rest, opts, depth, nodes) do
    with {:ok, entries, rem_toks, nodes_after} <-
           parse_dict_entries(bytes, rest, opts, depth - 1, nodes, []),
         {:ok, normalized} <- Dict.normalize_entries(entries, opts.duplicate_keys) do
      {:ok, finalize_dict(normalized, opts), rem_toks, nodes_after}
    end
  end

  defp parse_open(bytes, other, _sc, off, _rest, _opts, _depth, _nodes),
    do:
      {:error,
       {:unexpected_tag, Lexer.pos_to_xml_pos(bytes, off), "plist value", "<" <> other <> ">"}}

  defp finalize_dict([{"CF$UID", v}], %DecodeOptions{decode_xml_uid_dicts: true})
       when is_integer(v) and v >= 0 and v < @pow2_64 do
    %Uid{value: v}
  end

  defp finalize_dict(normalized, %DecodeOptions{dict_format: :entries}), do: normalized

  defp finalize_dict(normalized, %DecodeOptions{dict_format: :map}),
    do: :maps.from_list(normalized)

  defp parse_array_items(bytes, tokens, opts, depth, nodes, acc) do
    case skip_ws(tokens) do
      [{:close_tag, "array", _} | rest] ->
        {:ok, :lists.reverse(acc), rest, nodes}

      [{:close_tag, other, off} | _] ->
        {:error,
         {:unexpected_tag, Lexer.pos_to_xml_pos(bytes, off), "</array>", "</" <> other <> ">"}}

      [] ->
        {:error, {:unexpected_tag, eof_pos(bytes), "</array>", "EOF"}}

      toks ->
        with {:ok, item, rest, next_nodes} <- parse_value(bytes, toks, opts, depth, nodes) do
          parse_array_items(bytes, rest, opts, depth, next_nodes, [item | acc])
        end
    end
  end

  defp parse_dict_entries(bytes, tokens, opts, depth, nodes, acc) do
    case skip_ws(tokens) do
      [{:close_tag, "dict", _} | rest] ->
        {:ok, :lists.reverse(acc), rest, nodes}

      [{:close_tag, other, off} | _] ->
        {:error,
         {:unexpected_tag, Lexer.pos_to_xml_pos(bytes, off), "</dict>", "</" <> other <> ">"}}

      [{:open_tag, "key", true, _} | rest] ->
        with {:ok, val, rem_toks, next_nodes} <- parse_value(bytes, rest, opts, depth, nodes) do
          parse_dict_entries(bytes, rem_toks, opts, depth, next_nodes, [{"", val} | acc])
        end

      [{:open_tag, "key", false, _} | rest] ->
        with {:ok, key, after_key} <- collect_text(bytes, rest, "key"),
             {:ok, val, rem_toks, next_nodes} <- parse_value(bytes, after_key, opts, depth, nodes) do
          parse_dict_entries(bytes, rem_toks, opts, depth, next_nodes, [{key, val} | acc])
        end

      [{:open_tag, other, _, off} | _] ->
        {:error,
         {:unexpected_tag, Lexer.pos_to_xml_pos(bytes, off), "<key> or </dict>",
          "<" <> other <> ">"}}

      [{:text, _, off} | _] ->
        {:error, {:xml_syntax, Lexer.pos_to_xml_pos(bytes, off), "unexpected text inside <dict>"}}

      [] ->
        {:error, {:unexpected_tag, eof_pos(bytes), "</dict>", "EOF"}}
    end
  end

  @spec parse_xml_int(String.t(), non_neg_integer()) ::
          {:ok, integer()} | {:error, {:invalid_integer, non_neg_integer(), String.t()}}
  def parse_xml_int(raw, offset \\ 0) when is_binary(raw) do
    trimmed = trim_leading_ws(raw)
    {neg, rest} = strip_sign(trimmed)
    {base, digits} = strip_base(rest)

    case scan_int_digits(digits, base, 0) do
      {:ok, len} ->
        <<digit_bin::binary-size(len), _::binary>> = digits
        n = decode_int_digits(digit_bin, base)
        {:ok, if(neg, do: -n, else: n)}

      :error ->
        {:error, {:invalid_integer, offset, "invalid <integer>"}}
    end
  end

  defp trim_leading_ws(<<b::8, rest::binary>>) when b in [32, 9, 10, 13],
    do: trim_leading_ws(rest)

  defp trim_leading_ws(rest), do: rest

  defp scan_int_digits(<<>>, _base, count) when count > 0, do: {:ok, count}
  defp scan_int_digits(<<>>, _base, _count), do: :error

  defp scan_int_digits(<<b::8, rest::binary>>, _base, count)
       when count > 0 and b in [32, 9, 10, 13] do
    if ws_only?(rest), do: {:ok, count}, else: :error
  end

  defp scan_int_digits(<<d::8, rest::binary>>, 10, count) when d >= ?0 and d <= ?9 do
    scan_int_digits(rest, 10, count + 1)
  end

  defp scan_int_digits(<<d::8, rest::binary>>, 16, count)
       when (d >= ?0 and d <= ?9) or (d >= ?a and d <= ?f) or (d >= ?A and d <= ?F) do
    scan_int_digits(rest, 16, count + 1)
  end

  defp scan_int_digits(_other, _base, _count), do: :error

  defp decode_int_digits(digit_bin, 10) when byte_size(digit_bin) <= 18 do
    parse_dec_small(digit_bin, 0)
  end

  defp decode_int_digits(digit_bin, 10), do: :erlang.binary_to_integer(digit_bin)

  defp decode_int_digits(digit_bin, 16) do
    raw =
      case rem(byte_size(digit_bin), 2) do
        1 ->
          <<d::8, rest::binary>> = digit_bin
          hex_to_bytes(rest, [<<hex_val(d)::8>>])

        0 ->
          hex_to_bytes(digit_bin, [])
      end

    <<n::big-unsigned-integer-size(byte_size(raw) * 8)>> = raw
    n
  end

  defp parse_dec_small(<<>>, acc), do: acc

  defp parse_dec_small(<<d::8, rest::binary>>, acc) do
    parse_dec_small(rest, acc * 10 + (d - ?0))
  end

  defp hex_to_bytes(<<>>, acc), do: acc |> :lists.reverse() |> :erlang.iolist_to_binary()

  defp hex_to_bytes(<<hi::8, lo::8, rest::binary>>, acc) do
    hex_to_bytes(rest, [<<hex_val(hi)::4, hex_val(lo)::4>> | acc])
  end

  defp hex_val(d) when d >= ?0 and d <= ?9, do: d - ?0
  defp hex_val(d) when d >= ?a and d <= ?f, do: d - ?a + 10
  defp hex_val(d) when d >= ?A and d <= ?F, do: d - ?A + 10

  defp strip_sign(<<"-", r::binary>>), do: {true, r}
  defp strip_sign(<<"+", r::binary>>), do: {false, r}
  defp strip_sign(r), do: {false, r}

  defp strip_base(<<"0x", r::binary>>), do: {16, r}
  defp strip_base(<<"0X", r::binary>>), do: {16, r}
  defp strip_base(r), do: {10, r}

  @spec parse_xml_real(String.t(), non_neg_integer()) ::
          {:ok, float() | Real.t()} | {:error, {:invalid_float, non_neg_integer(), String.t()}}
  def parse_xml_real(raw, offset \\ 0) when is_binary(raw) do
    case trim_leading_ws(raw) do
      <<>> ->
        {:error, {:invalid_float, offset, "empty <real> element"}}

      trimmed ->
        {neg?, rest} = strip_sign(trimmed)
        parse_signed_real(rest, neg?, offset)
    end
  end

  defp parse_signed_real(<<n1::8, a::8, n2::8, tail::binary>>, _neg?, offset)
       when n1 in [?n, ?N] and a in [?a, ?A] and n2 in [?n, ?N] do
    if ws_only?(tail) do
      {:ok, Real.nan()}
    else
      {:error, {:invalid_float, offset, "invalid <real>"}}
    end
  end

  defp parse_signed_real(<<i::8, n::8, f::8, tail::binary>>, neg?, offset)
       when i in [?i, ?I] and n in [?n, ?N] and f in [?f, ?F] do
    if special_inf_tail?(tail) do
      {:ok, if(neg?, do: Real.neg_infinity(), else: Real.infinity())}
    else
      {:error, {:invalid_float, offset, "invalid <real>"}}
    end
  end

  defp parse_signed_real(rest, neg?, offset) do
    parse_finite_real(rest, neg?, offset)
  end

  defp special_inf_tail?(<<i2::8, n2::8, i3::8, t::8, y::8, rest::binary>>)
       when i2 in [?i, ?I] and n2 in [?n, ?N] and i3 in [?i, ?I] and t in [?t, ?T] and
              y in [?y, ?Y] do
    ws_only?(rest)
  end

  defp special_inf_tail?(tail), do: ws_only?(tail)

  defp parse_finite_real(rest, neg?, offset) do
    case scan_finite_real(rest, neg?) do
      {:ok, canonical} -> binary_to_real(canonical, neg?)
      :error -> {:error, {:invalid_float, offset, "invalid <real>"}}
    end
  end

  defp scan_finite_real(rest, neg?) do
    {int_len, after_int} = scan_dec_digits(rest, 0)
    {frac_part, has_frac?, after_frac} = parse_frac_part(after_int)

    with :ok <- require_digits(int_len, has_frac?),
         {:ok, exp_suffix, tail} <- parse_exp_part(after_frac),
         :ok <- require_ws_only(tail) do
      sign_prefix = if neg?, do: "-", else: ""
      int_part = slice_digits(rest, int_len, "0")
      {:ok, sign_prefix <> int_part <> "." <> frac_part <> exp_suffix}
    end
  end

  defp require_digits(int_len, has_frac?) when int_len > 0 or has_frac?, do: :ok
  defp require_digits(_int_len, _has_frac?), do: :error

  defp require_ws_only(tail), do: if(ws_only?(tail), do: :ok, else: :error)

  defp scan_dec_digits(<<d::8, rest::binary>>, count) when d >= ?0 and d <= ?9 do
    scan_dec_digits(rest, count + 1)
  end

  defp scan_dec_digits(rest, count), do: {count, rest}

  defp parse_frac_part(<<".", after_dot::binary>>) do
    {frac_len, after_frac} = scan_dec_digits(after_dot, 0)
    {slice_digits(after_dot, frac_len, "0"), frac_len > 0, after_frac}
  end

  defp parse_frac_part(rest), do: {"0", false, rest}

  defp parse_exp_part(<<e::8, after_e::binary>>) when e in [?e, ?E] do
    {exp_sign, after_sign} = strip_exp_sign(after_e)
    {exp_len, tail} = scan_dec_digits(after_sign, 0)

    if exp_len > 0 do
      <<digits::binary-size(exp_len), _::binary>> = after_sign
      {:ok, "e" <> exp_sign <> digits, tail}
    else
      :error
    end
  end

  defp parse_exp_part(rest), do: {:ok, "", rest}

  defp strip_exp_sign(<<"-", r::binary>>), do: {"-", r}
  defp strip_exp_sign(<<"+", r::binary>>), do: {"", r}
  defp strip_exp_sign(r), do: {"", r}

  defp slice_digits(_src, 0, default), do: default

  defp slice_digits(src, len, _default) do
    <<digits::binary-size(len), _::binary>> = src
    digits
  end

  defp binary_to_real(canonical, neg?) do
    {:ok, :erlang.binary_to_float(canonical)}
  catch
    :error, :badarg ->
      if neg?, do: {:ok, Real.neg_infinity()}, else: {:ok, Real.infinity()}
  end
end
