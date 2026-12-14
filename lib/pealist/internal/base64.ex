defmodule Pealist.Internal.Base64 do
  @moduledoc """
  Pure RFC 4648 Base64 encoder/decoder for XML `<data>` elements.

  Written with direct bitstring recursion so Lynx can prove sextet round-trips,
  length-divisible-by-4 invariants, and full binary encode/decode round-trips in Lean 4.
  """

  @doc """
  Maps a 6-bit integer (`0..63`) to its RFC 4648 Base64 ASCII byte.
  """
  @spec encode_sextet(0..63) :: byte()
  def encode_sextet(v) when is_integer(v) and v >= 0 and v < 26, do: 65 + v
  def encode_sextet(v) when is_integer(v) and v >= 26 and v < 52, do: 71 + v
  def encode_sextet(v) when is_integer(v) and v >= 52 and v < 62, do: v - 4
  def encode_sextet(62), do: ?+
  def encode_sextet(63), do: ?/

  @doc """
  Maps an RFC 4648 Base64 ASCII byte back to its 6-bit value (`0..63`).
  """
  @spec decode_sextet(byte()) :: {:ok, 0..63} | :error
  def decode_sextet(b) when is_integer(b) and b >= ?A and b <= ?Z, do: {:ok, b - 65}
  def decode_sextet(b) when is_integer(b) and b >= ?a and b <= ?z, do: {:ok, b - 71}
  def decode_sextet(b) when is_integer(b) and b >= ?0 and b <= ?9, do: {:ok, b + 4}
  def decode_sextet(?+), do: {:ok, 62}
  def decode_sextet(?/), do: {:ok, 63}
  def decode_sextet(_), do: :error

  @doc """
  Returns `true` if `b` is ASCII whitespace (`' '`, `'\t'`, `'\n'`, `'\r'`).
  """
  @spec ascii_ws?(byte()) :: boolean()
  def ascii_ws?(b), do: b === 32 or b === 9 or b === 10 or b === 13

  @doc """
  Encodes raw bytes to RFC 4648 Base64 ASCII binary (no line breaks).
  """
  @spec encode(binary()) :: binary()
  def encode(bytes) when is_binary(bytes), do: encode_loop(bytes, <<>>)

  defp encode_loop(<<a::6, b::6, c::6, d::6, rest::binary>>, acc) do
    encode_loop(
      rest,
      <<acc::binary, encode_sextet(a)::8, encode_sextet(b)::8, encode_sextet(c)::8,
        encode_sextet(d)::8>>
    )
  end

  defp encode_loop(<<a::6, b::6, c::4>>, acc) do
    <<acc::binary, encode_sextet(a)::8, encode_sextet(b)::8, encode_sextet(c * 4)::8, ?=>>
  end

  defp encode_loop(<<a::6, b::2>>, acc) do
    <<acc::binary, encode_sextet(a)::8, encode_sextet(b * 16)::8, ?=, ?=>>
  end

  defp encode_loop(<<>>, acc), do: acc

  @doc """
  Encodes raw bytes to wrapped Base64 lines prefixed by `indent`.
  """
  @spec encode_wrapped(binary(), non_neg_integer(), binary()) :: binary()
  def encode_wrapped(<<>>, _line_width, _indent), do: <<>>

  def encode_wrapped(bytes, line_width, indent)
      when is_binary(bytes) and is_integer(line_width) and is_binary(indent) do
    raw = encode(bytes)

    if line_width <= 0 do
      raw
    else
      wrap_lines(raw, line_width, indent)
    end
  end

  defp wrap_lines(<<>>, _width, _indent), do: <<>>
  defp wrap_lines(raw, 68, indent), do: wrap_68(raw, indent, [])

  defp wrap_lines(raw, width, indent) do
    wrap_bytes(raw, width, width, indent, indent, [])
  end

  defp wrap_68(<<chunk::binary-size(68), rest::binary>>, indent, acc) do
    prefix = if acc == [], do: indent, else: <<"\n", indent::binary>>
    entry = <<prefix::binary, chunk::binary>>

    case rest do
      <<>> -> [entry | acc] |> :lists.reverse() |> :erlang.iolist_to_binary()
      _ -> wrap_68(rest, indent, [entry | acc])
    end
  end

  defp wrap_68(tail, indent, acc) do
    prefix = if acc == [], do: indent, else: <<"\n", indent::binary>>
    [<<prefix::binary, tail::binary>> | acc] |> :lists.reverse() |> :erlang.iolist_to_binary()
  end

  defp wrap_bytes(<<>>, _remaining, _width, _indent, line, acc) do
    [line | acc] |> :lists.reverse() |> :erlang.iolist_to_binary()
  end

  defp wrap_bytes(<<b::8, rest::binary>>, 0, width, indent, line, acc) do
    wrap_bytes(rest, width - 1, width, indent, <<"\n", indent::binary, b::8>>, [line | acc])
  end

  defp wrap_bytes(<<b::8, rest::binary>>, remaining, width, indent, line, acc) do
    wrap_bytes(rest, remaining - 1, width, indent, <<line::binary, b::8>>, acc)
  end

  @doc """
  Decodes an RFC 4648 Base64 binary (ignoring ASCII whitespace) into raw bytes.
  """
  @spec decode(binary(), non_neg_integer()) ::
          {:ok, binary()} | {:error, {:invalid_base64, non_neg_integer(), String.t()}}
  def decode(input, offset \\ 0) when is_binary(input) do
    cleaned = strip_ws(input, <<>>)
    decode_clean(cleaned, <<>>, offset)
  end

  defp strip_ws(<<>>, acc), do: acc

  defp strip_ws(<<b::8, rest::binary>>, acc) do
    if ascii_ws?(b) do
      strip_ws(rest, acc)
    else
      strip_ws(rest, <<acc::binary, b::8>>)
    end
  end

  defp decode_clean(<<>>, acc, _offset), do: {:ok, acc}

  defp decode_clean(<<c0::8, c1::8, ?=, ?=>>, acc, offset) do
    case {decode_sextet(c0), decode_sextet(c1)} do
      {{:ok, v0}, {:ok, v1}} ->
        if rem(v1, 16) == 0 do
          {:ok, <<acc::binary, v0::6, div(v1, 16)::2>>}
        else
          # Apple plists tolerate non-zero trailing pad bits, match standard permissive decode
          {:ok, <<acc::binary, v0::6, div(v1, 16)::2>>}
        end

      _ ->
        {:error, {:invalid_base64, offset, "invalid Base64 character"}}
    end
  end

  defp decode_clean(<<c0::8, c1::8, c2::8, ?=>>, acc, offset) do
    case {decode_sextet(c0), decode_sextet(c1), decode_sextet(c2)} do
      {{:ok, v0}, {:ok, v1}, {:ok, v2}} ->
        {:ok, <<acc::binary, v0::6, v1::6, div(v2, 4)::4>>}

      _ ->
        {:error, {:invalid_base64, offset, "invalid Base64 character"}}
    end
  end

  defp decode_clean(<<c0::8, c1::8, c2::8, c3::8, rest::binary>>, acc, offset) do
    case {decode_sextet(c0), decode_sextet(c1), decode_sextet(c2), decode_sextet(c3)} do
      {{:ok, v0}, {:ok, v1}, {:ok, v2}, {:ok, v3}} ->
        decode_clean(rest, <<acc::binary, v0::6, v1::6, v2::6, v3::6>>, offset)

      _ ->
        {:error, {:invalid_base64, offset, "invalid Base64 character"}}
    end
  end

  defp decode_clean(_bad, _acc, offset) do
    {:error, {:invalid_base64, offset, "incomplete Base64 quantum (length not divisible by 4)"}}
  end
end
