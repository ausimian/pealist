defmodule Pealist.Internal.Utf16 do
  @moduledoc """
  Pure ASCII and UTF-16BE (with surrogate pairs) codecs for `bplist00` strings.
  """

  @doc """
  Returns `true` iff every byte in `bin` is 7-bit ASCII (`< 0x80`).
  """
  @spec ascii?(binary()) :: boolean()
  def ascii?(<<>>), do: true
  def ascii?(<<b::8, rest::binary>>) when b < 128, do: ascii?(rest)
  def ascii?(_), do: false

  @doc """
  Validates and decodes `bin` as a 7-bit ASCII string.
  """
  @spec decode_ascii(binary(), non_neg_integer()) ::
          {:ok, String.t()} | {:error, {:invalid_string, non_neg_integer(), String.t()}}
  def decode_ascii(bin, offset \\ 0) when is_binary(bin) do
    if ascii?(bin) do
      {:ok, bin}
    else
      {:error, {:invalid_string, offset, "non-ASCII byte in bplist00 ASCII string"}}
    end
  end

  @doc """
  Returns `true` if `cp` is a valid Unicode scalar value (`0..0x10FFFF` excluding surrogates).
  """
  @spec valid_scalar?(integer()) :: boolean()
  def valid_scalar?(cp) when is_integer(cp) do
    (cp >= 0 and cp <= 0xD7FF) or (cp >= 0xE000 and cp <= 0x10FFFF)
  end

  def valid_scalar?(_), do: false

  @doc """
  Encodes a single Unicode scalar code point into 2 bytes (BMP) or 4 bytes (UTF-16BE surrogate pair).
  """
  @spec encode_code_point_be(non_neg_integer()) :: binary()
  def encode_code_point_be(cp) when is_integer(cp) and cp >= 0 and cp < 0x10000 do
    <<cp::big-unsigned-integer-size(16)>>
  end

  def encode_code_point_be(cp) when is_integer(cp) and cp >= 0x10000 and cp <= 0x10FFFF do
    u = cp - 0x10000
    hi = 0xD800 + div(u, 1024)
    lo = 0xDC00 + rem(u, 1024)
    <<hi::big-unsigned-integer-size(16), lo::big-unsigned-integer-size(16)>>
  end

  @doc """
  Decodes a single Unicode scalar code point from the head of a UTF-16BE binary,
  returning `{:ok, code_point, rest}` or `{:error, reason}`.
  """
  @spec decode_code_point_be(binary()) ::
          {:ok, non_neg_integer(), binary()} | {:error, String.t()}
  def decode_code_point_be(
        <<hi::big-unsigned-integer-size(16), lo::big-unsigned-integer-size(16), rest::binary>>
      )
      when hi >= 0xD800 and hi <= 0xDBFF and lo >= 0xDC00 and lo <= 0xDFFF do
    cp = 0x10000 + (hi - 0xD800) * 1024 + (lo - 0xDC00)
    {:ok, cp, rest}
  end

  def decode_code_point_be(<<hi::big-unsigned-integer-size(16), _::binary>>)
      when hi >= 0xD800 and hi <= 0xDBFF do
    {:error, "high surrogate not followed by valid low surrogate"}
  end

  def decode_code_point_be(<<lo::big-unsigned-integer-size(16), _::binary>>)
      when lo >= 0xDC00 and lo <= 0xDFFF do
    {:error, "unpaired low surrogate"}
  end

  def decode_code_point_be(<<u::big-unsigned-integer-size(16), rest::binary>>) do
    {:ok, u, rest}
  end

  def decode_code_point_be(_), do: {:error, "truncated UTF-16BE code unit"}

  @doc """
  Returns `true` iff `bin` is a valid UTF-8 binary (a sequence of Unicode scalars).
  """
  @spec valid_utf8?(term()) :: boolean()
  def valid_utf8?(<<>>), do: true
  def valid_utf8?(<<_cp::utf8, rest::binary>>), do: valid_utf8?(rest)
  def valid_utf8?(_), do: false

  @doc """
  Encodes a valid UTF-8 `String.t()` to raw UTF-16BE bytes (without BOM).
  """
  @spec encode_be_bytes(String.t()) :: binary()
  def encode_be_bytes(<<>>), do: <<>>

  def encode_be_bytes(<<cp::utf8, rest::binary>>) do
    <<encode_code_point_be(cp)::binary, encode_be_bytes(rest)::binary>>
  end

  @doc """
  Encodes a valid UTF-8 `String.t()` to UTF-16BE bytes (without BOM), returning
  `{code_unit_count, utf16be_bytes}`.
  """
  @spec encode_be(String.t()) :: {non_neg_integer(), binary()}
  def encode_be(str) when is_binary(str) do
    bytes = encode_be_bytes(str)
    {div(byte_size(bytes), 2), bytes}
  end

  @doc """
  Decodes a UTF-16BE binary into a UTF-8 `String.t()`.
  """
  @spec decode_be(binary(), non_neg_integer()) ::
          {:ok, String.t()} | {:error, {:invalid_utf16, non_neg_integer(), String.t()}}
  def decode_be(bytes, offset \\ 0) when is_binary(bytes) do
    case decode_be_bytes(bytes) do
      {:ok, str} -> {:ok, str}
      {:error, reason} -> {:error, {:invalid_utf16, offset, reason}}
    end
  end

  @doc """
  Decodes a UTF-16BE binary into a UTF-8 `String.t()`, returning `{:ok, str}` or `{:error, reason}`.
  """
  @spec decode_be_bytes(binary()) :: {:ok, String.t()} | {:error, String.t()}
  def decode_be_bytes(<<>>), do: {:ok, <<>>}

  def decode_be_bytes(bytes) do
    case decode_code_point_be(bytes) do
      {:ok, cp, rest} ->
        case decode_be_bytes(rest) do
          {:ok, tail} -> {:ok, <<cp::utf8, tail::binary>>}
          {:error, reason} -> {:error, reason}
        end

      {:error, reason} ->
        {:error, reason}
    end
  end
end
