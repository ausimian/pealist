defmodule Pealist.Internal.Bytes do
  @moduledoc """
  Big-endian integer packing, Apple `bplist00` 128-bit integer codec, and
  BEAM-safe IEEE-754 float32/float64 binary codecs.
  """

  alias Pealist.Real

  @pow2_8 256
  @pow2_16 65_536
  @pow2_32 4_294_967_296
  @pow2_63 9_223_372_036_854_775_808
  @pow2_64 18_446_744_073_709_551_616
  @pow2_127 170_141_183_460_469_231_731_687_303_715_884_105_728
  @pow2_128 340_282_366_920_938_463_463_374_607_431_768_211_456

  @min_int128 -@pow2_127
  @max_int128 @pow2_127 - 1
  @min_int64 -@pow2_63

  @spec min_int128() :: integer()
  def min_int128, do: @min_int128

  @spec max_int128() :: integer()
  def max_int128, do: @max_int128

  @spec encode_uint_be(non_neg_integer(), 1 | 2 | 4 | 8 | 16) :: binary()
  def encode_uint_be(val, 1), do: <<val::big-unsigned-integer-size(8)>>
  def encode_uint_be(val, 2), do: <<val::big-unsigned-integer-size(16)>>
  def encode_uint_be(val, 4), do: <<val::big-unsigned-integer-size(32)>>
  def encode_uint_be(val, 8), do: <<val::big-unsigned-integer-size(64)>>
  def encode_uint_be(val, 16), do: <<val::big-unsigned-integer-size(128)>>

  def encode_uint_be(val, width) when is_integer(width) and width >= 0 do
    <<val::big-unsigned-integer-size(width * 8)>>
  end

  @spec decode_uint_be(binary(), non_neg_integer()) :: {:ok, non_neg_integer()} | :error
  def decode_uint_be(<<val::big-unsigned-integer-size(8)>>, 1), do: {:ok, val}
  def decode_uint_be(<<val::big-unsigned-integer-size(16)>>, 2), do: {:ok, val}
  def decode_uint_be(<<val::big-unsigned-integer-size(32)>>, 4), do: {:ok, val}
  def decode_uint_be(<<val::big-unsigned-integer-size(64)>>, 8), do: {:ok, val}
  def decode_uint_be(<<val::big-unsigned-integer-size(128)>>, 16), do: {:ok, val}

  def decode_uint_be(bytes, width)
      when is_binary(bytes) and is_integer(width) and width >= 0 and byte_size(bytes) == width do
    <<val::big-unsigned-integer-size(width * 8)>> = bytes
    {:ok, val}
  end

  def decode_uint_be(_bytes, _width), do: :error

  @spec read_uint_be(binary(), non_neg_integer(), non_neg_integer()) ::
          {:ok, non_neg_integer()} | {:error, {:unexpected_eof, non_neg_integer(), String.t()}}
  def read_uint_be(bytes, pos, width)
      when is_binary(bytes) and is_integer(pos) and pos >= 0 and is_integer(width) and width >= 0 do
    if pos + width <= byte_size(bytes) do
      <<_::binary-size(pos), slice::binary-size(width), _::binary>> = bytes
      <<val::big-unsigned-integer-size(width * 8)>> = slice
      {:ok, val}
    else
      {:error, {:unexpected_eof, pos, "big-endian unsigned integer"}}
    end
  end

  @doc """
  Chooses the minimal Apple `CFBinaryPList.c`-compliant integer encoding:
  `{:ok, {size_exponent, byte_count, unsigned_payload}}`.

  - 1, 2, 4 bytes are unsigned
  - 8 bytes is signed 64-bit two's complement
  - 16 bytes is signed 128-bit two's complement (also used for `UInt64 >= 2^63`)
  """
  @spec encode_plist_int_spec(integer()) ::
          {:ok, {0..4, 1 | 2 | 4 | 8 | 16, non_neg_integer()}}
          | {:error, {:int_out_of_range, integer()}}
  def encode_plist_int_spec(v) when is_integer(v) and (v < @min_int128 or v > @max_int128) do
    {:error, {:int_out_of_range, v}}
  end

  def encode_plist_int_spec(v) when is_integer(v) and v < 0 do
    if v >= @min_int64 do
      {:ok, {3, 8, v + @pow2_64}}
    else
      {:ok, {4, 16, v + @pow2_128}}
    end
  end

  def encode_plist_int_spec(v) when is_integer(v) do
    encode_nonneg_plist_int_spec(v)
  end

  defp encode_nonneg_plist_int_spec(v) do
    cond do
      v < @pow2_8 -> {:ok, {0, 1, v}}
      v < @pow2_16 -> {:ok, {1, 2, v}}
      v < @pow2_32 -> {:ok, {2, 4, v}}
      v < @pow2_63 -> {:ok, {3, 8, v}}
      true -> {:ok, {4, 16, v}}
    end
  end

  @doc """
  Encodes a complete `bplist00` integer object (marker byte `0x1n` + big-endian payload).
  """
  @spec encode_plist_int(integer()) ::
          {:ok, binary()} | {:error, {:int_out_of_range, integer()}}
  def encode_plist_int(v) when is_integer(v) do
    case encode_plist_int_spec(v) do
      {:error, _} = err ->
        err

      {:ok, {exp, width, payload}} ->
        marker = 0x10 + exp
        {:ok, <<marker::8, encode_uint_be(payload, width)::binary>>}
    end
  end

  @doc """
  Decodes a `bplist00` integer payload binary of `byte_count` bytes (`1, 2, 4, 8, 16`).
  """
  @spec decode_plist_int(binary(), non_neg_integer()) ::
          {:ok, integer()} | {:error, {:invalid_integer, non_neg_integer(), String.t()}}
  def decode_plist_int(<<u::big-unsigned-integer-size(8)>>, 1), do: {:ok, u}
  def decode_plist_int(<<u::big-unsigned-integer-size(16)>>, 2), do: {:ok, u}
  def decode_plist_int(<<u::big-unsigned-integer-size(32)>>, 4), do: {:ok, u}

  def decode_plist_int(<<u::big-unsigned-integer-size(64)>>, 8) do
    if u < @pow2_63, do: {:ok, u}, else: {:ok, u - @pow2_64}
  end

  def decode_plist_int(<<u::big-unsigned-integer-size(128)>>, 16) do
    if u < @pow2_127, do: {:ok, u}, else: {:ok, u - @pow2_128}
  end

  def decode_plist_int(_bytes, _width),
    do: {:error, {:invalid_integer, 0, "unsupported or truncated bplist00 integer"}}

  @doc """
  Minimal byte width in `{1, 2, 4, 8}` able to represent `max_val` (`0 <= max_val < 2^64`).
  """
  @spec min_width_1248(non_neg_integer()) :: {:ok, 1 | 2 | 4 | 8} | :error
  def min_width_1248(max_val) when is_integer(max_val) and max_val >= 0 do
    cond do
      max_val < @pow2_8 -> {:ok, 1}
      max_val < @pow2_16 -> {:ok, 2}
      max_val < @pow2_32 -> {:ok, 4}
      max_val < @pow2_64 -> {:ok, 8}
      true -> :error
    end
  end

  @doc """
  Minimal byte width in `{1, 2, 4, 8}` for a `bplist00` UID (`0 <= v < 2^64`).
  """
  @spec min_uid_width(non_neg_integer()) :: 1 | 2 | 4 | 8
  def min_uid_width(v) when is_integer(v) and v >= 0 do
    cond do
      v < @pow2_8 -> 1
      v < @pow2_16 -> 2
      v < @pow2_32 -> 4
      true -> 8
    end
  end

  @doc """
  Encodes a float or `%Pealist.Real{}` into its exact 8-byte IEEE-754 big-endian binary64 representation.
  """
  @spec encode_real64_be(float() | Real.t()) :: binary()
  def encode_real64_be(f) when is_float(f), do: <<f::big-float-size(64)>>
  def encode_real64_be(%Real{value: f}) when is_float(f), do: <<f::big-float-size(64)>>
  def encode_real64_be(%Real{value: :infinity}), do: <<0x7F, 0xF0, 0, 0, 0, 0, 0, 0>>
  def encode_real64_be(%Real{value: :neg_infinity}), do: <<0xFF, 0xF0, 0, 0, 0, 0, 0, 0>>
  def encode_real64_be(%Real{value: :nan}), do: <<0x7F, 0xF8, 0, 0, 0, 0, 0, 0>>

  @doc """
  Encodes a `Pealist.Date.seconds()` value into 8-byte IEEE-754 big-endian binary64.
  """
  @spec encode_date_secs64_be(float() | :infinity | :neg_infinity | :nan) :: binary()
  def encode_date_secs64_be(f) when is_float(f), do: <<f::big-float-size(64)>>
  def encode_date_secs64_be(:infinity), do: <<0x7F, 0xF0, 0, 0, 0, 0, 0, 0>>
  def encode_date_secs64_be(:neg_infinity), do: <<0xFF, 0xF0, 0, 0, 0, 0, 0, 0>>
  def encode_date_secs64_be(:nan), do: <<0x7F, 0xF8, 0, 0, 0, 0, 0, 0>>

  @doc """
  Decodes an 8-byte IEEE-754 big-endian binary64 into either a native `float()`
  (for finite values) or `%Pealist.Real{}` (for `NaN`, `+Inf`, `-Inf`).
  """
  @spec decode_float64_be(binary()) :: {:ok, float() | Real.t()} | :error
  def decode_float64_be(<<sign::1, 2047::11, 0::52>>) do
    if sign == 1, do: {:ok, Real.neg_infinity()}, else: {:ok, Real.infinity()}
  end

  def decode_float64_be(<<_sign::1, 2047::11, _frac::52>>), do: {:ok, Real.nan()}
  def decode_float64_be(<<f::big-float-size(64)>>), do: {:ok, f}
  def decode_float64_be(_), do: :error

  @doc """
  Decodes a 4-byte IEEE-754 big-endian binary32 into either a native `float()`
  (for finite values) or `%Pealist.Real{}` (for `NaN`, `+Inf`, `-Inf`).
  """
  @spec decode_float32_be(binary()) :: {:ok, float() | Real.t()} | :error
  def decode_float32_be(<<sign::1, 255::8, 0::23>>) do
    if sign == 1, do: {:ok, Real.neg_infinity()}, else: {:ok, Real.infinity()}
  end

  def decode_float32_be(<<_sign::1, 255::8, _frac::23>>), do: {:ok, Real.nan()}
  def decode_float32_be(<<f::big-float-size(32)>>), do: {:ok, f}
  def decode_float32_be(_), do: :error

  @doc """
  Unwraps a decoded float64 value into `Pealist.Date.seconds()`.
  """
  @spec decode_date_secs64_be(binary()) ::
          {:ok, float() | :infinity | :neg_infinity | :nan} | :error
  def decode_date_secs64_be(bin) do
    case decode_float64_be(bin) do
      {:ok, %Real{value: v}} -> {:ok, v}
      {:ok, f} when is_float(f) -> {:ok, f}
      :error -> :error
    end
  end
end
