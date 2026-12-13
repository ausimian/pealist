defmodule Pealist.BytesLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias Pealist.Internal.Bytes

  @min_int128 -170_141_183_460_469_231_731_687_303_715_884_105_728
  @max_int128 170_141_183_460_469_231_731_687_303_715_884_105_727
  @pow2_64 18_446_744_073_709_551_616

  def bplist_int_roundtrips?(v) do
    case Bytes.encode_plist_int(v) do
      {:ok, <<0x1::4, _exp::4, payload::binary>>} ->
        Bytes.decode_plist_int(payload, byte_size(payload)) === {:ok, v}

      _ ->
        false
    end
  end

  def min_width_valid?(n) do
    case Bytes.min_width_1248(n) do
      {:ok, 1} -> n < 256
      {:ok, 2} -> n < 65_536
      {:ok, 4} -> n < 4_294_967_296
      {:ok, 8} -> n < @pow2_64
      _ -> false
    end
  end

  laws "Pealist bplist00 128-bit integer and big-endian byte packing",
    options: [maxHeartbeats: 1_000_000] do
    postlude("postlude/bytes")

    law(bplist_int_roundtrip(v),
      requires: is_integer(v) and v >= @min_int128 and v <= @max_int128,
      ensures: bplist_int_roundtrips?(v),
      proof: ~LEAN"""
      exact bplist_int_roundtrip_proof v requires
      """
    )

    law(bplist_int_out_of_range(v),
      requires: is_integer(v) and (v < @min_int128 or v > @max_int128),
      ensures: Bytes.encode_plist_int(v) === {:error, {:int_out_of_range, v}},
      proof: ~LEAN"""
      exact bplist_int_out_of_range_proof v requires
      """
    )

    law(min_width_1248_valid(n),
      requires: is_integer(n) and n >= 0 and n < @pow2_64,
      ensures: min_width_valid?(n),
      proof: ~LEAN"""
      exact min_width_1248_valid_proof n requires
      """
    )
  end
end
