defmodule Pealist.Utf16LawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias Pealist.Internal.Utf16

  laws "Pealist UTF-16BE surrogate pair, whole-string, and ASCII codecs",
    options: [maxHeartbeats: 1_000_000] do
    postlude("postlude/utf16")

    termination_suffix(&Utf16.decode_be_bytes/1, ~LEAN"""
    partial_fixpoint
    """)

    law(unicode_scalar_roundtrip(cp, rest),
      requires: Utf16.valid_scalar?(cp) and is_binary(rest),
      ensures:
        Utf16.decode_code_point_be(<<Utf16.encode_code_point_be(cp)::binary, rest::binary>>) ===
          {:ok, cp, rest},
      proof: ~LEAN"""
      exact scalar_roundtrip cp rest requires
      """
    )

    law(utf16_string_roundtrip(str),
      requires: Utf16.valid_utf8?(str),
      ensures: Utf16.decode_be(Utf16.encode_be_bytes(str), 0) === {:ok, str},
      proof: ~LEAN"""
      exact string_roundtrip «unicode_scalar_roundtrip/2» str requires
      """
    )

    law(ascii_roundtrip(bin),
      requires: is_binary(bin) and Utf16.ascii?(bin),
      ensures: Utf16.decode_ascii(bin, 0) === {:ok, bin},
      proof: ~LEAN"""
      exact ascii_roundtrip_proof bin requires
      """
    )
  end
end
