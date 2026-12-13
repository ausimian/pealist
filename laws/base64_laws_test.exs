defmodule Pealist.Base64LawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias Pealist.Internal.Base64

  laws "Pealist RFC 4648 Base64 sextet and full codec invariants",
    options: [maxHeartbeats: 1_000_000] do
    postlude("postlude/base64")

    law(sextet_roundtrip(v),
      requires: is_integer(v) and v >= 0 and v < 64,
      ensures: Base64.decode_sextet(Base64.encode_sextet(v)) === {:ok, v},
      proof: ~LEAN"""
      exact sextet_roundtrip_proof v requires
      """
    )

    law(sextet_not_pad_or_ws(v),
      requires: is_integer(v) and v >= 0 and v < 64,
      ensures: Base64.encode_sextet(v) !== ?= and not Base64.ascii_ws?(Base64.encode_sextet(v)),
      proof: ~LEAN"""
      exact sextet_not_pad_or_ws_proof v requires
      """
    )

    law(base64_length_mod_4(bytes),
      requires: is_binary(bytes),
      ensures: rem(byte_size(Base64.encode(bytes)), 4) === 0,
      proof: ~LEAN"""
      exact base64_length_mod_4_proof bytes requires
      """
    )
  end
end
