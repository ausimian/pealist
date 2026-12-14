defmodule Pealist.CodecLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias Pealist.Binary.Decode, as: BinaryDecode
  alias Pealist.Internal.Utf16
  alias Pealist.Xml.Decode, as: XmlDecode
  alias Pealist.Xml.{Lexer, Pos}

  laws "Pealist XML integer parser and lexer",
    options: [maxHeartbeats: 1_000_000] do
    postlude("postlude/xml_lexer")

    law(parse_xml_int_single_digit(d, offset),
      requires: is_integer(d) and d >= ?0 and d <= ?9 and is_integer(offset),
      ensures: XmlDecode.parse_xml_int(<<" ", d::8, "\n">>, offset) === {:ok, d - ?0},
      proof: ~LEAN"""
      exact parse_xml_int_single_digit_proof d offset requires
      """
    )

    law(lexer_pos_at_zero(bytes),
      requires: is_binary(bytes),
      ensures: Lexer.pos_to_xml_pos(bytes, 0) === %Pos{byte_offset: 0, line: 1, col: 1},
      proof: ~LEAN"""
      exact lexer_pos_at_zero_proof bytes requires
      """
    )

    law(lexer_tokenize_empty(bom?),
      requires: is_boolean(bom?),
      ensures: Lexer.tokenize(if(bom?, do: <<0xEF, 0xBB, 0xBF>>, else: <<>>)) === {:ok, []},
      proof: ~LEAN"""
      exact lexer_tokenize_empty_proof bom? requires
      """
    )
  end

  laws "Pealist binary decoder",
    options: [maxHeartbeats: 1_000_000] do
    postlude("postlude/decode_binary")

    termination_suffix(&Utf16.decode_be_bytes/1, ~LEAN"partial_fixpoint")
    termination_suffix(&BinaryDecode.decode_object/5, ~LEAN"partial_fixpoint")
    termination_suffix(&BinaryDecode.decode_by_marker/5, ~LEAN"partial_fixpoint")
    termination_suffix(&BinaryDecode.decode_dict_pairs/6, ~LEAN"partial_fixpoint")
    termination_suffix(&BinaryDecode.decode_ref_list/6, ~LEAN"partial_fixpoint")

    law(decode_binary_rejects_bad_header(rest),
      requires: is_binary(rest) and byte_size(rest) >= 39,
      ensures:
        Pealist.decode_binary(<<0, rest::binary>>) ===
          {:error, {:invalid_header, "expected 'bplist00' header"}},
      proof: ~LEAN"""
      exact decode_binary_rejects_bad_header_proof rest requires
      """
    )
  end

  laws "Pealist XML decoder",
    options: [maxHeartbeats: 1_000_000] do
    postlude("postlude/decode_xml")

    cutoff(&XmlDecode.parse_xml_real/2)
    cutoff(&Pealist.Internal.Base64.decode/2)
    cutoff(&Pealist.Internal.Iso8601.parse/2)

    termination_suffix(&XmlDecode.parse_value/5, ~LEAN"partial_fixpoint")
    termination_suffix(&XmlDecode.parse_open/8, ~LEAN"partial_fixpoint")
    termination_suffix(&XmlDecode.parse_dict_entries/6, ~LEAN"partial_fixpoint")
    termination_suffix(&XmlDecode.parse_array_items/6, ~LEAN"partial_fixpoint")

    law(decode_xml_rejects_empty(bom?),
      requires: is_boolean(bom?),
      ensures:
        match?(
          {:error, {:unexpected_tag, _, "<plist>", "EOF"}},
          Pealist.decode_xml(if(bom?, do: <<0xEF, 0xBB, 0xBF>>, else: <<>>))
        ),
      proof: ~LEAN"""
      exact decode_xml_rejects_empty_proof bom? requires
      """
    )
  end

  laws "Pealist binary and XML encoders",
    options: [maxHeartbeats: 1_000_000] do
    postlude("postlude/encode_codec")

    cutoff(&Pealist.Encoder.DateTime.to_plist/1)
    cutoff(&Pealist.Internal.Base64.encode/1)
    cutoff(&Pealist.Internal.Base64.encode_wrapped/3)
    cutoff(&Pealist.Internal.Iso8601.format/1)

    law(encode_binary_rejects_non_bool_atom(a),
      requires: is_atom(a) and a !== true and a !== false,
      ensures: Pealist.encode_binary(a) === {:error, {:unsupported_value, a}},
      proof: ~LEAN"""
      exact encode_binary_rejects_non_bool_atom_proof a requires
      """
    )

    law(encode_xml_rejects_non_bool_atom(a),
      requires: is_atom(a) and a !== true and a !== false,
      ensures: Pealist.encode_xml(a) === {:error, {:unsupported_value, a}},
      proof: ~LEAN"""
      exact encode_xml_rejects_non_bool_atom_proof a requires
      """
    )
  end
end
