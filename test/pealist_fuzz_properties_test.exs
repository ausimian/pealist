defmodule Pealist.FuzzPropertiesTest do
  use ExUnit.Case, async: true
  use ExUnitProperties

  alias Pealist.{Data, Date, Real, TestGenerators, Uid}
  alias Pealist.Internal.Bytes
  alias Pealist.Xml.Lexer

  defp assert_ok_or_error({:ok, _}), do: :ok
  defp assert_ok_or_error({:error, _}), do: :ok

  defp assert_ok_or_error(other),
    do: flunk("expected {:ok, _} or {:error, _}, got: #{inspect(other)}")

  defp mutate_binary(<<>>, _idx, _byte), do: <<>>

  defp mutate_binary(bin, idx, byte) do
    pos = rem(idx, byte_size(bin))
    <<prefix::binary-size(pos), _old::8, suffix::binary>> = bin
    <<prefix::binary, byte::8, suffix::binary>>
  end

  defp truncate_binary(<<>>, _idx), do: <<>>

  defp truncate_binary(bin, idx) do
    len = rem(idx, byte_size(bin))
    binary_part(bin, 0, len)
  end

  describe "decoder totality on arbitrary and malformed inputs" do
    property "Pealist.decode, decode_binary, and decode_xml never crash on arbitrary binaries" do
      check all(bytes <- StreamData.binary(max_length: 256)) do
        assert_ok_or_error(Pealist.decode(bytes))
        assert_ok_or_error(Pealist.decode_binary(bytes))
        assert_ok_or_error(Pealist.decode_xml(bytes))
        assert_ok_or_error(Lexer.tokenize(bytes))
      end
    end

    property "decode_binary never crashes on bplist00-prefixed random payloads" do
      check all(payload <- StreamData.binary(max_length: 256)) do
        bytes = <<"bplist00", payload::binary>>
        assert_ok_or_error(Pealist.decode_binary(bytes, max_depth: 32, max_nodes: 1_000))
      end
    end

    property "decode_binary never crashes on bit-flipped or truncated valid binary plists" do
      check all(
              val <- TestGenerators.binary_plist_value(),
              idx1 <- StreamData.non_negative_integer(),
              byte1 <- StreamData.byte(),
              idx2 <- StreamData.non_negative_integer()
            ) do
        {:ok, bin} = Pealist.encode_binary(val)
        flipped = mutate_binary(bin, idx1, byte1)
        truncated = truncate_binary(bin, idx2)

        assert_ok_or_error(Pealist.decode_binary(flipped, max_depth: 32, max_nodes: 2_000))
        assert_ok_or_error(Pealist.decode_binary(truncated, max_depth: 32, max_nodes: 2_000))
      end
    end

    property "decode_xml never crashes on bit-flipped or truncated valid XML plists" do
      check all(
              val <- TestGenerators.xml_plist_value(),
              idx1 <- StreamData.non_negative_integer(),
              byte1 <- StreamData.byte(),
              idx2 <- StreamData.non_negative_integer()
            ) do
        {:ok, xml} = Pealist.encode_xml(val)
        flipped = mutate_binary(xml, idx1, byte1)
        truncated = truncate_binary(xml, idx2)

        assert_ok_or_error(Pealist.decode_xml(flipped, max_depth: 32, max_nodes: 2_000))
        assert_ok_or_error(Pealist.decode_xml(truncated, max_depth: 32, max_nodes: 2_000))
      end
    end

    property "decode_xml never crashes on XML-like fuzzed strings with tags, entities, and CDATA" do
      fragment =
        StreamData.one_of([
          StreamData.member_of([
            "<plist>",
            "</plist>",
            "<plist/>",
            "<dict>",
            "</dict>",
            "<dict/>",
            "<array>",
            "</array>",
            "<array/>",
            "<key>",
            "</key>",
            "<key/>",
            "<string>",
            "</string>",
            "<integer>",
            "</integer>",
            "<real>",
            "</real>",
            "<data>",
            "</data>",
            "<date>",
            "</date>",
            "<true/>",
            "<false/>",
            "<!--",
            "-->",
            "<![CDATA[",
            "]]>",
            "<!DOCTYPE plist [",
            "]>",
            "<?xml",
            "?>",
            "&amp;",
            "&#x10FFFF;",
            "&#9999999999;",
            "&unknown;",
            "&",
            "<",
            ">",
            "\r\n",
            "\r"
          ]),
          StreamData.string(:ascii, max_length: 12)
        ])

      check all(parts <- StreamData.list_of(fragment, max_length: 20)) do
        doc = IO.iodata_to_binary(parts)
        assert_ok_or_error(Pealist.decode_xml(doc, max_depth: 32, max_nodes: 2_000))
      end
    end
  end

  describe "encoder totality on invalid inputs" do
    property "encoders reject invalid UTF-8 strings cleanly instead of crashing" do
      invalid_utf8 =
        StreamData.filter(
          StreamData.binary(min_length: 1, max_length: 16),
          &(not String.valid?(&1))
        )

      check all(bad <- invalid_utf8) do
        assert {:error, _} = Pealist.encode_binary(bad)
        assert {:error, _} = Pealist.encode_xml(bad)
        assert {:error, _} = Pealist.encode_binary(%{bad => 1})
        assert {:error, _} = Pealist.encode_xml(%{bad => 1})
      end
    end

    property "encode_xml rejects strings containing illegal XML 1.0 control characters" do
      illegal_cp =
        StreamData.one_of([
          StreamData.integer(0x00..0x08),
          StreamData.member_of([0x0B, 0x0C]),
          StreamData.integer(0x0E..0x1F),
          StreamData.member_of([0xFFFE, 0xFFFF])
        ])

      check all(
              prefix <- TestGenerators.xml_safe_string(),
              cp <- illegal_cp,
              suffix <- TestGenerators.xml_safe_string()
            ) do
        s = <<prefix::binary, cp::utf8, suffix::binary>>
        assert {:error, {:invalid_xml_char, ^cp}} = Pealist.encode_xml(s)
      end
    end

    property "encoders reject out-of-range UIDs cleanly instead of silently truncating" do
      pow2_64 = 18_446_744_073_709_551_616

      check all(u <- StreamData.integer(pow2_64..(pow2_64 * 100))) do
        uid = %Uid{value: u}
        assert {:error, _} = Pealist.encode_binary(uid)
        assert {:error, _} = Pealist.encode_xml(uid)
      end
    end

    property "encode_binary rejects out-of-range 128-bit integers" do
      out_of_range =
        StreamData.one_of([
          StreamData.map(StreamData.positive_integer(), &(Bytes.max_int128() + &1)),
          StreamData.map(StreamData.positive_integer(), &(Bytes.min_int128() - &1))
        ])

      check all(v <- out_of_range) do
        assert {:error, {:int_out_of_range, ^v}} = Pealist.encode_binary(v)
      end
    end

    property "encode_xml rejects non-finite dates cleanly" do
      check all(special <- StreamData.member_of([:nan, :infinity, :neg_infinity])) do
        assert {:error, {:invalid_date, ^special, _}} =
                 Pealist.encode_xml(%Date{seconds_since_2001: special})
      end
    end

    property "encoders reject unsupported Elixir terms cleanly" do
      non_list_tail =
        StreamData.one_of([
          StreamData.integer(),
          StreamData.atom(:alphanumeric),
          StreamData.string(:ascii, max_length: 8)
        ])

      improper_list =
        StreamData.bind(
          StreamData.list_of(StreamData.integer(), min_length: 1, max_length: 4),
          fn elems ->
            StreamData.map(non_list_tail, fn tail ->
              Enum.reduce(Enum.reverse(elems), tail, &[&1 | &2])
            end)
          end
        )

      malformed_data =
        StreamData.one_of([
          StreamData.integer(),
          StreamData.atom(:alphanumeric),
          StreamData.list_of(StreamData.byte(), max_length: 4),
          StreamData.constant(<<1::1>>)
        ])
        |> StreamData.map(&%Data{bytes: &1})

      malformed_real =
        StreamData.one_of([
          StreamData.integer(),
          StreamData.string(:ascii, max_length: 8),
          StreamData.member_of([nil, :bad, :inf, :neg_inf])
        ])
        |> StreamData.map(&%Real{value: &1})

      unsupported =
        StreamData.one_of([
          StreamData.member_of([:atom, nil, :ok, self(), {1, 2}]),
          StreamData.map(StreamData.integer(), &%{&1 => "non-string-key"}),
          improper_list,
          malformed_data,
          malformed_real
        ])

      check all(
              val <- unsupported,
              pretty <- StreamData.boolean()
            ) do
        assert {:error, {:unsupported_value, _}} = Pealist.encode_binary(val)
        assert {:error, {:unsupported_value, _}} = Pealist.encode_xml(val, pretty: pretty)
      end
    end

    property "encoders reject malformed dates cleanly" do
      malformed_secs =
        StreamData.one_of([
          StreamData.integer(),
          StreamData.string(:ascii, max_length: 16),
          StreamData.member_of([nil, :bad, :inf, {}])
        ])

      check all(secs <- malformed_secs) do
        val = %Date{seconds_since_2001: secs}
        assert {:error, {:invalid_date, ^secs, _}} = Pealist.encode_binary(val)
        assert {:error, {:invalid_date, ^secs, _}} = Pealist.encode_xml(val)
      end
    end
  end
end
