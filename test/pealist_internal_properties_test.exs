defmodule Pealist.InternalPropertiesTest do
  use ExUnit.Case, async: true
  use ExUnitProperties

  alias Pealist.{Date, Dict, Real, TestGenerators}
  alias Pealist.Internal.{Base64, Bytes, Iso8601}
  alias Pealist.Xml.Decode, as: XmlDecode

  describe "Pealist.Internal.Base64" do
    property "decode(encode(bytes)) round-trips for all binaries" do
      check all(bytes <- StreamData.binary(max_length: 128)) do
        encoded = Base64.encode(bytes)
        assert {:ok, ^bytes} = Base64.decode(encoded)
      end
    end

    property "decode(encode_wrapped(bytes, width, indent)) round-trips for all widths and indents" do
      ws_indent = StreamData.string([?\s, ?\t], max_length: 6)

      check all(
              bytes <- StreamData.binary(max_length: 160),
              width <- StreamData.integer(0..80),
              indent <- ws_indent
            ) do
        wrapped = Base64.encode_wrapped(bytes, width, indent)
        assert {:ok, ^bytes} = Base64.decode(wrapped)
      end
    end

    property "decode ignores arbitrary injected ASCII whitespace" do
      ws_char = StreamData.member_of([" ", "\t", "\n", "\r", "\r\n"])

      check all(
              bytes <- StreamData.binary(max_length: 64),
              ws_chunks <- StreamData.list_of(ws_char, max_length: 16)
            ) do
        encoded = Base64.encode(bytes)
        chars = for <<b::8 <- encoded>>, do: <<b::8>>

        interleaved =
          chars
          |> Enum.with_index()
          |> Enum.map(fn {ch, idx} ->
            ws = Enum.at(ws_chunks, rem(idx, max(length(ws_chunks), 1)), "")
            [ws, ch]
          end)
          |> IO.iodata_to_binary()

        assert {:ok, ^bytes} = Base64.decode(interleaved)
      end
    end

    property "decode is total on arbitrary binaries" do
      check all(input <- StreamData.binary(max_length: 128)) do
        assert match?({:ok, _}, Base64.decode(input)) or
                 match?({:error, {:invalid_base64, _, _}}, Base64.decode(input))
      end
    end
  end

  describe "Pealist.Internal.Iso8601" do
    property "format and parse round-trip across the full 0001..9999 year range" do
      check all(date <- TestGenerators.plist_date_xml()) do
        assert {:ok, iso} = Iso8601.format(date)
        assert {:ok, ^date} = Iso8601.parse(iso)
      end
    end

    property "format rejects dates outside 0001..9999" do
      out_of_range =
        StreamData.one_of([
          StreamData.map(
            StreamData.positive_integer(),
            &Date.of_apple_seconds(TestGenerators.max_iso_apple_secs() + &1)
          ),
          StreamData.map(
            StreamData.positive_integer(),
            &Date.of_apple_seconds(TestGenerators.min_iso_apple_secs() - &1)
          )
        ])

      check all(date <- out_of_range) do
        assert {:error, {:invalid_date, _, _}} = Iso8601.format(date)
      end
    end

    property "parse is total on arbitrary strings and long fractional second tails" do
      check all(input <- StreamData.binary(max_length: 128)) do
        res = Iso8601.parse(input)
        assert match?({:ok, %Date{}}, res) or match?({:error, {:invalid_date, _, _}}, res)
      end
    end

    property "parse handles arbitrarily long fractional second digits without crashing" do
      check all(
              len <- StreamData.integer(1..400),
              digit <- StreamData.integer(?0..?9)
            ) do
        frac = String.duplicate(<<digit::8>>, len)
        input = "2026-06-15T12:34:56.#{frac}Z"
        assert {:ok, %Date{seconds_since_2001: secs}} = Iso8601.parse(input)
        assert is_float(secs)
      end
    end
  end

  describe "Pealist.Internal.Bytes" do
    property "float64 encode/decode preserves exact IEEE-754 bit patterns and special values" do
      check all(r <- TestGenerators.plist_real()) do
        bin = Bytes.encode_real64_be(r)
        assert byte_size(bin) == 8
        assert {:ok, decoded} = Bytes.decode_float64_be(bin)
        assert TestGenerators.deep_bit_equal?(decoded, r)
      end
    end

    property "decode_float32_be is total on all 4-byte binaries" do
      check all(bin <- StreamData.binary(length: 4)) do
        assert {:ok, val} = Bytes.decode_float32_be(bin)
        assert is_float(val) or match?(%Real{}, val)
      end
    end

    property "decode_uint_be(encode_uint_be(v, w), w) round-trips for widths 1, 2, 4, 8, 16" do
      check all(
              width <- StreamData.member_of([1, 2, 4, 8, 16]),
              max_v = Bitwise.bsl(1, width * 8) - 1,
              v <- StreamData.integer(0..max_v)
            ) do
        encoded = Bytes.encode_uint_be(v, width)
        assert byte_size(encoded) == width
        assert {:ok, ^v} = Bytes.decode_uint_be(encoded, width)
        assert {:ok, ^v} = Bytes.read_uint_be(encoded, 0, width)
      end
    end
  end

  describe "Pealist.Dict" do
    property "normalize_entries(:last_wins) has unique keys, maps each key to its last value, and preserves first-seen order" do
      key_gen = StreamData.member_of(["a", "b", "c", "d", ""])
      entry_gen = StreamData.tuple({key_gen, StreamData.integer(-10..10)})

      check all(entries <- StreamData.list_of(entry_gen, max_length: 20)) do
        assert {:ok, norm} = Dict.normalize_entries(entries, :last_wins)
        keys = Enum.map(norm, &elem(&1, 0))
        expected_order = entries |> Enum.map(&elem(&1, 0)) |> Enum.uniq()

        assert keys == expected_order

        for {k, v} <- norm do
          assert Dict.get(entries, k) == {:ok, v}
        end
      end
    end

    property "normalize_entries(:error) succeeds if and only if all keys are unique" do
      key_gen = StreamData.member_of(["a", "b", "c", "d", "e"])
      entry_gen = StreamData.tuple({key_gen, StreamData.integer()})

      check all(entries <- StreamData.list_of(entry_gen, max_length: 12)) do
        keys = Enum.map(entries, &elem(&1, 0))
        unique? = length(keys) == length(Enum.uniq(keys))

        case Dict.normalize_entries(entries, :error) do
          {:ok, ^entries} ->
            assert unique?

          {:error, {:duplicate_key, dup}} ->
            refute unique?
            assert dup in keys
        end
      end
    end

    property "normalize_entries(:preserve_all) is the identity function" do
      entry_gen =
        StreamData.tuple({StreamData.string(:ascii, max_length: 5), StreamData.integer()})

      check all(entries <- StreamData.list_of(entry_gen, max_length: 15)) do
        assert {:ok, ^entries} = Dict.normalize_entries(entries, :preserve_all)
      end
    end

    property "to_entries(map, true) returns keys in sorted order with identical entries" do
      check all(
              map <-
                StreamData.map_of(StreamData.string(:ascii, max_length: 8), StreamData.integer(),
                  max_length: 15
                )
            ) do
        sorted = Dict.to_entries(map, true)
        keys = Enum.map(sorted, &elem(&1, 0))
        assert keys == Enum.sort(keys)
        assert Map.new(sorted) == map
      end
    end
  end

  describe "Pealist.Xml.Decode numeric parsers" do
    property "parse_xml_int round-trips decimal and hex integers with optional sign and whitespace" do
      ws = StreamData.string([?\s, ?\t, ?\n], max_length: 3)

      check all(
              n <- TestGenerators.plist_int(),
              base <- StreamData.member_of([10, 16]),
              prefix_ws <- ws,
              suffix_ws <- ws,
              plus? <- StreamData.boolean()
            ) do
        sign =
          cond do
            n < 0 -> "-"
            plus? -> "+"
            true -> ""
          end

        digits = Integer.to_string(abs(n), base)
        body = if base == 16, do: "0x" <> digits, else: digits
        raw = prefix_ws <> sign <> body <> suffix_ws

        assert {:ok, ^n} = XmlDecode.parse_xml_int(raw)
      end
    end

    property "parse_xml_int rejects double signs and is total on arbitrary strings" do
      check all(
              s1 <- StreamData.member_of(["+", "-"]),
              s2 <- StreamData.member_of(["+", "-"]),
              n <- StreamData.non_negative_integer()
            ) do
        assert {:error, {:invalid_integer, _, _}} = XmlDecode.parse_xml_int("#{s1}#{s2}#{n}")
        assert {:error, {:invalid_integer, _, _}} = XmlDecode.parse_xml_int("#{s1}0x#{s2}#{n}")
      end

      check all(raw <- StreamData.string(:ascii, max_length: 32)) do
        res = XmlDecode.parse_xml_int(raw)
        assert match?({:ok, _}, res) or match?({:error, {:invalid_integer, _, _}}, res)
      end
    end

    property "parse_xml_real handles extreme underflow as zero and extreme overflow as infinity" do
      check all(
              exp <- StreamData.integer(400..2000),
              neg? <- StreamData.boolean()
            ) do
        sign = if neg?, do: "-", else: ""

        assert {:ok, underflowed} = XmlDecode.parse_xml_real("#{sign}1.0e-#{exp}")
        assert is_float(underflowed)
        assert underflowed == 0.0

        expected_inf = if neg?, do: Real.neg_infinity(), else: Real.infinity()
        assert {:ok, ^expected_inf} = XmlDecode.parse_xml_real("#{sign}1.0e#{exp}")
      end
    end

    property "parse_xml_real is total on arbitrary strings" do
      check all(raw <- StreamData.string(:ascii, max_length: 32)) do
        res = XmlDecode.parse_xml_real(raw)
        assert match?({:ok, _}, res) or match?({:error, {:invalid_float, _, _}}, res)
      end
    end
  end
end
