defmodule Pealist.PropertiesTest do
  use ExUnit.Case, async: true
  use ExUnitProperties

  alias Pealist.Binary.Decode, as: BinaryDecode
  alias Pealist.{Data, TestGenerators, Uid}

  describe "binary bplist00 properties" do
    property "round-trips arbitrary nested plist trees bit-exactly across encode options" do
      check all(
              val <- TestGenerators.binary_plist_value(),
              dedup <- StreamData.boolean(),
              sort_keys <- StreamData.boolean()
            ) do
        assert {:ok, bin} =
                 Pealist.encode_binary(val, deduplicate: dedup, sort_dict_keys: sort_keys)

        assert Pealist.detect_format(bin) == :binary
        assert {:ok, decoded} = Pealist.decode(bin)
        assert TestGenerators.deep_bit_equal?(decoded, val)
      end
    end

    property "deduplication never increases encoded size and preserves decoded semantics" do
      check all(val <- TestGenerators.binary_plist_value()) do
        assert {:ok, dedup_bin} = Pealist.encode_binary(val, deduplicate: true)
        assert {:ok, raw_bin} = Pealist.encode_binary(val, deduplicate: false)
        assert byte_size(dedup_bin) <= byte_size(raw_bin)
        assert {:ok, dec_dedup} = Pealist.decode_binary(dedup_bin)
        assert {:ok, dec_raw} = Pealist.decode_binary(raw_bin)
        assert TestGenerators.deep_bit_equal?(dec_dedup, val)
        assert TestGenerators.deep_bit_equal?(dec_raw, val)
      end
    end

    property "round-trips large object tables (>255 unique objects) exercising multi-byte refs and offsets" do
      check all(
              count <- StreamData.integer(260..320),
              prefix <- StreamData.string(:ascii, min_length: 1, max_length: 8),
              max_runs: 15
            ) do
        items = for i <- 1..count, do: "#{prefix}-#{i}"
        assert {:ok, bin} = Pealist.encode_binary(items)
        assert {:ok, trailer} = BinaryDecode.parse_trailer(bin)
        assert trailer.object_ref_size >= 2
        assert trailer.offset_int_size >= 2
        assert {:ok, ^items} = Pealist.decode_binary(bin)
      end
    end

    property "strings and raw Data blobs with identical bytes never collide in intern table" do
      check all(s <- TestGenerators.binary_plist_string()) do
        pair = [s, Data.new(s), s, Data.new(s)]
        assert {:ok, bin} = Pealist.encode_binary(pair, deduplicate: true)
        assert {:ok, ^pair} = Pealist.decode_binary(bin)
      end
    end
  end

  describe "XML plist 1.0 properties" do
    property "round-trips arbitrary nested plist trees in pretty and compact modes" do
      check all(
              val <- TestGenerators.xml_plist_value(),
              pretty <- StreamData.boolean(),
              sort_keys <- StreamData.boolean()
            ) do
        assert {:ok, xml} = Pealist.encode_xml(val, pretty: pretty, sort_dict_keys: sort_keys)
        assert Pealist.detect_format(xml) == :xml
        assert {:ok, decoded} = Pealist.decode(xml)
        assert TestGenerators.deep_bit_equal?(decoded, val)
      end
    end

    property "CF$UID dicts toggle cleanly with decode_xml_uid_dicts" do
      check all(
              %Uid{value: n} = uid <- TestGenerators.plist_uid(),
              pretty <- StreamData.boolean()
            ) do
        assert {:ok, xml} = Pealist.encode_xml(uid, pretty: pretty)
        assert {:ok, ^uid} = Pealist.decode_xml(xml, decode_xml_uid_dicts: true)
        assert {:ok, %{"CF$UID" => ^n}} = Pealist.decode_xml(xml, decode_xml_uid_dicts: false)
      end
    end
  end

  describe "cross-format equivalence properties" do
    property "binary and XML codecs decode to bit-identical values on the shared domain" do
      check all(
              val <- TestGenerators.shared_plist_value(),
              pretty <- StreamData.boolean(),
              dedup <- StreamData.boolean()
            ) do
        assert {:ok, bin} = Pealist.encode_binary(val, deduplicate: dedup)
        assert {:ok, xml} = Pealist.encode_xml(val, pretty: pretty)
        assert {:ok, from_bin} = Pealist.decode(bin)
        assert {:ok, from_xml} = Pealist.decode(xml)
        assert TestGenerators.deep_bit_equal?(from_bin, val)
        assert TestGenerators.deep_bit_equal?(from_xml, val)
        assert TestGenerators.deep_bit_equal?(from_bin, from_xml)
      end
    end
  end

  describe "macOS plutil differential properties" do
    @tag :plutil
    property "random plists pass plutil -lint and bidirectional conversion" do
      if File.exists?("/usr/bin/plutil") do
        check all(val <- TestGenerators.plutil_plist_value(), max_runs: 15) do
          tmp = System.tmp_dir!()
          uniq = System.unique_integer([:positive])
          bin_path = Path.join(tmp, "pealist_prop_#{uniq}.bplist")
          xml_path = Path.join(tmp, "pealist_prop_#{uniq}.xml")
          from_bin_xml = Path.join(tmp, "pealist_prop_#{uniq}_from_bin.xml")
          from_xml_bin = Path.join(tmp, "pealist_prop_#{uniq}_from_xml.bplist")

          try do
            assert {:ok, bin} = Pealist.encode_binary(val)
            assert {:ok, xml} = Pealist.encode_xml(val)
            File.write!(bin_path, bin)
            File.write!(xml_path, xml)

            assert {_, 0} = System.cmd("/usr/bin/plutil", ["-lint", bin_path])
            assert {_, 0} = System.cmd("/usr/bin/plutil", ["-lint", xml_path])

            assert {_, 0} =
                     System.cmd("/usr/bin/plutil", [
                       "-convert",
                       "xml1",
                       "-o",
                       from_bin_xml,
                       bin_path
                     ])

            assert {_, 0} =
                     System.cmd("/usr/bin/plutil", [
                       "-convert",
                       "binary1",
                       "-o",
                       from_xml_bin,
                       xml_path
                     ])

            assert {:ok, dec_from_bin_xml} = from_bin_xml |> File.read!() |> Pealist.decode()
            assert {:ok, dec_from_xml_bin} = from_xml_bin |> File.read!() |> Pealist.decode()

            assert TestGenerators.deep_bit_equal?(dec_from_bin_xml, val)
            assert TestGenerators.deep_bit_equal?(dec_from_xml_bin, val)
          after
            for p <- [bin_path, xml_path, from_bin_xml, from_xml_bin], do: File.rm(p)
          end
        end
      end
    end
  end
end
