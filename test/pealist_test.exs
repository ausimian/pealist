defmodule PealistTest do
  use ExUnit.Case, async: true

  alias Pealist.{Data, Date, Real, Uid}
  alias Pealist.Internal.{Base64, Bytes, Iso8601, Utf16}

  defmodule AppConfig do
    defstruct [:bundle_id, :version, :enabled, :tags, :notes]

    defimpl Pealist.Encoder do
      def to_plist(%AppConfig{} = cfg) do
        base = %{
          "CFBundleIdentifier" => cfg.bundle_id,
          "CFBundleVersion" => cfg.version,
          "enabled" => cfg.enabled,
          "tags" => cfg.tags
        }

        if is_nil(cfg.notes), do: base, else: Map.put(base, "notes", cfg.notes)
      end
    end
  end

  defp assert_binary_roundtrip(val) do
    assert {:ok, bin} = Pealist.encode_binary(val)
    assert Pealist.detect_format(bin) == :binary
    assert {:ok, decoded} = Pealist.decode(bin)
    assert decoded == val
  end

  defp assert_xml_roundtrip(val) do
    assert {:ok, xml} = Pealist.encode_xml(val)
    assert Pealist.detect_format(xml) == :xml
    assert {:ok, decoded} = Pealist.decode(xml)
    assert decoded == val
  end

  describe "binary bplist00 codec" do
    test "booleans and all integer widths including signed 128-bit and UInt64 >= 2^63" do
      for val <- [
            true,
            false,
            0,
            1,
            255,
            256,
            65_535,
            65_536,
            4_294_967_295,
            4_294_967_296,
            9_223_372_036_854_775_807,
            -1,
            -128,
            -9_223_372_036_854_775_808,
            9_223_372_036_854_775_808,
            18_446_744_073_709_551_615,
            Bytes.min_int128(),
            Bytes.max_int128()
          ] do
        assert_binary_roundtrip(val)
      end

      assert {:error, {:int_out_of_range, _}} = Pealist.encode_binary(Bytes.max_int128() + 1)
      assert {:error, {:int_out_of_range, _}} = Pealist.encode_binary(Bytes.min_int128() - 1)
    end

    test "reals including special IEEE-754 NaN, +Inf, -Inf, -0.0, and float32 widening" do
      assert_binary_roundtrip(0.0)
      assert_binary_roundtrip(3.141592653589793)
      assert_binary_roundtrip(-12_345.6789)
      assert_binary_roundtrip(Real.infinity())
      assert_binary_roundtrip(Real.neg_infinity())
      assert_binary_roundtrip(Real.nan())

      # Negative zero bit pattern preserved
      <<neg_zero::big-float-size(64)>> = <<1::1, 0::63>>
      assert {:ok, bin} = Pealist.encode_binary(neg_zero)
      assert {:ok, decoded} = Pealist.decode_binary(bin)
      assert <<decoded::big-float-size(64)>> == <<1::1, 0::63>>

      # Float32 decoding
      assert {:ok, 1.5} = Bytes.decode_float32_be(<<0x3F, 0xC0, 0x00, 0x00>>)
      assert {:ok, %Real{value: :infinity}} = Bytes.decode_float32_be(<<0x7F, 0x80, 0x00, 0x00>>)

      assert {:ok, %Real{value: :neg_infinity}} =
               Bytes.decode_float32_be(<<0xFF, 0x80, 0x00, 0x00>>)

      assert {:ok, %Real{value: :nan}} = Bytes.decode_float32_be(<<0x7F, 0xC0, 0x00, 0x00>>)
    end

    test "strings (ASCII & UTF-16BE surrogates), raw Data blobs, Dates, and Uids" do
      assert_binary_roundtrip("")
      assert_binary_roundtrip("hello")
      assert_binary_roundtrip("a string longer than 15 bytes to test extended length")
      assert_binary_roundtrip("café 日本語 🚀🧪✨")
      assert_binary_roundtrip(Data.new(<<>>))
      assert_binary_roundtrip(Data.new(<<0, 1, 2, 127, 128, 254, 255>>))
      assert_binary_roundtrip(Date.of_apple_seconds(0))
      assert_binary_roundtrip(Date.of_apple_seconds(-978_307_200))
      assert_binary_roundtrip(Date.of_apple_seconds(789_012_345.5))
      assert_binary_roundtrip(Uid.new(0))
      assert_binary_roundtrip(Uid.new(42))
      assert_binary_roundtrip(Uid.new(70_000))
      assert_binary_roundtrip(Uid.new(5_000_000_000))
    end

    test "value-based deduplication shrinks repeated objects and keeps strings distinct from data" do
      repeated = "repeated-interned-string-value"
      arr = List.duplicate(repeated, 6)
      assert {:ok, dedup_bin} = Pealist.encode_binary(arr, deduplicate: true)
      assert {:ok, raw_bin} = Pealist.encode_binary(arr, deduplicate: false)
      assert byte_size(dedup_bin) < byte_size(raw_bin)
      assert {:ok, ^arr} = Pealist.decode_binary(dedup_bin)

      # String "abc" vs Data <<"abc">> must never collide in intern table
      mixed = ["abc", Data.new("abc")]
      assert_binary_roundtrip(mixed)
    end

    test "cycle detection, max_depth, and max_nodes guards" do
      # Self-referential 1-element array at object 0
      cyclic =
        <<"bplist00", 0xA1, 0x00, 0x08, 0::48, 1::8, 1::8, 1::64, 0::64, 10::64>>

      assert {:error, {:cycle_detected, 0}} = Pealist.decode_binary(cyclic)

      nested = [[[1]]]
      {:ok, bin} = Pealist.encode_binary(nested)
      assert {:error, {:max_depth_exceeded, 2}} = Pealist.decode_binary(bin, max_depth: 2)
      assert {:error, {:max_nodes_exceeded, 3}} = Pealist.decode_binary(bin, max_nodes: 3)
    end
  end

  describe "XML plist 1.0 codec" do
    test "round-trips all types in pretty and compact modes" do
      sample = %{
        "bool_t" => true,
        "bool_f" => false,
        "int_pos" => 42,
        "int_neg" => -9_876_543_210,
        "real_val" => 3.14,
        "real_inf" => Real.infinity(),
        "real_ninf" => Real.neg_infinity(),
        "real_nan" => Real.nan(),
        "str_xml" => "a < b & c > d \"quoted\" 'apos' 🚀",
        "data_val" => Data.new(<<0, 1, 2, 3, 250, 251, 252, 253, 254, 255>>),
        "date_val" => Date.of_apple_seconds(789_000_000),
        "uid_val" => Uid.new(17),
        "empty_arr" => [],
        "empty_dict" => %{},
        "nested" => ["x", 1, true]
      }

      assert_xml_roundtrip(sample)
      assert_binary_roundtrip(sample)

      assert {:ok, compact} = Pealist.encode_xml(sample, pretty: false, sort_dict_keys: true)
      assert {:ok, ^sample} = Pealist.decode_xml(compact)
    end

    test "handles UTF-8 BOM, comments, DOCTYPE internal subset, CDATA, entities, CRLF, hex ints" do
      xml =
        <<0xEF, 0xBB, 0xBF>> <>
          ~s(<?xml version="1.0" encoding="UTF-8"?>\r\n) <>
          ~s(<!DOCTYPE plist PUBLIC "-//Apple//DTD PLIST 1.0//EN" "http://www.apple.com/DTDs/PropertyList-1.0.dtd" [ <!ENTITY x "y"> ]>\r\n) <>
          "<!-- leading comment -->\r\n" <>
          "<plist version=\"1.0\">\r\n<dict>\r\n" <>
          "  <key>cdata</key><string><![CDATA[raw <tag> & stuff]]></string>\r\n" <>
          "  <key>entities</key><string>&amp;&lt;&gt;&quot;&apos;&#65;&#x1F680;</string>\r\n" <>
          "  <key>crlf</key><string>line1\r\nline2</string>\r\n" <>
          "  <key>hex</key><integer>0x1A2B</integer>\r\n" <>
          "  <key>neg_hex</key><integer>-0xFF</integer>\r\n" <>
          "  <key>sci</key><real>1.5e2</real>\r\n" <>
          "</dict>\r\n</plist>"

      assert {:ok, decoded} = Pealist.decode_xml(xml)
      assert decoded["cdata"] == "raw <tag> & stuff"
      assert decoded["entities"] == "&<>\"'A🚀"
      assert decoded["crlf"] == "line1\nline2"
      assert decoded["hex"] == 6699
      assert decoded["neg_hex"] == -255
      assert decoded["sci"] == 150.0
    end

    test "handles empty, partial-delimiter, multi-line, and unterminated XML comments, PIs, and CDATA" do
      alias Pealist.Xml.{Lexer, Pos}

      xml =
        "<??><?pi a?b ? c?>" <>
          "<!----><!-- a - b -- c\nline2 -->" <>
          "<plist version=\"1.0\"><array>" <>
          "<string><![CDATA[]]></string>" <>
          "<string><![CDATA[a]b]]c]]></string>" <>
          "</array></plist>"

      assert {:ok, ["", "a]b]]c"]} = Pealist.decode_xml(xml)

      # Byte offsets and line/col diagnostics remain accurate after skipped comments/PIs
      assert {:ok, [{:open_tag, "plist", true, 26}]} =
               Lexer.tokenize("<!-- line1\nline2 --><?pi?><plist/>")

      assert {:error, {:xml_syntax, %Pos{byte_offset: 26, line: 2, col: 16}, _}} =
               Lexer.tokenize("<!-- line1\nline2 --><?pi?><bad")

      # Unterminated comment, PI, CDATA, and invalid UTF-8 in CDATA
      assert {:error, {:xml_syntax, %Pos{byte_offset: 0, line: 1, col: 1}, _}} =
               Lexer.tokenize("<!-- unterminated --")

      assert {:error, {:xml_syntax, %Pos{byte_offset: 0, line: 1, col: 1}, _}} =
               Lexer.tokenize("<?unterminated ?")

      assert {:error, {:xml_syntax, %Pos{byte_offset: 0, line: 1, col: 1}, _}} =
               Lexer.tokenize("<![CDATA[unterminated ]]")

      assert {:error, {:xml_syntax, %Pos{byte_offset: 0, line: 1, col: 1}, _}} =
               Lexer.tokenize(<<"<![CDATA[", 0xFF, "]]>">>)
    end

    test "duplicate key strategies, CF$UID options, and illegal XML char rejection" do
      dup_xml =
        "<plist version=\"1.0\"><dict>" <>
          "<key>k</key><integer>1</integer>" <>
          "<key>other</key><string>x</string>" <>
          "<key>k</key><integer>2</integer>" <>
          "</dict></plist>"

      assert {:ok, %{"k" => 2, "other" => "x"}} = Pealist.decode_xml(dup_xml)

      assert {:ok, [{"k", 1}, {"other", "x"}, {"k", 2}]} =
               Pealist.decode_xml(dup_xml, duplicate_keys: :preserve_all, dict_format: :entries)

      assert {:error, {:duplicate_key, "k"}} =
               Pealist.decode_xml(dup_xml, duplicate_keys: :error)

      assert {:error, {:uid_not_supported_in_xml, 9}} =
               Pealist.encode_xml(Uid.new(9), encode_uid_as_xml_dict: false)

      uid_xml =
        "<plist version=\"1.0\"><dict><key>CF$UID</key><integer>9</integer></dict></plist>"

      assert {:ok, %Uid{value: 9}} = Pealist.decode_xml(uid_xml)
      assert {:ok, %{"CF$UID" => 9}} = Pealist.decode_xml(uid_xml, decode_xml_uid_dicts: false)

      assert {:error, {:invalid_xml_char, 0}} = Pealist.encode_xml(<<0>>)
    end

    test "parse_xml_int edge cases and option validation" do
      alias Pealist.Xml.Decode, as: XmlDecode

      assert {:ok, 0} = XmlDecode.parse_xml_int("0")
      assert {:ok, 0} = XmlDecode.parse_xml_int("-0")
      assert {:ok, 0} = XmlDecode.parse_xml_int(" \t\r\n +0 \r\n\t ")
      assert {:ok, 1} = XmlDecode.parse_xml_int("0x1")
      assert {:ok, 255} = XmlDecode.parse_xml_int("0Xff")
      assert {:ok, 0x123} = XmlDecode.parse_xml_int("0x123")
      assert {:ok, -255} = XmlDecode.parse_xml_int("\t-0xFF\n")
      assert {:ok, 999_999_999_999_999_999} = XmlDecode.parse_xml_int("999999999999999999")
      assert {:ok, 1_000_000_000_000_000_000} = XmlDecode.parse_xml_int("1000000000000000000")

      assert {:ok, -123_456_789_012_345_678_901_234_567_890} =
               XmlDecode.parse_xml_int(" -123456789012345678901234567890 ")

      assert {:ok, 0x0123456789ABCDEF0123456789ABCDEF} =
               XmlDecode.parse_xml_int("0x0123456789abcdef0123456789ABCDEF")

      assert {:ok, -0x1234567890ABCDEF1234567890ABCDEF} =
               XmlDecode.parse_xml_int("-0x1234567890abcdef1234567890abcdef")

      for bad <- [
            "",
            "   \t\n ",
            "+",
            "-",
            "0x",
            "0X",
            "- 1",
            "0x 1",
            "12 34",
            "+-5",
            "0x1G",
            String.duplicate("9", 100) <> "x",
            "0x" <> String.duplicate("f", 100) <> "g"
          ] do
        assert {:error, {:invalid_integer, 4, "invalid <integer>"}} =
                 XmlDecode.parse_xml_int(bad, 4)
      end

      assert_raise KeyError, fn ->
        Pealist.decode("<plist><true/></plist>", unknown_opt: true)
      end

      assert_raise KeyError, fn ->
        Pealist.encode(:xml, true, unknown_opt: true)
      end
    end

    test "parse_xml_real handles special values, scientific notation, overflow, and invalid syntax" do
      alias Pealist.Xml.Decode, as: XmlDecode

      for nan_str <- ["nan", "NaN", "+NaN", "-NAN", " \t\r\n NaN \n "] do
        assert {:ok, %Real{value: :nan}} = XmlDecode.parse_xml_real(nan_str)
      end

      for pos_inf <- ["inf", "INF", "+Inf", "infinity", "+INFINITY", " \t +InFiNiTy \r\n "] do
        assert {:ok, %Real{value: :infinity}} = XmlDecode.parse_xml_real(pos_inf)
      end

      for neg_inf <- ["-inf", "-INF", "-infinity", "-InFiNiTy", "\n-inf\t"] do
        assert {:ok, %Real{value: :neg_infinity}} = XmlDecode.parse_xml_real(neg_inf)
      end

      assert {:ok, +0.0} = XmlDecode.parse_xml_real("0")
      assert {:ok, 42.0} = XmlDecode.parse_xml_real("+42")
      assert {:ok, -42.0} = XmlDecode.parse_xml_real("-42")
      assert {:ok, 42.0} = XmlDecode.parse_xml_real("42.")
      assert {:ok, 0.5} = XmlDecode.parse_xml_real(".5")
      assert {:ok, -0.5} = XmlDecode.parse_xml_real("-.5")
      assert {:ok, 0.25} = XmlDecode.parse_xml_real("+.25")
      assert {:ok, 100.0} = XmlDecode.parse_xml_real("1e2")
      assert {:ok, 0.01} = XmlDecode.parse_xml_real("1.e-2")
      assert {:ok, 50.0} = XmlDecode.parse_xml_real(".5E+2")
      assert {:ok, -314.0} = XmlDecode.parse_xml_real(" \t\r\n -3.14e+2 \n\t ")

      assert {:ok, 1.797_693_134_862_315_7e308} =
               XmlDecode.parse_xml_real("1.7976931348623157e308")

      assert {:ok, +0.0} = XmlDecode.parse_xml_real("0.0e500")
      assert {:ok, +0.0} = XmlDecode.parse_xml_real("1.0e-500")

      # Negative zero bit pattern preserved
      for neg_zero_str <- ["-0", "-0.0", "-1.0e-500"] do
        assert {:ok, nz} = XmlDecode.parse_xml_real(neg_zero_str)
        assert <<nz::big-float-size(64)>> == <<1::1, 0::63>>
      end

      # Overflow maps to ±infinity
      assert {:ok, %Real{value: :infinity}} = XmlDecode.parse_xml_real("1e309")
      assert {:ok, %Real{value: :infinity}} = XmlDecode.parse_xml_real("1.7976931348623159e308")
      assert {:ok, %Real{value: :infinity}} = XmlDecode.parse_xml_real("+1.0e500")
      assert {:ok, %Real{value: :neg_infinity}} = XmlDecode.parse_xml_real("-1e309")
      assert {:ok, %Real{value: :neg_infinity}} = XmlDecode.parse_xml_real("-1.0e500")

      # Empty and malformed inputs
      for empty <- ["", " \t\r\n "] do
        assert {:error, {:invalid_float, 7, _}} = XmlDecode.parse_xml_real(empty, 7)
      end

      for bad <- [
            "+",
            "-",
            ".",
            "+.",
            "-.",
            ".e5",
            "1e",
            "1e+",
            "1e-",
            "1.2.3",
            "1 2",
            "1.5e2e3",
            "1_000.0",
            "0x1.0p0",
            "nanx",
            "infin",
            "infinityx",
            "inf x",
            "++nan",
            "+-inf",
            "\u00A01.0"
          ] do
        assert {:error, {:invalid_float, 9, _}} = XmlDecode.parse_xml_real(bad, 9)
      end
    end
  end

  describe "Pealist.Encoder protocol & internal codecs" do
    test "custom struct and DateTime encoding" do
      cfg = %AppConfig{
        bundle_id: "org.elixir.pealist",
        version: 42,
        enabled: true,
        tags: ["elixir", "lynx", "lean4"],
        notes: "verified with Lynx"
      }

      assert {:ok, bin} = Pealist.encode_binary(cfg)
      assert {:ok, decoded} = Pealist.decode(bin)
      assert decoded["CFBundleIdentifier"] == "org.elixir.pealist"
      assert decoded["tags"] == ["elixir", "lynx", "lean4"]

      {:ok, dt, 0} = DateTime.from_iso8601("2026-12-13T00:00:00Z")
      assert {:ok, xml} = Pealist.encode_xml(dt)
      assert xml =~ "<date>2026-12-13T00:00:00Z</date>"
    end

    test "Base64, ISO-8601, and UTF-16 helpers" do
      assert Base64.encode(<<"foobar">>) == "Zm9vYmFy"
      assert {:ok, <<"foobar">>} = Base64.decode(" Z m 9 v \n Y m F y \t ")
      assert Iso8601.days_from_civil(2001, 1, 1) * 86_400 == 978_307_200
      assert {:error, {:invalid_date, _, _}} = Iso8601.parse("1900-02-29T00:00:00Z")
      {units, utf16} = Utf16.encode_be("Hello 🌍 café")
      assert units == 13
      assert {:ok, "Hello 🌍 café"} = Utf16.decode_be(utf16)
    end

    test "Base64.encode_wrapped handles empty, non-positive width, exact boundaries, and multi-line wrapping" do
      assert Base64.encode_wrapped(<<>>, 68, "\t") == ""
      assert Base64.encode_wrapped("foo", 0, "\t") == "Zm9v"
      assert Base64.encode_wrapped("abc", 4, "\t") == "\tYWJj"
      assert Base64.encode_wrapped("foobar", 4, "  ") == "  Zm9v\n  YmFy"
      assert Base64.encode_wrapped("foobar", 3, "\t") == "\tZm9\n\tvYm\n\tFy"
      assert Base64.encode_wrapped("a", 1, "") == "Y\nQ\n=\n="

      # 51 bytes encodes to 68 Base64 chars (1 line), 52 bytes wraps to 2 lines,
      # and 102 bytes encodes to exactly 2 * 68 chars with no trailing newline.
      one_line = Base64.encode_wrapped(:binary.copy(<<0>>, 51), 68, "\t")
      assert one_line == "\t" <> String.duplicate("A", 68)

      two_lines = Base64.encode_wrapped(:binary.copy(<<0>>, 52), 68, "\t")
      assert two_lines == "\t" <> String.duplicate("A", 68) <> "\n\tAA=="

      two_exact = Base64.encode_wrapped(:binary.copy(<<0>>, 102), 68, "\t")
      assert two_exact == "\t" <> String.duplicate("A", 68) <> "\n\t" <> String.duplicate("A", 68)
    end

    test "Iso8601.format and Iso8601.parse handle zero-padding, rounding, whitespace, and edge years" do
      # Zero-padding across 1-, 2-, 3-, and 4-digit years
      for iso <- [
            "0001-01-01T00:00:00Z",
            "0042-03-04T05:06:07Z",
            "0500-11-09T08:07:06Z",
            "2000-02-29T23:59:59Z",
            "9999-12-31T23:59:59Z"
          ] do
        assert {:ok, parsed} = Iso8601.parse(iso)
        assert {:ok, ^iso} = Iso8601.format(parsed)
      end

      # Half-away-from-zero rounding in format/1
      assert {:ok, "2001-01-01T00:00:01Z"} = Iso8601.format(Date.of_apple_seconds(0.5))
      assert {:ok, "2001-01-01T00:00:00Z"} = Iso8601.format(Date.of_apple_seconds(0.49))
      assert {:ok, "2000-12-31T23:59:59Z"} = Iso8601.format(Date.of_apple_seconds(-0.5))
      assert {:ok, "2001-01-01T00:00:00Z"} = Iso8601.format(Date.of_apple_seconds(-0.49))

      # Out-of-range and non-finite dates rejected by format/1
      assert {:error, {:invalid_date, _, _}} =
               Iso8601.format(Date.of_apple_seconds(-63_113_904_001))

      assert {:error, {:invalid_date, _, _}} =
               Iso8601.format(Date.of_apple_seconds(252_423_993_600))

      assert {:error, {:invalid_date, :nan, _}} = Iso8601.format(%Date{seconds_since_2001: :nan})

      assert {:error, {:invalid_date, :infinity, _}} =
               Iso8601.format(%Date{seconds_since_2001: :infinity})

      # XML 1.0 whitespace, lowercase separators, fractional seconds, year 0 and negative years
      assert {:ok, %Date{seconds_since_2001: secs}} =
               Iso8601.parse(" \t\r\n 2001-01-01t00:00:00.25z \r\n\t ")

      assert secs == 0.25

      assert {:ok, %Date{seconds_since_2001: leap0}} = Iso8601.parse("0000-02-29T00:00:00Z")

      assert leap0 ==
               (Iso8601.days_from_civil(0, 2, 29) * 86_400 - Date.apple_epoch_offset_seconds()) *
                 1.0

      assert {:ok, %Date{seconds_since_2001: neg_yr}} = Iso8601.parse("-0001-01-01T00:00:00Z")

      assert neg_yr ==
               (Iso8601.days_from_civil(-1, 1, 1) * 86_400 - Date.apple_epoch_offset_seconds()) *
                 1.0

      # Invalid dates
      for bad <- [
            "2026-00-01T00:00:00Z",
            "2026-13-01T00:00:00Z",
            "2026-04-31T00:00:00Z",
            "2026-04-00T00:00:00Z",
            "2026-01-01T24:00:00Z",
            "2026-01-01T00:60:00Z",
            "2026-01-01T00:00:60Z",
            "2026-01-01T00:00:00.Z",
            "2026-01-01T00:00:00Z extra",
            "\u00A02026-01-01T00:00:00Z"
          ] do
        assert {:error, {:invalid_date, 5, _}} = Iso8601.parse(bad, 5)
      end
    end

    test "Date.from_datetime handles UTC, sub-seconds, timezone/DST offsets, edge/negative years, and non-ISO calendars" do
      assert Date.from_datetime(~U[2001-01-01 00:00:00Z]) == %Date{seconds_since_2001: 0.0}

      assert Date.from_datetime(~U[1970-01-01 00:00:00Z]) == %Date{
               seconds_since_2001: -978_307_200.0
             }

      assert Date.from_datetime(~U[2001-01-01 00:00:00.123456Z]) == %Date{
               seconds_since_2001: 0.123456
             }

      assert Date.from_datetime(~U[2000-12-31 23:59:59.250000Z]) == %Date{
               seconds_since_2001: -0.75
             }

      {:ok, plus10, _} = DateTime.from_iso8601("2026-06-15T10:30:45.500000+10:00")
      {:ok, minus0530, _} = DateTime.from_iso8601("2026-06-15T10:30:45.500000-05:30")

      edt = %DateTime{
        year: 2026,
        month: 6,
        day: 15,
        hour: 10,
        minute: 30,
        second: 45,
        microsecond: {250_000, 6},
        time_zone: "America/New_York",
        zone_abbr: "EDT",
        utc_offset: -18_000,
        std_offset: 3_600,
        calendar: Calendar.ISO
      }

      neg_year_dt = %DateTime{
        year: -5,
        month: 3,
        day: 15,
        hour: 12,
        minute: 30,
        second: 45,
        microsecond: {123_456, 6},
        time_zone: "Etc/UTC",
        zone_abbr: "UTC",
        utc_offset: 0,
        std_offset: 0,
        calendar: Calendar.ISO
      }

      for dt <- [
            ~U[1969-12-31 23:59:59.500000Z],
            ~U[0001-01-01 00:00:00.000000Z],
            ~U[9999-12-31 23:59:59.999999Z],
            ~U[2024-02-29 12:34:56.789012Z],
            plus10,
            minus0530,
            edt,
            neg_year_dt
          ] do
        {us, _} = dt.microsecond
        expected_apple_secs = DateTime.to_unix(dt, :second) - Date.apple_epoch_offset_seconds()

        assert Date.from_datetime(dt) == %Date{
                 seconds_since_2001: expected_apple_secs * 1.0 + us / 1_000_000.0
               }
      end

      # Avoid intermediate microsecond float rounding on distant years (>2^53 us from 2001)
      assert {:ok, xml} = Pealist.encode_xml(~U[0829-01-01 00:00:00.500004Z])
      assert xml =~ "<date>0829-01-01T00:00:01Z</date>"

      non_iso = %{DateTime.from_unix!(0) | calendar: NonIsoCalendar}

      assert_raise ArgumentError, ~r/Calendar\.ISO/, fn ->
        Date.from_datetime(non_iso)
      end
    end

    test "encoders return structured errors for malformed plist values instead of raising" do
      # Improper lists (top-level and nested)
      for improper <- [[1 | 2], [1, 2 | :tail], ["a" | "b"]] do
        assert {:error, {:unsupported_value, ^improper}} = Pealist.encode_binary(improper)
        assert {:error, {:unsupported_value, ^improper}} = Pealist.encode_xml(improper)

        assert {:error, {:unsupported_value, ^improper}} =
                 Pealist.encode_xml(improper, pretty: false)

        assert {:error, {:unsupported_value, ^improper}} =
                 Pealist.encode_binary(%{"k" => [improper]})

        assert {:error, {:unsupported_value, ^improper}} =
                 Pealist.encode_xml(%{"k" => [improper]})
      end

      # Malformed %Pealist.Data{bytes: non_binary} (including non-byte-aligned bitstrings)
      for bad_bytes <- [nil, 123, :bad, [1, 2], <<1::1>>] do
        val = %Data{bytes: bad_bytes}
        assert {:error, {:unsupported_value, ^val}} = Pealist.encode_binary(val)
        assert {:error, {:unsupported_value, ^val}} = Pealist.encode_xml(val, pretty: true)
        assert {:error, {:unsupported_value, ^val}} = Pealist.encode_xml(val, pretty: false)
      end

      # Malformed %Pealist.Real{value: ...}
      for bad_real <- [1, "1.5", nil, :other, {1.0}] do
        val = %Real{value: bad_real}
        assert {:error, {:unsupported_value, ^val}} = Pealist.encode_binary(val)
        assert {:error, {:unsupported_value, ^val}} = Pealist.encode_xml(val)
      end

      # Malformed %Pealist.Date{seconds_since_2001: ...}
      for bad_secs <- [nil, 0, "2026-01-01T00:00:00Z", :bad, {}] do
        val = %Date{seconds_since_2001: bad_secs}
        assert {:error, {:invalid_date, ^bad_secs, _}} = Pealist.encode_binary(val)
        assert {:error, {:invalid_date, ^bad_secs, _}} = Pealist.encode_xml(val)
      end

      # Non-finite dates remain valid in binary bplist00
      for special <- [:nan, :infinity, :neg_infinity] do
        val = %Date{seconds_since_2001: special}
        assert {:ok, bin} = Pealist.encode_binary(val)
        assert {:ok, ^val} = Pealist.decode_binary(bin)
      end
    end
  end

  describe "existing pealist fixtures" do
    test "decodes binary.plist and xml.plist identically" do
      {:ok, bin_val} = "test/fixtures/binary.plist" |> File.read!() |> Pealist.decode()
      {:ok, xml_val} = "test/fixtures/xml.plist" |> File.read!() |> Pealist.decode()

      {:ok, xml_raw_uid} =
        "test/fixtures/xml.plist"
        |> File.read!()
        |> Pealist.decode(decode_xml_uid_dicts: false)

      assert bin_val["SomeUID"] == %{"CF$UID" => 40}
      assert xml_val["SomeUID"] == Uid.new(40)
      assert xml_raw_uid["SomeUID"] == %{"CF$UID" => 40}

      for decoded <- [bin_val, xml_val, xml_raw_uid] do
        assert decoded["String"] == "foobar"
        assert decoded["SingleSpace"] == " "
        assert decoded["DoubleSpacedString"] == "  foo  bar  "
        assert decoded["Number"] == 1234
        assert decoded["Float"] == 1234.1234
        assert decoded["Array"] == ["A", "B", "C", "", " "]
        assert {:ok, dt} = Date.to_datetime(decoded["Date"])
        assert DateTime.compare(dt, ~U[2015-11-17 14:00:59Z]) == :eq
        assert decoded["True"] == true
        assert decoded["False"] == false
        assert decoded["Base64"] == Data.new(<<0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10>>)
        assert decoded["EntityEncoded"] == "Foo & Bar"
        assert decoded["UnicσdeKey"] == "foobar"
        assert decoded["UnicodeValue"] == "© 2008 – 2016"
        assert decoded[""] == ""
      end
    end
  end

  describe "macOS plutil differential interoperability" do
    @tag :plutil
    test "bidirectional cross-format round-trip and SystemVersion.plist decode" do
      if File.exists?("/usr/bin/plutil") do
        tmp = System.tmp_dir!()
        bin_path = Path.join(tmp, "pealist_ex_bin.plist")
        xml_path = Path.join(tmp, "pealist_ex_xml.plist")
        from_bin_xml = Path.join(tmp, "pealist_ex_from_bin.xml")
        from_xml_bin = Path.join(tmp, "pealist_ex_from_xml.bplist")

        on_exit(fn ->
          for p <- [bin_path, xml_path, from_bin_xml, from_xml_bin], do: File.rm(p)
        end)

        sample = %{
          "CFBundleIdentifier" => "org.elixir.pealist",
          "enabled" => true,
          "disabled" => false,
          "neg_int" => -42,
          "big_u64" => 9_223_372_036_854_775_808 + 12_345,
          "pi" => 3.141592653589793,
          "unicode" => "café 日本語 🚀",
          "raw_data" => Data.new(<<0, 1, 2, 3, 127, 128, 254, 255>>),
          "created" => Date.of_apple_seconds(789_000_000),
          "items" => [1, "two", true]
        }

        {:ok, bin} = Pealist.encode_binary(sample)
        {:ok, xml} = Pealist.encode_xml(sample)
        File.write!(bin_path, bin)
        File.write!(xml_path, xml)

        assert {_, 0} = System.cmd("/usr/bin/plutil", ["-lint", bin_path])
        assert {_, 0} = System.cmd("/usr/bin/plutil", ["-lint", xml_path])

        assert {_, 0} =
                 System.cmd("/usr/bin/plutil", ["-convert", "xml1", "-o", from_bin_xml, bin_path])

        assert {_, 0} =
                 System.cmd("/usr/bin/plutil", [
                   "-convert",
                   "binary1",
                   "-o",
                   from_xml_bin,
                   xml_path
                 ])

        assert {:ok, ^sample} = from_bin_xml |> File.read!() |> Pealist.decode()
        assert {:ok, ^sample} = from_xml_bin |> File.read!() |> Pealist.decode()

        if File.exists?("/System/Library/CoreServices/SystemVersion.plist") do
          assert {:ok, sys} =
                   "/System/Library/CoreServices/SystemVersion.plist"
                   |> File.read!()
                   |> Pealist.decode()

          assert is_binary(sys["ProductName"])
          assert is_binary(sys["ProductVersion"])
        end
      end
    end
  end
end
