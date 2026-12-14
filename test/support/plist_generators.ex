defmodule Pealist.TestGenerators do
  @moduledoc false

  use ExUnitProperties

  alias Pealist.{Data, Date, Real, Uid}
  alias Pealist.Internal.Bytes

  @pow2_8 256
  @pow2_16 65_536
  @pow2_32 4_294_967_296
  @pow2_63 9_223_372_036_854_775_808
  @pow2_64 18_446_744_073_709_551_616

  # Apple-epoch seconds corresponding to 0001-01-01T00:00:00Z .. 9999-12-31T23:59:59Z
  @min_iso_apple_secs -63_113_904_000
  @max_iso_apple_secs 252_423_993_599

  # Apple plutil supports signed 64-bit / unsigned 64-bit ints and reasonable XML date ranges
  @min_int64 -@pow2_63
  @max_int64 @pow2_63 - 1
  @max_uint64 @pow2_64 - 1

  def min_iso_apple_secs, do: @min_iso_apple_secs
  def max_iso_apple_secs, do: @max_iso_apple_secs

  def plist_int do
    StreamData.one_of([
      StreamData.member_of([
        0,
        1,
        -1,
        127,
        128,
        -128,
        255,
        256,
        65_535,
        65_536,
        @pow2_32 - 1,
        @pow2_32,
        @max_int64,
        @min_int64,
        @min_int64 - 1,
        @pow2_63,
        @max_uint64,
        @pow2_64,
        Bytes.min_int128(),
        Bytes.max_int128()
      ]),
      StreamData.integer(0..(@pow2_8 - 1)),
      StreamData.integer(@pow2_8..(@pow2_16 - 1)),
      StreamData.integer(@pow2_16..(@pow2_32 - 1)),
      StreamData.integer(@pow2_32..@max_int64),
      StreamData.integer(@pow2_63..@max_uint64),
      StreamData.integer(@pow2_64..Bytes.max_int128()),
      StreamData.integer(@min_int64..-1),
      StreamData.integer(Bytes.min_int128()..(@min_int64 - 1))
    ])
  end

  def finite_float do
    <<neg_zero::big-float-size(64)>> = <<1::1, 0::63>>
    <<max_pos::big-float-size(64)>> = <<0::1, 2046::11, 0xF_FFFF_FFFF_FFFF::52>>
    <<max_neg::big-float-size(64)>> = <<1::1, 2046::11, 0xF_FFFF_FFFF_FFFF::52>>
    <<min_sub::big-float-size(64)>> = <<0::1, 0::11, 1::52>>

    StreamData.one_of([
      StreamData.member_of([
        0.0,
        neg_zero,
        1.0,
        -1.0,
        0.5,
        -0.5,
        3.141592653589793,
        1.0e-308,
        -1.0e-308,
        min_sub,
        max_pos,
        max_neg
      ]),
      StreamData.float()
    ])
  end

  def plist_real do
    StreamData.frequency([
      {7, finite_float()},
      {1, StreamData.constant(Real.infinity())},
      {1, StreamData.constant(Real.neg_infinity())},
      {1, StreamData.constant(Real.nan())}
    ])
  end

  def xml_safe_codepoint do
    StreamData.frequency([
      {5, StreamData.integer(0x20..0x7E)},
      {2, StreamData.member_of([0x09, 0x0A, 0x0D, ?<, ?>, ?&, ?", ?'])},
      {2, StreamData.integer(0x0080..0xD7FF)},
      {1, StreamData.integer(0xE000..0xFFFD)},
      {2, StreamData.integer(0x10000..0x10FFFF)}
    ])
  end

  def xml_safe_string do
    StreamData.frequency([
      {2,
       StreamData.member_of([
         "",
         " ",
         "  ",
         "\t",
         "\n",
         "\r",
         "\r\n",
         "a\rb\r\nc\nd",
         "<>&\"'",
         "]]>cdata<![CDATA[",
         "&amp;&lt;&#65;&#x1F680;",
         "a string longer than fifteen bytes to trigger extended length",
         "café 日本語 🚀🧪✨"
       ])},
      {3, StreamData.string(:ascii, max_length: 32)},
      {5,
       StreamData.bind(
         StreamData.list_of(xml_safe_codepoint(), max_length: 24),
         fn cps ->
           StreamData.constant(for cp <- cps, into: <<>>, do: <<cp::utf8>>)
         end
       )}
    ])
  end

  def binary_plist_string do
    StreamData.frequency([
      {4, xml_safe_string()},
      {2, StreamData.string(:utf8, max_length: 32)},
      {1, StreamData.member_of([<<0>>, "nul\0byte", <<0x01, 0x0B, 0x0C, 0x1F>>])}
    ])
  end

  def plist_data do
    StreamData.frequency([
      {2, StreamData.constant(Data.new(<<>>))},
      {4, StreamData.map(StreamData.binary(max_length: 32), &Data.new/1)},
      {1, StreamData.map(StreamData.binary(min_length: 50, max_length: 140), &Data.new/1)}
    ])
  end

  def plist_date_binary do
    StreamData.frequency([
      {6, StreamData.map(finite_float(), &%Date{seconds_since_2001: &1})},
      {2, plist_date_xml()},
      {1,
       StreamData.map(
         StreamData.member_of([:nan, :infinity, :neg_infinity]),
         &%Date{seconds_since_2001: &1}
       )}
    ])
  end

  def plist_date_xml do
    StreamData.one_of([
      StreamData.map(
        StreamData.member_of([
          @min_iso_apple_secs,
          @min_iso_apple_secs + 1,
          -978_307_200,
          -1,
          0,
          1,
          789_000_000,
          @max_iso_apple_secs - 1,
          @max_iso_apple_secs
        ]),
        &Date.of_apple_seconds/1
      ),
      StreamData.map(
        StreamData.integer(@min_iso_apple_secs..@max_iso_apple_secs),
        &Date.of_apple_seconds/1
      )
    ])
  end

  def plist_uid do
    StreamData.one_of([
      StreamData.map(
        StreamData.member_of([
          0,
          1,
          255,
          256,
          65_535,
          65_536,
          @pow2_32 - 1,
          @pow2_32,
          @max_uint64
        ]),
        &Uid.new/1
      ),
      StreamData.map(StreamData.integer(0..255), &Uid.new/1),
      StreamData.map(StreamData.integer(256..65_535), &Uid.new/1),
      StreamData.map(StreamData.integer(65_536..(@pow2_32 - 1)), &Uid.new/1),
      StreamData.map(StreamData.integer(@pow2_32..@max_uint64), &Uid.new/1)
    ])
  end

  def binary_plist_value do
    leaf =
      StreamData.one_of([
        StreamData.boolean(),
        plist_int(),
        plist_real(),
        binary_plist_string(),
        plist_data(),
        plist_date_binary(),
        plist_uid()
      ])

    StreamData.tree(leaf, fn child ->
      StreamData.one_of([
        StreamData.list_of(child, max_length: 4),
        StreamData.map_of(binary_plist_string(), child, max_length: 4)
      ])
    end)
  end

  def xml_plist_value do
    leaf =
      StreamData.one_of([
        StreamData.boolean(),
        plist_int(),
        plist_real(),
        xml_safe_string(),
        plist_data(),
        plist_date_xml(),
        plist_uid()
      ])

    StreamData.tree(leaf, fn child ->
      StreamData.one_of([
        StreamData.list_of(child, max_length: 4),
        StreamData.filter(
          StreamData.map_of(xml_safe_string(), child, max_length: 4),
          &(not xml_uid_dict?(&1))
        )
      ])
    end)
  end

  def shared_plist_value do
    leaf =
      StreamData.one_of([
        StreamData.boolean(),
        plist_int(),
        plist_real(),
        xml_safe_string(),
        plist_data(),
        plist_date_xml(),
        plist_uid()
      ])

    StreamData.tree(leaf, fn child ->
      StreamData.one_of([
        StreamData.list_of(child, max_length: 4),
        StreamData.filter(
          StreamData.map_of(xml_safe_string(), child, max_length: 4),
          &(not xml_uid_dict?(&1))
        )
      ])
    end)
  end

  def plutil_plist_value do
    # Values unambiguously supported by Apple's plutil across binary1 <-> xml1
    plutil_int =
      StreamData.one_of([
        StreamData.integer(@min_int64..@max_int64),
        StreamData.integer(@pow2_63..@max_uint64)
      ])

    plutil_date =
      StreamData.map(
        StreamData.integer(-2_208_988_800..4_102_444_800),
        &Date.of_apple_seconds/1
      )

    # Note: plutil -convert xml1 emits literal \r unescaped (which XML 1.0
    # normalizes to \n), so omit \r from the plutil differential generator.
    plutil_string =
      StreamData.frequency([
        {3, StreamData.string(:ascii, max_length: 24)},
        {2,
         StreamData.member_of([
           "",
           "hello",
           "a < b & c > d \"quoted\" 'apos'",
           "line1\nline2",
           "café 日本語 🚀"
         ])}
      ])

    plutil_float =
      StreamData.member_of([0.0, 1.0, -1.0, 0.5, -123.456, 3.141592653589793, 1.0e10, -1.0e-5])

    leaf =
      StreamData.one_of([
        StreamData.boolean(),
        plutil_int,
        plutil_float,
        plutil_string,
        plist_data(),
        plutil_date
      ])

    StreamData.tree(leaf, fn child ->
      StreamData.one_of([
        StreamData.list_of(child, max_length: 4),
        StreamData.filter(
          StreamData.map_of(plutil_string, child, max_length: 4),
          &(not xml_uid_dict?(&1))
        )
      ])
    end)
  end

  def xml_uid_dict?(%{"CF$UID" => v} = map)
      when map_size(map) == 1 and is_integer(v) and v >= 0 and v < @pow2_64,
      do: true

  def xml_uid_dict?(_), do: false

  @doc """
  Bit-exact structural equality for plist values, distinguishing `+0.0` from `-0.0`
  and handling nested lists, maps, and `%Pealist.Date{}`.
  """
  def deep_bit_equal?(a, b) when is_float(a) and is_float(b) do
    <<a::big-float-size(64)>> == <<b::big-float-size(64)>>
  end

  def deep_bit_equal?(%Date{seconds_since_2001: a}, %Date{seconds_since_2001: b})
      when is_float(a) and is_float(b) do
    <<a::big-float-size(64)>> == <<b::big-float-size(64)>>
  end

  def deep_bit_equal?(a, b) when is_list(a) and is_list(b) do
    length(a) == length(b) and
      Enum.zip(a, b) |> Enum.all?(fn {x, y} -> deep_bit_equal?(x, y) end)
  end

  def deep_bit_equal?(%_{} = a, %_{} = b), do: a === b

  def deep_bit_equal?(a, b) when is_map(a) and is_map(b) do
    map_size(a) == map_size(b) and
      Enum.all?(a, fn {k, v} ->
        Map.has_key?(b, k) and deep_bit_equal?(v, Map.fetch!(b, k))
      end)
  end

  def deep_bit_equal?(a, b), do: a === b
end
