# Pealist

A zero-dependency, pure Elixir encoder and decoder for Apple Property List formats:

- **Binary (`bplist00`)** — total decoder with cycle detection, depth/node budgets, UTF-16BE surrogate pairs, 128-bit signed/unsigned integers, IEEE 754 float32/float64 (including `NaN` and `±Inf`), and encoder with bit-exact object deduplication and minimal widths.
- **XML (`plist 1.0`)** — pure Elixir lexer/parser (no `:xmerl`), handling UTF-8 BOM, comments, CDATA, DOCTYPE internal subsets, XML entities & numeric character references, CRLF normalization, pretty/compact output, duplicate-key policies, and `CF$UID` dictionaries.
- **Formally verified core codecs** — 16 laws across 6 suites verified directly over the compiled BEAM bytecode in Lean 4's kernel via [Lynx](https://github.com/josevalim/lynx).

## Installation

Add `pealist` to your dependencies in `mix.exs`:

```elixir
def deps do
  [
    {:pealist, "~> 0.3"}
  ]
end
```

## Usage

```elixir
# Auto-detect binary (`bplist00`) or XML (`plist 1.0`) and decode
{:ok, plist} = File.read!(path) |> Pealist.decode()

# Encode to binary or XML
{:ok, bin} = Pealist.encode_binary(%{
  "name" => "Pealist",
  "payload" => Pealist.Data.new(<<0, 1, 2, 255>>),
  "created" => DateTime.utc_now(),
  "count" => 42
})

{:ok, xml} = Pealist.encode_xml(plist, pretty: true, sort_dict_keys: true)
```

### Data Model

Because both UTF-8 text and arbitrary byte blobs are `binary()` in Elixir, `Pealist` distinguishes them explicitly:

- `String.t()` → plist `<string>` (ASCII or UTF-16BE in `bplist00`)
- `%Pealist.Data{bytes: binary()}` → plist `<data>` (raw bytes in `bplist00`, RFC 4648 Base64 in XML)
- `%Pealist.Date{seconds_since_2001: ...}` → plist `<date>` (with `Pealist.Date.from_datetime/1` and `Pealist.Date.to_datetime/1`; `DateTime` also implements `Pealist.Encoder`)
- `%Pealist.Real{value: float() | :infinity | :neg_infinity | :nan}` → plist `<real>` (preserves non-finite IEEE 754 values)
- `%Pealist.Uid{value: integer()}` → `NSKeyedArchiver` `CF$UID`
- `boolean()`, `integer()`, `float()`, `list()`, `map()` / ordered `[{key, value}]` entries → `<true/>`/`<false/>`, `<integer>`, `<real>`, `<array>`, `<dict>`
- `Pealist.Encoder` protocol → custom structs

Options can be passed as keyword lists or `%Pealist.DecodeOptions{}` / `%Pealist.EncodeOptions{}` structs:

```elixir
{:ok, entries} = Pealist.decode(bytes, dict_format: :entries, duplicate_keys: :preserve_all)
{:ok, compact} = Pealist.encode_xml(value, pretty: false, sort_dict_keys: true)
```

## Formal Verification (Lynx + Lean 4)

The pure internal codecs (`Pealist.Internal.{Bytes,Base64,Utf16,Iso8601}`, `Pealist.Dict`, and `Pealist.detect_format/1`) are backed by 16 kernel-checked Lean 4 laws under `laws/`:

- **Format detection** (`laws/format_laws_test.exs`): `bplist00` magic prefix, `<?xml` prefix, and totality on all binaries.
- **128-bit `bplist00` integers** (`laws/bytes_laws_test.exs`): round-trip across all 7 width/sign tiers in `[-2^127, 2^127 - 1]`, out-of-range rejection, and minimal offset-table width selection.
- **UTF-16BE** (`laws/utf16_laws_test.exs`): single-scalar BMP + 4-byte surrogate-pair round-trip, whole-string UTF-8 → UTF-16BE → UTF-8 round-trip, and ASCII fast-path identity.
- **RFC 4648 Base64** (`laws/base64_laws_test.exs`): sextet round-trip, no collision with padding/whitespace, and `rem(byte_size(encode(bytes)), 4) === 0` by strong induction.
- **Proleptic Gregorian calendar** (`laws/iso8601_laws_test.exs`): 400-year leap-year periodicity and universal Hinnant `civil_from_days` / `days_from_civil` round-trip + calendar date validity for all integers.
- **Dictionary operations** (`laws/dict_laws_test.exs`): `erase_then_get` and `set_then_get` algebraic laws by structural induction.

```sh
# Standard Elixir tests (no Lean installation required)
mix test

# Kernel-checked Lean 4 laws via Lynx (requires Lean 4 via elan)
MIX_ENV=laws mix deps.get
mix test.laws

# Refresh Lake builds for VS Code Lean 4 Infoview in laws/postlude/*
mix laws.ide
```

## License

MIT — see [LICENSE.md](LICENSE.md).
