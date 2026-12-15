# Changelog

<!-- %% CHANGELOG_ENTRIES %% -->

## 0.3.5 - 2026-12-15

- Fixed `Pealist.Xml.Encode` and `Pealist.Binary.Encode` to return structured `{:error, ...}` tuples instead of raising on improper lists and malformed `%Pealist.Data{}`, `%Pealist.Real{}`, and `%Pealist.Date{}` values.

## 0.3.4 - 2026-12-15

- Fixed an ExDoc hidden-module reference warning in the `0.3.3` changelog entry and gated `mix docs --warnings-as-errors` in `mix precommit` and CI.

## 0.3.3 - 2026-12-15

- Removed all remaining Lynx `cutoff` directives across the XML and binary plist codecs (`Pealist.Xml.Decode.parse_xml_real/2`, `Pealist.Internal.Base64`, `Pealist.Internal.Iso8601`, and `Pealist.Encoder` for `DateTime`) so downstream Lynx consumers can translate the full `Pealist` API to Lean 4 without cutoffs.
- Breaking change: `Pealist.Date.from_datetime/1` (and `Pealist.Encoder` for `DateTime`) now computes timestamps directly for `Calendar.ISO` `DateTime` structs and raises `ArgumentError` for non-`Calendar.ISO` calendars; convert custom-calendar `DateTime` values with `DateTime.convert!(dt, Calendar.ISO)` before encoding.
- Restored bulk `:binary.match/2` delimiter scanning in `Pealist.Xml.Lexer` for XML comments, processing instructions, and CDATA sections while preserving automatic Lean 4 termination proofs.

## 0.3.2 - 2026-12-14

- Made `Pealist.Binary.Decode`, `Pealist.Binary.Encode`, `Pealist.Xml.Lexer`, `Pealist.Xml.Decode` (integer/container paths), and `Pealist` option builders Lynx-translatable to Lean 4 without cutoffs, backed by four new Lean 4 law suites and postlude Lake packages (`mix laws.ide`).
- Refactored `Pealist.Xml.Lexer` to a tail-binary state machine and rewrote `Pealist.Xml.Decode.parse_xml_int/2` to trim XML 1.0 ASCII whitespace with linear digit validation and fast decimal/hex conversion.
- Widened `Pealist.Binary.Trailer.t` `offset_int_size` and `object_ref_size` typespecs to `1..8` to match runtime trailer validation.

## 0.3.1 - 2026-12-14

- Added `StreamData` property test suites covering recursive binary/XML round-trips, cross-format equivalence, decoder/encoder fuzzing, internal codec helpers, and macOS `plutil` differential testing.
- Fixed XML string round-trip for carriage returns (`\r`) by escaping `\r` as `&#xD;` in `Pealist.Xml.Encode`.
- Returned `{:error, {:invalid_utf8, binary}}` and `{:error, {:uid_out_of_range, value}}` from binary and XML encoders instead of crashing on invalid UTF-8 or silently truncating UIDs outside `0..(2^64 - 1)`.
- Fixed ISO-8601 `0001..9999` year range bounds in `Pealist.Internal.Iso8601.format/1` to use Apple-epoch seconds (after rounding) and prevented float overflow on long fractional-second tails in `Pealist.Internal.Iso8601.parse/2`.
- Rejected double-signed XML `<integer>` values (e.g. `++0`, `-0x-1`) and preserved byte offsets on unexpected text tokens in `Pealist.Xml.Decode`.

## 0.3.0 - 2026-12-13

- Complete pure-Elixir rewrite of both `bplist00` binary and `plist 1.0` XML codecs (removes `:xmerl` dependency).
- Breaking API change: `Pealist.decode/2`, `Pealist.decode_binary/2`, `Pealist.decode_xml/2`, `Pealist.encode/3`, `Pealist.encode_binary/2`, and `Pealist.encode_xml/2` now return `{:ok, value} | {:error, reason}` tagged tuples.
- Explicit value structs to prevent Elixir ambiguity and preserve Apple plist semantics:
  - `%Pealist.Data{}` for raw `<data>` blobs vs UTF-8 `String.t()` `<string>`
  - `%Pealist.Date{}` (Apple 2001-01-01 epoch, with `DateTime` helpers)
  - `%Pealist.Real{}` (preserves IEEE 754 `NaN`, `+Inf`, `-Inf`)
  - `%Pealist.Uid{}` (`NSKeyedArchiver` `CF$UID`)
  - `Pealist.Encoder` protocol for custom structs
- Hardened total decoders with cycle detection, `max_depth`, `max_nodes`, UTF-16BE surrogate-pair validation, duplicate-key strategies (`:last_wins`, `:preserve_all`, `:error`), and 1-based XML line/column diagnostics (`%Pealist.Xml.Pos{}`).
- Value-based object interning/deduplication and minimal width encoding in `bplist00`.
- Added 16 Lean 4 kernel-verified laws via Lynx (`mix test.laws`) covering format detection, 128-bit `bplist00` integer packing, UTF-16BE surrogate pairs and whole-string round-trip, RFC 4648 Base64, proleptic Gregorian calendar arithmetic, and `Pealist.Dict` algebraic laws.

## 0.2.2 - 07 Mar 2025

- Avoid squashing spaces

## 0.2.1 - 05 Mar 2025

- Added xml encoding support

## 0.1.3 - 19 Jan 2025

- Initial revision, forked from [plist](https://github.com/ciaran/plist)
