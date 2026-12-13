# Changelog

<!-- %% CHANGELOG_ENTRIES %% -->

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
