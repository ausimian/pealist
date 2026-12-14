module

public import Elixir.Pealist
public import Elixir.Pealist.Xml.Decode
public import Elixir.Pealist.Xml.Lexer
public import Elixir.Pealist.CodecLawsTest

@[expose] public section

set_option maxHeartbeats 1000000

namespace Elixir.Pealist.CodecLawsTest

open Lynx.Term.Bitstring

/-- Empty and BOM-only inputs return `{:error, {:unexpected_tag, _, "<plist>", "EOF"}}`. -/
theorem decode_xml_rejects_empty_proof (bom? : Lynx.Term)
    (requires : «decode_xml_rejects_empty:requires/1» bom? = .ok Lynx.Term.true) :
    «decode_xml_rejects_empty:ensures/1» bom? = .ok Lynx.Term.true := by
  have hgk : Lynx.Term.getMapKeys [Lynx.Term.atom "__struct__"]
      (Lynx.Term.map
        [(Lynx.Term.atom "__struct__", Lynx.Term.atom "Elixir.Pealist.DecodeOptions"),
         (Lynx.Term.atom "decode_xml_uid_dicts", Lynx.Term.atom "true"),
         (Lynx.Term.atom "dict_format", Lynx.Term.atom "map"),
         (Lynx.Term.atom "duplicate_keys", Lynx.Term.atom "last_wins"),
         (Lynx.Term.atom "max_depth", Lynx.Term.integer 256),
         (Lynx.Term.atom "max_nodes", Lynx.Term.integer 1000000)]) =
      [Lynx.Term.atom "Elixir.Pealist.DecodeOptions"] := rfl
  have hskip : Elixir.Pealist.Xml.Decode.«skip_ws/1» .nil = .ok .nil := by
    simp [Elixir.Pealist.Xml.Decode.«skip_ws/1»]
  cases bom? <;> simp [«decode_xml_rejects_empty:requires/1», Erlang.erlang.«is_boolean/1»] at requires
  rename_i a
  split at requires <;> simp at requires
  · rename_i heq_a; injection heq_a with ha; subst ha
    let bom := Lynx.Term.bitstring ⟨#[239, 187, 191]⟩ 0 (by decide)
    let b2 := Lynx.Term.bitstring ⟨#[187, 191]⟩ 0 (by decide)
    let b1 := Lynx.Term.bitstring ⟨#[191]⟩ 0 (by decide)
    let b0 := Lynx.Term.bitstring ⟨#[]⟩ 0 (by decide)
    have hm1 : matchInteger bom (.integer 8) 1 false false = some (.integer 239, b2) := rfl
    have hm2 : matchInteger b2 (.integer 8) 1 false false = some (.integer 187, b1) := rfl
    have hm3 : matchInteger b1 (.integer 8) 1 false false = some (.integer 191, b0) := rfl
    have hmt2 : matchTail b2 (.atom "all") 8 = true := rfl
    have hmt1 : matchTail b1 (.atom "all") 8 = true := rfl
    have hmt0 : matchTail b0 (.atom "all") 8 = true := rfl
    have hlex : ∀ orig, Elixir.Pealist.Xml.Lexer.«lex/4» b0 orig (.integer 3) .nil =
        .ok (.tuple #[.atom "ok", .nil]) := by
      intro orig
      rw [Elixir.Pealist.Xml.Lexer.«lex/4».eq_1]
      have hend : matchEnd b0 = true := rfl
      simp [hend, Erlang.lists.«reverse/1»]
    have htok : Elixir.Pealist.Xml.Lexer.«tokenize/1» bom = .ok (.tuple #[.atom "ok", .nil]) := by
      unfold Elixir.Pealist.Xml.Lexer.«tokenize/1»
      simp [bom, hm1, hm2, hm3, extract_some, hmt0, hlex]
    have hcount : Elixir.Pealist.Xml.Lexer.«count_line_col/3» bom (.integer 1) (.integer 1) =
        .ok (.tuple #[.integer 1, .integer 4]) := by
      have hend3 : matchEnd bom = false := rfl
      have hend2 : matchEnd b2 = false := rfl
      have hend1 : matchEnd b1 = false := rfl
      have hend0 : matchEnd b0 = true := rfl
      rw [Elixir.Pealist.Xml.Lexer.«count_line_col/3».eq_1]
      simp [hend3, hm1, extract_some, hmt2]
      rw [Elixir.Pealist.Xml.Lexer.«count_line_col/3».eq_1]
      simp [hend2, hm2, extract_some, hmt1]
      rw [Elixir.Pealist.Xml.Lexer.«count_line_col/3».eq_1]
      simp [hend1, hm3, extract_some, hmt0]
      rw [Elixir.Pealist.Xml.Lexer.«count_line_col/3».eq_1]
      simp [hend0]
    have hpos : Elixir.Pealist.Xml.Lexer.«pos_to_xml_pos/2» bom (.integer 3) =
        .ok (Lynx.Term.map
          [(Lynx.Term.atom "__struct__", Lynx.Term.atom "Elixir.Pealist.Xml.Pos"),
           (Lynx.Term.atom "byte_offset", Lynx.Term.integer 3),
           (Lynx.Term.atom "line", Lynx.Term.integer 1),
           (Lynx.Term.atom "col", Lynx.Term.integer 4)]) := by
      have hsz : Erlang.erlang.«byte_size/1» bom = .ok (.integer 3) := rfl
      have hmb : matchBinary bom (.integer 3) 8 = some (bom, b0) := rfl
      simp [Elixir.Pealist.Xml.Lexer.«pos_to_xml_pos/2», hsz, hmb, extract_some, hmt0, hcount]
    have hsz : Erlang.erlang.«byte_size/1» bom = .ok (.integer 3) := rfl
    have hdec : Elixir.Pealist.«decode_xml/1» bom =
        .ok (.tuple #[.atom "error", .tuple #[.atom "unexpected_tag",
          Lynx.Term.map
            [(Lynx.Term.atom "__struct__", Lynx.Term.atom "Elixir.Pealist.Xml.Pos"),
             (Lynx.Term.atom "byte_offset", Lynx.Term.integer 3),
             (Lynx.Term.atom "line", Lynx.Term.integer 1),
             (Lynx.Term.atom "col", Lynx.Term.integer 4)],
          Lynx.Term.bitstring ⟨#[60, 112, 108, 105, 115, 116, 62]⟩ 0 (by decide),
          Lynx.Term.bitstring ⟨#[69, 79, 70]⟩ 0 (by decide)]]) := by
      simp [Elixir.Pealist.«decode_xml/1», Elixir.Pealist.«decode_xml/2»,
        Elixir.Pealist.«to_decode_options/1», Elixir.Pealist.Xml.Decode.«decode/2»,
        Elixir.Pealist.Xml.Decode.«expect_plist_open/2», Elixir.Pealist.Xml.Decode.«eof_pos/1»,
        bom, hgk, htok, hskip, hsz, hpos]
    simp [«decode_xml_rejects_empty:ensures/1», bom, hdec]
  · rename_i heq_a; injection heq_a with ha; subst ha
    let b0 := Lynx.Term.bitstring ⟨#[]⟩ 0 (by decide)
    have hnone : matchInteger b0 (.integer 8) 1 false false = none := rfl
    have hmt0 : matchTail b0 (.atom "all") 8 = true := rfl
    have hlex : ∀ orig, Elixir.Pealist.Xml.Lexer.«lex/4» b0 orig (.integer 0) .nil =
        .ok (.tuple #[.atom "ok", .nil]) := by
      intro orig
      rw [Elixir.Pealist.Xml.Lexer.«lex/4».eq_1]
      have hend : matchEnd b0 = true := rfl
      simp [hend, Erlang.lists.«reverse/1»]
    have htok : Elixir.Pealist.Xml.Lexer.«tokenize/1» b0 = .ok (.tuple #[.atom "ok", .nil]) := by
      unfold Elixir.Pealist.Xml.Lexer.«tokenize/1»
      simp [b0, hnone, extract_none, hlex]
    have hpos : Elixir.Pealist.Xml.Lexer.«pos_to_xml_pos/2» b0 (.integer 0) =
        .ok (Lynx.Term.map
          [(Lynx.Term.atom "__struct__", Lynx.Term.atom "Elixir.Pealist.Xml.Pos"),
           (Lynx.Term.atom "byte_offset", Lynx.Term.integer 0),
           (Lynx.Term.atom "line", Lynx.Term.integer 1),
           (Lynx.Term.atom "col", Lynx.Term.integer 1)]) := by
      have hsz : Erlang.erlang.«byte_size/1» b0 = .ok (.integer 0) := rfl
      have hmb : matchBinary b0 (.integer 0) 8 = some (b0, b0) := rfl
      have hcount : Elixir.Pealist.Xml.Lexer.«count_line_col/3» b0 (.integer 1) (.integer 1) =
          .ok (.tuple #[.integer 1, .integer 1]) := by
        rw [Elixir.Pealist.Xml.Lexer.«count_line_col/3».eq_1]
        have hend : matchEnd b0 = true := rfl
        simp [hend]
      simp [Elixir.Pealist.Xml.Lexer.«pos_to_xml_pos/2», hsz, hmb, extract_some, hmt0, hcount]
    have hsz : Erlang.erlang.«byte_size/1» b0 = .ok (.integer 0) := rfl
    have hdec : Elixir.Pealist.«decode_xml/1» b0 =
        .ok (.tuple #[.atom "error", .tuple #[.atom "unexpected_tag",
          Lynx.Term.map
            [(Lynx.Term.atom "__struct__", Lynx.Term.atom "Elixir.Pealist.Xml.Pos"),
             (Lynx.Term.atom "byte_offset", Lynx.Term.integer 0),
             (Lynx.Term.atom "line", Lynx.Term.integer 1),
             (Lynx.Term.atom "col", Lynx.Term.integer 1)],
          Lynx.Term.bitstring ⟨#[60, 112, 108, 105, 115, 116, 62]⟩ 0 (by decide),
          Lynx.Term.bitstring ⟨#[69, 79, 70]⟩ 0 (by decide)]]) := by
      simp [Elixir.Pealist.«decode_xml/1», Elixir.Pealist.«decode_xml/2»,
        Elixir.Pealist.«to_decode_options/1», Elixir.Pealist.Xml.Decode.«decode/2»,
        Elixir.Pealist.Xml.Decode.«expect_plist_open/2», Elixir.Pealist.Xml.Decode.«eof_pos/1»,
        b0, hgk, htok, hskip, hsz, hpos]
    simp [«decode_xml_rejects_empty:ensures/1», b0, hdec]

end Elixir.Pealist.CodecLawsTest
