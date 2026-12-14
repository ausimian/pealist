module

public import Elixir.Pealist.Xml.Decode
public import Elixir.Pealist.Xml.Lexer
public import Elixir.Pealist.CodecLawsTest

@[expose] public section

set_option maxHeartbeats 1000000

namespace Elixir.Pealist.CodecLawsTest

open Lynx.Term.Bitstring

/-- Pure decimal integer parsing with surrounding ASCII whitespace for all digits `'0'..'9'`. -/
theorem parse_xml_int_single_digit_proof (d offset : Lynx.Term)
    (requires : «parse_xml_int_single_digit:requires/2» d offset = .ok Lynx.Term.true) :
    «parse_xml_int_single_digit:ensures/2» d offset = .ok Lynx.Term.true := by
  cases d <;> cases offset <;>
    simp [«parse_xml_int_single_digit:requires/2», Erlang.erlang.«is_integer/1»] at requires
  rename_i dn off
  rcases requires with ⟨hge, hle⟩
  have hdn_nat : ∃ k : Nat, dn = (k : Int) ∧ 48 ≤ k ∧ k ≤ 57 := ⟨dn.toNat, by omega, by omega, by omega⟩
  obtain ⟨k, rfl, hklo, hkhi⟩ := hdn_nat
  have hseg1 : integerSegment (.integer 32) (.integer 8) 1 false =
      .ok (ofBits (integerBits 32 8 false)) := integerSegment_bits 32 8
  have hseg2 : integerSegment (.integer k) (.integer 8) 1 false =
      .ok (ofBits (integerBits k 8 false)) := integerSegment_bits k 8
  have hseg3 : integerSegment (.integer 10) (.integer 8) 1 false =
      .ok (ofBits (integerBits 10 8 false)) := integerSegment_bits 10 8
  let bits := integerBits 32 8 false ++ (integerBits k 8 false ++ integerBits 10 8 false)
  have hbits_mod : bits.length % 8 = 0 := by
    simp [bits, List.length_append, integerBits_length]
  have hbits_aligned : ∃ b v, ofBits bits = Lynx.Term.bitstring b 0 v := by
    refine ⟨pack bits, valid_aligned _, ?_⟩
    simp only [ofBits, hbits_mod]; rfl
  have htail2 : matchTail (ofBits (integerBits k 8 false ++ integerBits 10 8 false)) (.atom "all") 8 = true := by
    simp [matchTail, ofBits, bitSize, pack_size, integerBits_length]
  have htail1 : matchTail (ofBits (integerBits 10 8 false)) (.atom "all") 8 = true := by
    simp [matchTail, ofBits, bitSize, pack_size, integerBits_length]
  have htail0 : matchTail (ofBits []) (.atom "all") 8 = true := by
    simp [matchTail, ofBits, bitSize, pack_size]
  have hm_sp : matchInteger (ofBits bits) (.integer 8) 1 false false =
      some (.integer 32, ofBits (integerBits k 8 false ++ integerBits 10 8 false)) := by
    have h := matchInteger_prefix (integerBits (32 : Nat) 8 false) (integerBits k 8 false ++ integerBits 10 8 false)
    rw [integerBits_length, decodeInteger_integerBits, show (32 : Nat) % 2 ^ 8 = 32 by decide] at h
    exact h
  have hm_k : matchInteger (ofBits (integerBits k 8 false ++ integerBits 10 8 false))
      (.integer 8) 1 false false =
      some (.integer k, ofBits (integerBits 10 8 false)) := by
    have h := matchInteger_prefix (integerBits k 8 false) (integerBits 10 8 false)
    rw [integerBits_length, decodeInteger_integerBits, Nat.mod_eq_of_lt (by omega)] at h
    exact h
  have hm_nl : matchInteger (ofBits (integerBits 10 8 false)) (.integer 8) 1 false false =
      some (.integer 10, ofBits []) := by
    have h := matchInteger_prefix (integerBits (10 : Nat) 8 false) []
    rw [List.append_nil, integerBits_length, decodeInteger_integerBits, show (10 : Nat) % 2 ^ 8 = 10 by decide] at h
    exact h
  have hm_k16 : matchInteger (ofBits (integerBits k 8 false ++ integerBits 10 8 false))
      (.integer 16) 1 false false =
      some (.integer ((k : Int) * 256 + 10), ofBits []) := by
    have hsplit : integerBits (k * 256 + 10 : Nat) 16 false =
        integerBits k 8 false ++ integerBits 10 8 false := by
      have hcases : k = 48 ∨ k = 49 ∨ k = 50 ∨ k = 51 ∨ k = 52 ∨
          k = 53 ∨ k = 54 ∨ k = 55 ∨ k = 56 ∨ k = 57 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have h := matchInteger_prefix (integerBits (k * 256 + 10 : Nat) 16 false) []
    rw [List.append_nil, integerBits_length, decodeInteger_integerBits,
      Nat.mod_eq_of_lt (by omega), hsplit] at h
    simpa [Int.natCast_add, Int.natCast_mul] using h
  have htrim : Elixir.Pealist.Xml.Decode.«trim_leading_ws/1» (ofBits bits) =
      .ok (ofBits (integerBits k 8 false ++ integerBits 10 8 false)) := by
    rw [Elixir.Pealist.Xml.Decode.«trim_leading_ws/1».eq_1]
    simp only [hm_sp, extract_some, htail2, Lynx.Term.isMember_cons,
      Lynx.Term.compareExact_eq_integer]
    simp only [Lynx.Except.guard]
    rw [Elixir.Pealist.Xml.Decode.«trim_leading_ws/1».eq_1]
    simp only [hm_k, extract_some, htail1, Lynx.Term.isMember_cons, Lynx.Term.isMember_nil,
      Lynx.Term.compareExact_eq_integer]
    simp [show (k : Int) ≠ 32 by omega, show (k : Int) ≠ 9 by omega,
      show (k : Int) ≠ 10 by omega, show (k : Int) ≠ 13 by omega]
  have hsign : Elixir.Pealist.Xml.Decode.«strip_sign/1»
      (ofBits (integerBits k 8 false ++ integerBits 10 8 false)) =
      .ok (.tuple #[.atom "false", ofBits (integerBits k 8 false ++ integerBits 10 8 false)]) := by
    simp [Elixir.Pealist.Xml.Decode.«strip_sign/1», hm_k, extract_some,
      show (k : Int) ≠ 45 by omega, show (k : Int) ≠ 43 by omega]
  have hbase : Elixir.Pealist.Xml.Decode.«strip_base/1»
      (ofBits (integerBits k 8 false ++ integerBits 10 8 false)) =
      .ok (.tuple #[.integer 10, ofBits (integerBits k 8 false ++ integerBits 10 8 false)]) := by
    have hne1 : (k : Int) * 256 + 10 ≠ 12408 := by omega
    have hne2 : (k : Int) * 256 + 10 ≠ 12376 := by omega
    simp [Elixir.Pealist.Xml.Decode.«strip_base/1», hm_k16, extract_some, hne1, hne2]
  have hws0 : Elixir.Pealist.Xml.Decode.«ws_only?/1» (ofBits []) = .ok (.atom "true") := by
    rw [Elixir.Pealist.Xml.Decode.«ws_only?/1».eq_1]
    simp [matchEnd_bits]
  have hscan : Elixir.Pealist.Xml.Decode.«scan_int_digits/3»
      (ofBits (integerBits k 8 false ++ integerBits 10 8 false)) (.integer 10) (.integer 0) =
      .ok (.tuple #[.atom "ok", .integer 1]) := by
    rw [Elixir.Pealist.Xml.Decode.«scan_int_digits/3».eq_1]
    simp only [matchEnd_bits, hm_k, extract_some, htail1]
    simp [show (48 : Int) ≤ k by omega, show (k : Int) ≤ 57 by omega]
    rw [Elixir.Pealist.Xml.Decode.«scan_int_digits/3».eq_1]
    simp only [matchEnd_bits, hm_nl, extract_some, htail0]
    simp [hws0]
  have hmb1 : matchBinary (ofBits (integerBits k 8 false ++ integerBits 10 8 false)) (.integer 1) 8 =
      some (ofBits (integerBits k 8 false), ofBits (integerBits 10 8 false)) := by
    have hcases : k = 48 ∨ k = 49 ∨ k = 50 ∨ k = 51 ∨ k = 52 ∨
        k = 53 ∨ k = 54 ∨ k = 55 ∨ k = 56 ∨ k = 57 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hdec10 : Elixir.Pealist.Xml.Decode.«decode_int_digits/2» (ofBits (integerBits k 8 false)) (.integer 10) =
      .ok (.integer ((k : Int) - 48)) := by
    have hsz1 : Erlang.erlang.«byte_size/1» (ofBits (integerBits k 8 false)) = .ok (.integer 1) := by
      simp [Erlang.erlang.«byte_size/1», ofBits, pack_size, integerBits_length]
    have hm1 : matchInteger (ofBits (integerBits k 8 false)) (.integer 8) 1 false false =
        some (.integer k, ofBits []) := by
      have h := matchInteger_prefix (integerBits k 8 false) []
      rw [List.append_nil, integerBits_length, decodeInteger_integerBits, Nat.mod_eq_of_lt (by omega)] at h
      exact h
    have hsmall : Elixir.Pealist.Xml.Decode.«parse_dec_small/2» (ofBits (integerBits k 8 false)) (.integer 0) =
        .ok (.integer ((k : Int) - 48)) := by
      rw [Elixir.Pealist.Xml.Decode.«parse_dec_small/2».eq_1]
      simp only [matchEnd_bits, hm1, extract_some, htail0]
      simp
      rw [Elixir.Pealist.Xml.Decode.«parse_dec_small/2».eq_1]
      simp [matchEnd_bits]
    simp [Elixir.Pealist.Xml.Decode.«decode_int_digits/2», hsz1, hsmall]
  obtain ⟨cb, cv, hcb⟩ := hbits_aligned
  rw [hcb] at htrim
  simp only [«parse_xml_int_single_digit:ensures/2», hseg1, hseg2, hseg3, append_bits,
    Except.bind, Lynx.Except.ok_bind]
  change (do
    let _4 ← Elixir.Pealist.Xml.Decode.«parse_xml_int/2» (ofBits bits) (.integer off)
    let _5 ← Erlang.erlang.«-/2» (.integer k) (.integer 48)
    Erlang.erlang.«=:=/2» _4 (.tuple #[.atom "ok", _5])) = .ok (.atom "true")
  rw [hcb]
  simp [Elixir.Pealist.Xml.Decode.«parse_xml_int/2», htrim, hsign, hbase, hscan, hmb1,
    extract_some, htail1, hdec10, Erlang.erlang.«=:=/2»]

/-- Byte offset 0 maps to 1-based line 1, column 1 for any binary input. -/
theorem lexer_pos_at_zero_proof (bytes : Lynx.Term)
    (requires : «lexer_pos_at_zero:requires/1» bytes = .ok Lynx.Term.true) :
    «lexer_pos_at_zero:ensures/1» bytes = .ok Lynx.Term.true := by
  cases bytes <;> simp [«lexer_pos_at_zero:requires/1», Erlang.erlang.«is_binary/1»] at requires
  rename_i bs lastBits valid
  split at requires <;> simp at requires
  rename_i bs' valid' hEq
  cases hEq
  have hsz : Erlang.erlang.«byte_size/1» (Lynx.Term.bitstring bs 0 valid) = .ok (.integer bs.size) := by
    simp [Erlang.erlang.«byte_size/1»]
  have hmb : matchBinary (Lynx.Term.bitstring bs 0 valid) (.integer 0) 8 =
      some (ofBits [], Lynx.Term.bitstring bs 0 valid) := by
    rw [matchBinary_eq_bitwise]
    simp [ofBits_toBits_aligned]
  have htail : matchTail (Lynx.Term.bitstring bs 0 valid) (.atom "all") 8 = true := by
    simp only [matchTail, bitSize]
    split
    · split <;> simp
    · omega
  have hcount : Elixir.Pealist.Xml.Lexer.«count_line_col/3» (ofBits []) (.integer 1) (.integer 1) =
      .ok (.tuple #[.integer 1, .integer 1]) := by
    rw [Elixir.Pealist.Xml.Lexer.«count_line_col/3».eq_1]
    simp [matchEnd_bits]
  simp only [«lexer_pos_at_zero:ensures/1», Elixir.Pealist.Xml.Lexer.«pos_to_xml_pos/2», hsz]
  by_cases h0 : 0 < bs.size
  · simp [h0, hmb, extract_some, htail, hcount, Erlang.erlang.«=:=/2»]
    decide
  · have hzero : bs.size = 0 := by omega
    simp [hzero, hmb, extract_some, htail, hcount, Erlang.erlang.«=:=/2»]
    decide

/-- Tokenizing an empty or BOM-only document returns `{:ok, []}` with structurally terminating lexing. -/
theorem lexer_tokenize_empty_proof (bom? : Lynx.Term)
    (requires : «lexer_tokenize_empty:requires/1» bom? = .ok Lynx.Term.true) :
    «lexer_tokenize_empty:ensures/1» bom? = .ok Lynx.Term.true := by
  cases bom? <;> simp [«lexer_tokenize_empty:requires/1», Erlang.erlang.«is_boolean/1»] at requires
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
    have hmt : matchTail b0 (.atom "all") 8 = true := rfl
    have hlex : ∀ orig, Elixir.Pealist.Xml.Lexer.«lex/4» b0 orig (.integer 3) .nil =
        .ok (.tuple #[.atom "ok", .nil]) := by
      intro orig
      rw [Elixir.Pealist.Xml.Lexer.«lex/4».eq_1]
      have hend : matchEnd b0 = true := rfl
      simp [hend, Erlang.lists.«reverse/1»]
    simp only [«lexer_tokenize_empty:ensures/1», Elixir.Pealist.Xml.Lexer.«tokenize/1»]
    change (do
      let _6 ← extract (matchInteger bom (.integer 8) 1 false false) _ _
      Erlang.erlang.«=:=/2» _6 (.tuple #[.atom "ok", .nil])) = .ok (.atom "true")
    simp [hm1, hm2, hm3, extract_some, hmt, hlex, Erlang.erlang.«=:=/2»]
  · rename_i heq_a; injection heq_a with ha; subst ha
    let b0 := Lynx.Term.bitstring ⟨#[]⟩ 0 (by decide)
    have hnone : matchInteger b0 (.integer 8) 1 false false = none := rfl
    have hlex : ∀ orig, Elixir.Pealist.Xml.Lexer.«lex/4» b0 orig (.integer 0) .nil =
        .ok (.tuple #[.atom "ok", .nil]) := by
      intro orig
      rw [Elixir.Pealist.Xml.Lexer.«lex/4».eq_1]
      have hend : matchEnd b0 = true := rfl
      simp [hend, Erlang.lists.«reverse/1»]
    simp only [«lexer_tokenize_empty:ensures/1», Elixir.Pealist.Xml.Lexer.«tokenize/1»]
    simp [b0] at hnone hlex ⊢
    simp [hnone, extract_none, hlex, Erlang.erlang.«=:=/2»]

end Elixir.Pealist.CodecLawsTest
