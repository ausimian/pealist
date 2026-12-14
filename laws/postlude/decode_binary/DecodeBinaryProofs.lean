module

public import Elixir.Pealist
public import Elixir.Pealist.Binary.Decode
public import Elixir.Pealist.CodecLawsTest

@[expose] public section

set_option maxHeartbeats 1000000

namespace Elixir.Pealist.CodecLawsTest

open Lynx.Term.Bitstring

/-- Any >=40-byte input whose leading byte is `0` is rejected with `{:error, {:invalid_header, _}}`. -/
theorem decode_binary_rejects_bad_header_proof (rest : Lynx.Term)
    (requires : «decode_binary_rejects_bad_header:requires/1» rest = .ok Lynx.Term.true) :
    «decode_binary_rejects_bad_header:ensures/1» rest = .ok Lynx.Term.true := by
  simp only [«decode_binary_rejects_bad_header:requires/1»] at requires
  cases rest <;> simp [Erlang.erlang.«is_binary/1»] at requires
  rename_i bs lastBits valid
  split at requires <;> simp at requires
  rename_i bs' valid' hEq
  cases hEq
  simp [Erlang.erlang.«byte_size/1»] at requires
  have hge39 : (39 : Int) ≤ bs.size := requires
  have hrep : Lynx.Term.bitstring bs 0 valid = ofBits (toBits bs 0) :=
    (ofBits_toBits_aligned bs).symm
  have hseg1 : integerSegment (.integer 0) (.integer 8) 1 false =
      .ok (ofBits (integerBits 0 8 false)) := integerSegment_bits 0 8
  have hseg2 : binarySegment (ofBits (toBits bs 0)) (.atom "all") 8 = .ok (ofBits (toBits bs 0)) := by
    rw [← hrep]
    exact binarySegment_aligned bs
  let combined := integerBits 0 8 false ++ toBits bs 0
  have hcomb_len : combined.length = 8 + bs.size * 8 := by
    simp [combined, List.length_append, integerBits_length, toBits_length_aligned]
  have hcomb_mod : combined.length % 8 = 0 := by omega
  have hcomb_aligned : ∃ b v, ofBits combined = Lynx.Term.bitstring b 0 v := by
    refine ⟨pack combined, valid_aligned _, ?_⟩
    simp only [ofBits, hcomb_mod]; rfl
  have hcomb_sz : Erlang.erlang.«byte_size/1» (ofBits combined) = .ok (.integer (1 + (bs.size : Int))) := by
    simp only [Erlang.erlang.«byte_size/1», ofBits, pack_size, hcomb_len]
    congr 2; omega
  have hnot_magic : ∀ restTerm,
      matchInteger (ofBits combined) (.integer 64) 1 false false ≠
        some (.integer 7093288613272891440, restTerm) := by
    intro restTerm heq
    have h64 : 64 ≤ combined.length := by omega
    have htake := matchInteger_take combined 64 h64
    change matchInteger (ofBits combined) (.integer 64) 1 false false = _ at htake
    rw [htake] at heq
    have hval : (decodeInteger (combined.take 64) false : Int) = 7093288613272891440 := by
      injection heq with hpair
      have h1 := congrArg Prod.fst hpair
      injection h1
    have hpref : (combined.take 64).take 8 = integerBits 0 8 false := by
      simp only [combined, List.take_take, show min 8 64 = 8 by decide]
      rw [List.take_append_of_le_length (by simp [integerBits_length]),
        List.take_of_length_le (by simp [integerBits_length])]
    have hbits_eq : integerBits (decodeInteger (combined.take 64) false) 64 false = combined.take 64 := by
      have hlen64 : (combined.take 64).length = 64 := List.length_take_of_le h64
      simpa [hlen64] using integerBits_decodeInteger (combined.take 64)
    have htake8 : (integerBits 7093288613272891440 64 false).take 8 = integerBits 0 8 false := by
      rw [← hval, hbits_eq, hpref]
    have hneq : (integerBits 7093288613272891440 64 false).take 8 ≠ integerBits 0 8 false := by decide
    exact hneq htake8
  have hnot_lt40 : ¬ (1 + (bs.size : Int)) < 40 := by omega
  have hchk : Elixir.Pealist.Binary.Decode.«check_header/2» (ofBits combined) (.integer (1 + (bs.size : Int))) =
      .ok (.tuple #[.atom "error", .tuple #[.atom "invalid_header",
        Lynx.Term.bitstring ⟨#[101, 120, 112, 101, 99, 116, 101, 100, 32, 39, 98, 112, 108,
          105, 115, 116, 48, 48, 39, 32, 104, 101, 97, 100, 101, 114]⟩ 0 (by decide)]]) := by
    unfold Elixir.Pealist.Binary.Decode.«check_header/2»
    cases hm : matchInteger (ofBits combined) (.integer 64) 1 false false with
    | none => simp [hnot_lt40]
    | some p =>
      rcases p with ⟨extracted, bits0⟩
      cases extracted with
      | integer n =>
        by_cases hn : n = 7093288613272891440
        · subst hn; exact absurd hm (hnot_magic bits0)
        · simp [hnot_lt40, hn]
      | _ => simp [hnot_lt40]
  have hgk : Lynx.Term.getMapKeys [Lynx.Term.atom "__struct__"]
      (Lynx.Term.map
        [(Lynx.Term.atom "__struct__", Lynx.Term.atom "Elixir.Pealist.DecodeOptions"),
         (Lynx.Term.atom "decode_xml_uid_dicts", Lynx.Term.atom "true"),
         (Lynx.Term.atom "dict_format", Lynx.Term.atom "map"),
         (Lynx.Term.atom "duplicate_keys", Lynx.Term.atom "last_wins"),
         (Lynx.Term.atom "max_depth", Lynx.Term.integer 256),
         (Lynx.Term.atom "max_nodes", Lynx.Term.integer 1000000)]) =
      [Lynx.Term.atom "Elixir.Pealist.DecodeOptions"] := rfl
  obtain ⟨cb, cv, hcb⟩ := hcomb_aligned
  rw [hcb] at hcomb_sz hchk
  rw [hrep]
  simp only [«decode_binary_rejects_bad_header:ensures/1», hseg1, hseg2, append_bits,
    Except.bind, Lynx.Except.ok_bind]
  change (do
    let _2 ← Elixir.Pealist.«decode_binary/1» (ofBits combined)
    Erlang.erlang.«=:=/2» _2 _) = .ok (.atom "true")
  rw [hcb]
  simp [Elixir.Pealist.«decode_binary/1», Elixir.Pealist.«decode_binary/2»,
    Elixir.Pealist.«to_decode_options/1», Elixir.Pealist.Binary.Decode.«decode/2»,
    Elixir.Pealist.Binary.Decode.«parse_trailer/1», hcomb_sz, hchk, hgk,
    Erlang.erlang.«=:=/2»]

end Elixir.Pealist.CodecLawsTest
