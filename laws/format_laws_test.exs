defmodule Pealist.FormatLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  laws "Pealist format auto-detection" do
    law(detect_bplist_magic(rest),
      requires: is_binary(rest),
      ensures: Pealist.detect_format(<<"bplist00", rest::binary>>) === :binary,
      proof: ~LEAN"""
      open Lynx.Term.Bitstring in
      cases rest <;> simp [«detect_bplist_magic:requires/1», Erlang.erlang.«is_binary/1»] at requires
      rename_i bs lastBits valid
      split at requires <;> simp at requires
      rename_i bs' valid' hEq
      cases hEq
      have hrep : Lynx.Term.bitstring bs 0 valid = ofBits (toBits bs 0) :=
        (ofBits_toBits_aligned bs).symm
      have hbin : binarySegment (ofBits (toBits bs 0)) (.atom "all") 8 = .ok (ofBits (toBits bs 0)) := by
        rw [← hrep]
        exact binarySegment_aligned bs
      have hseg : integerSegment (.integer 7093288613272891440) (.integer 64) 1 false =
          .ok (ofBits (integerBits 7093288613272891440 64 false)) := integerSegment_bits _ 64
      have hmod : (7093288613272891440 : Nat) % 2 ^ 64 = 7093288613272891440 := by decide
      have hm : matchInteger (ofBits (integerBits 7093288613272891440 64 false ++ toBits bs 0))
          (.integer 64) 1 false false = some (.integer 7093288613272891440, ofBits (toBits bs 0)) := by
        have h := matchInteger_prefix (integerBits (7093288613272891440 : Nat) 64 false) (toBits bs 0)
        rw [integerBits_length, decodeInteger_integerBits, hmod] at h
        exact h
      have htail : matchTail (ofBits (toBits bs 0)) (.atom "all") 8 = true := by
        rw [← hrep]
        simp only [matchTail, bitSize]
        split
        · split <;> simp
        · omega
      rw [hrep]
      simp only [«detect_bplist_magic:ensures/1», hseg, hbin, append_bits, Except.bind,
        Lynx.Except.ok_bind, Elixir.Pealist.«detect_format/1», hm, extract_some, htail,
        pure, Except.pure, Erlang.erlang.«=:=/2»]
      rfl
      """
    )

    law(detect_xml_prefix(rest),
      requires: is_binary(rest),
      ensures: Pealist.detect_format(<<"<?xml", rest::binary>>) === :xml,
      proof: ~LEAN"""
      open Lynx.Term.Bitstring in
      cases rest <;> simp [«detect_xml_prefix:requires/1», Erlang.erlang.«is_binary/1»] at requires
      rename_i bs lastBits valid
      split at requires <;> simp at requires
      rename_i bs' valid' hEq
      cases hEq
      have hrep : Lynx.Term.bitstring bs 0 valid = ofBits (toBits bs 0) :=
        (ofBits_toBits_aligned bs).symm
      have hlen : (toBits bs 0).length % 8 = 0 := by rw [toBits_length_aligned]; omega
      have hbin : binarySegment (ofBits (toBits bs 0)) (.atom "all") 8 = .ok (ofBits (toBits bs 0)) := by
        rw [← hrep]
        exact binarySegment_aligned bs
      have hseg : integerSegment (.integer 258762894700) (.integer 40) 1 false =
          .ok (ofBits (integerBits 258762894700 40 false)) := integerSegment_bits _ 40
      let combined := integerBits 258762894700 40 false ++ toBits bs 0
      have hcomb_len : combined.length % 8 = 0 := by
        simp only [combined, List.length_append, integerBits_length]; omega
      have hnot_magic : ∀ restTerm,
          matchInteger (ofBits combined) (.integer 64) 1 false false ≠
            some (.integer 7093288613272891440, restTerm) := by
        intro restTerm heq
        by_cases h64 : 64 ≤ combined.length
        · have htake := matchInteger_take combined 64 h64
          change matchInteger (ofBits combined) (.integer 64) 1 false false = _ at htake
          rw [htake] at heq
          have hval : (decodeInteger (combined.take 64) false : Int) = 7093288613272891440 := by
            injection heq with hpair
            have h1 := congrArg Prod.fst hpair
            injection h1
          have hpref : (combined.take 64).take 40 = integerBits 258762894700 40 false := by
            simp only [combined, List.take_take, show min 40 64 = 40 by decide]
            rw [List.take_append_of_le_length (by simp [integerBits_length]),
              List.take_of_length_le (by simp [integerBits_length])]
          have hbits_eq : integerBits (decodeInteger (combined.take 64) false) 64 false = combined.take 64 := by
            have hlen64 : (combined.take 64).length = 64 := List.length_take_of_le h64
            simpa [hlen64] using integerBits_decodeInteger (combined.take 64)
          have htake40 : (integerBits 7093288613272891440 64 false).take 40 = integerBits 258762894700 40 false := by
            rw [← hval, hbits_eq, hpref]
          have hneq : (integerBits 7093288613272891440 64 false).take 40 ≠ integerBits 258762894700 40 false := by
            decide
          exact hneq htake40
        · have hnone : matchInteger (ofBits combined) (.integer 64) 1 false false = none := by
            simp [matchInteger, ofBits, pack_toBits, h64]
          rw [hnone] at heq
          contradiction
      have hcomb_aligned : ∃ b v, ofBits combined = Lynx.Term.bitstring b 0 v := by
        refine ⟨pack combined, valid_aligned _, ?_⟩
        simp only [ofBits, hcomb_len]; rfl
      rw [hrep]
      simp only [«detect_xml_prefix:ensures/1», hseg, hbin, append_bits, Except.bind]
      change (do
        let _2 ← Elixir.Pealist.«detect_format/1» (ofBits combined)
        Erlang.erlang.«=:=/2» _2 (.atom "xml")) = .ok (.atom "true")
      obtain ⟨cb, cv, hcb⟩ := hcomb_aligned
      unfold Elixir.Pealist.«detect_format/1»
      cases hm : matchInteger (ofBits combined) (.integer 64) 1 false false with
      | none =>
        simp [hcb, Erlang.erlang.«=:=/2»]
      | some p =>
        rcases p with ⟨extracted, bits0⟩
        cases extracted with
        | integer n =>
          by_cases hn : n = 7093288613272891440
          · subst hn; exact absurd hm (hnot_magic bits0)
          · simp [hn, hcb, Erlang.erlang.«=:=/2»]
        | _ =>
          simp [hcb, Erlang.erlang.«=:=/2»]
      """
    )

    law(detect_format_total(bytes),
      requires: is_binary(bytes),
      ensures: Pealist.detect_format(bytes) === :binary or Pealist.detect_format(bytes) === :xml,
      proof: ~LEAN"""
      cases bytes <;> simp [«detect_format_total:requires/1», Erlang.erlang.«is_binary/1»] at requires
      rename_i bs lastBits valid
      split at requires <;> simp at requires
      rename_i bs' valid' hEq
      cases hEq
      simp only [«detect_format_total:ensures/1», Elixir.Pealist.«detect_format/1»]
      cases hm : Lynx.Term.Bitstring.matchInteger (Lynx.Term.bitstring bs 0 valid) (.integer 64) 1 false false with
      | none => simp [Erlang.erlang.«=:=/2»]
      | some p =>
        rcases p with ⟨extracted, bits0⟩
        cases extracted with
        | integer n =>
          by_cases hn : n = 7093288613272891440
          · subst hn
            cases ht : Lynx.Term.Bitstring.matchTail bits0 (.atom "all") 8 <;>
              simp [ht, Erlang.erlang.«=:=/2»]
          · simp [hn, Erlang.erlang.«=:=/2»]
        | _ => simp [Erlang.erlang.«=:=/2»]
      """
    )
  end
end
