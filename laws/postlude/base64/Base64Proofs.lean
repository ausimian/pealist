module

public import Elixir.Pealist.Internal.Base64
public import Elixir.Pealist.Base64LawsTest

@[expose] public section

set_option maxHeartbeats 1000000

namespace Elixir.Pealist.Base64LawsTest

open Lynx.Term.Bitstring

/-- RFC 4648 sextet encode/decode round-trip for all `0 <= v < 64`. -/
theorem sextet_roundtrip_proof (v : Lynx.Term)
    (requires : «sextet_roundtrip:requires/1» v = .ok Lynx.Term.true) :
    «sextet_roundtrip:ensures/1» v = .ok Lynx.Term.true := by
  cases v <;> simp [«sextet_roundtrip:requires/1», Erlang.erlang.«is_integer/1»] at requires
  rename_i n
  rcases requires with ⟨hge, hlt⟩
  by_cases h26 : n < 26
  · simp [«sextet_roundtrip:ensures/1»,
      Elixir.Pealist.Internal.Base64.«encode_sextet/1»,
      Elixir.Pealist.Internal.Base64.«decode_sextet/1»,
      hge, h26, show 65 ≤ 65 + n by omega, show 65 + n ≤ 90 by omega,
      show 65 + n - 65 = n by omega, Erlang.erlang.«=:=/2»]
  · by_cases h52 : n < 52
    · simp [«sextet_roundtrip:ensures/1»,
        Elixir.Pealist.Internal.Base64.«encode_sextet/1»,
        Elixir.Pealist.Internal.Base64.«decode_sextet/1»,
        hge, h26, h52, show 26 ≤ n by omega,
        show 65 ≤ 71 + n by omega, show ¬ 71 + n ≤ 90 by omega,
        show 97 ≤ 71 + n by omega, show 71 + n ≤ 122 by omega,
        show 71 + n - 71 = n by omega, Erlang.erlang.«=:=/2»]
    · by_cases h62 : n < 62
      · simp [«sextet_roundtrip:ensures/1»,
          Elixir.Pealist.Internal.Base64.«encode_sextet/1»,
          Elixir.Pealist.Internal.Base64.«decode_sextet/1»,
          hge, h26, h52, h62, show 52 ≤ n by omega,
          show ¬ 65 ≤ n - 4 by omega, show ¬ 97 ≤ n - 4 by omega,
          show 48 ≤ n - 4 by omega, show n - 4 ≤ 57 by omega,
          show n - 4 + 4 = n by omega, Erlang.erlang.«=:=/2»]
      · have hcases : n = 62 ∨ n = 63 := by omega
        rcases hcases with rfl | rfl <;>
          simp [«sextet_roundtrip:ensures/1»,
            Elixir.Pealist.Internal.Base64.«encode_sextet/1»,
            Elixir.Pealist.Internal.Base64.«decode_sextet/1»,
            Erlang.erlang.«=:=/2»]

/-- Encoded Base64 sextets never collide with `=` padding or ASCII whitespace. -/
theorem sextet_not_pad_or_ws_proof (v : Lynx.Term)
    (requires : «sextet_not_pad_or_ws:requires/1» v = .ok Lynx.Term.true) :
    «sextet_not_pad_or_ws:ensures/1» v = .ok Lynx.Term.true := by
  cases v <;> simp [«sextet_not_pad_or_ws:requires/1», Erlang.erlang.«is_integer/1»] at requires
  rename_i n
  rcases requires with ⟨hge, hlt⟩
  by_cases h26 : n < 26
  · simp [«sextet_not_pad_or_ws:ensures/1»,
      Elixir.Pealist.Internal.Base64.«encode_sextet/1»,
      Elixir.Pealist.Internal.Base64.«ascii_ws?/1»,
      hge, h26, show 65 + n ≠ 61 by omega, show 65 + n ≠ 32 by omega,
      show 65 + n ≠ 9 by omega, show 65 + n ≠ 10 by omega, show 65 + n ≠ 13 by omega,
      Erlang.erlang.«=/=/2», Erlang.erlang.«=:=/2», Erlang.erlang.«not/1»]
  · by_cases h52 : n < 52
    · simp [«sextet_not_pad_or_ws:ensures/1»,
        Elixir.Pealist.Internal.Base64.«encode_sextet/1»,
        Elixir.Pealist.Internal.Base64.«ascii_ws?/1»,
        hge, h26, h52, show 26 ≤ n by omega,
        show 71 + n ≠ 61 by omega, show 71 + n ≠ 32 by omega,
        show 71 + n ≠ 9 by omega, show 71 + n ≠ 10 by omega, show 71 + n ≠ 13 by omega,
        Erlang.erlang.«=/=/2», Erlang.erlang.«=:=/2», Erlang.erlang.«not/1»]
    · by_cases h62 : n < 62
      · simp [«sextet_not_pad_or_ws:ensures/1»,
          Elixir.Pealist.Internal.Base64.«encode_sextet/1»,
          Elixir.Pealist.Internal.Base64.«ascii_ws?/1»,
          hge, h26, h52, h62, show 52 ≤ n by omega,
          show n - 4 ≠ 61 by omega, show n - 4 ≠ 32 by omega,
          show n - 4 ≠ 9 by omega, show n - 4 ≠ 10 by omega, show n - 4 ≠ 13 by omega,
          Erlang.erlang.«=/=/2», Erlang.erlang.«=:=/2», Erlang.erlang.«not/1»]
      · have hcases : n = 62 ∨ n = 63 := by omega
        rcases hcases with rfl | rfl <;>
          simp [«sextet_not_pad_or_ws:ensures/1»,
            Elixir.Pealist.Internal.Base64.«encode_sextet/1»,
            Elixir.Pealist.Internal.Base64.«ascii_ws?/1»,
            Erlang.erlang.«=/=/2», Erlang.erlang.«=:=/2», Erlang.erlang.«not/1»]

/-- `Base64.encode/1` always produces output whose byte size is divisible by 4. -/
theorem base64_length_mod_4_proof (bytes : Lynx.Term)
    (requires : «base64_length_mod_4:requires/1» bytes = .ok Lynx.Term.true) :
    «base64_length_mod_4:ensures/1» bytes = .ok Lynx.Term.true := by
  cases bytes <;> simp [«base64_length_mod_4:requires/1», Erlang.erlang.«is_binary/1»] at requires
  rename_i bs lastBits valid
  split at requires <;> simp at requires
  rename_i bs' valid' hEq
  cases hEq
  have sextetOk (n : Nat) (hn : n < 64) :
      ∃ c : Nat, c < 256 ∧ Elixir.Pealist.Internal.Base64.«encode_sextet/1» (.integer n) = .ok (.integer c) := by
    by_cases h26 : n < 26
    · exact ⟨65 + n, by omega, by
        simp [Elixir.Pealist.Internal.Base64.«encode_sextet/1», show (n : Int) < 26 by omega]⟩
    · by_cases h52 : n < 52
      · exact ⟨71 + n, by omega, by
          simp [Elixir.Pealist.Internal.Base64.«encode_sextet/1»,
            show ¬ (n : Int) < 26 by omega, show 26 ≤ (n : Int) by omega, show (n : Int) < 52 by omega]⟩
      · by_cases h62 : n < 62
        · exact ⟨n - 4, by omega, by
            have hsub : ((n - 4 : Nat) : Int) = (n : Int) - 4 := by omega
            simp [Elixir.Pealist.Internal.Base64.«encode_sextet/1»,
              show ¬ (n : Int) < 26 by omega, show ¬ (n : Int) < 52 by omega,
              show 52 ≤ (n : Int) by omega, show (n : Int) < 62 by omega, hsub]⟩
        · have hc : n = 62 ∨ n = 63 := by omega
          rcases hc with rfl | rfl
          · exact ⟨43, by decide, by simp [Elixir.Pealist.Internal.Base64.«encode_sextet/1»]⟩
          · exact ⟨47, by decide, by simp [Elixir.Pealist.Internal.Base64.«encode_sextet/1»]⟩
  have binSegAligned (xs : List Bool) (h : xs.length % 8 = 0) :
      binarySegment (ofBits xs) (.atom "all") 8 = .ok (ofBits xs) := by
    simp only [binarySegment, ofBits, pack_bitSize]
    simp [h]
  have tailAligned (xs : List Bool) (h : xs.length % 8 = 0) :
      matchTail (ofBits xs) (.atom "all") 8 = true := by
    simp only [matchTail, ofBits, pack_bitSize]
    simp [h]
  have intSeg8 (c : Nat) :
      integerSegment (.integer c) (.integer 8) 1 false = .ok (ofBits (integerBits c 8 false)) := by
    simp [integerSegment]
  have matchShort6 (xs : List Bool) (h : xs.length < 6) :
      matchInteger (ofBits xs) (.integer 6) 1 false false = none := by
    simp only [matchInteger, ofBits]
    simp [show ¬ 6 ≤ xs.length by omega]
  have matchTake6 (xs : List Bool) (h : 6 ≤ xs.length) :
      matchInteger (ofBits xs) (.integer 6) 1 false false =
        some (.integer (decodeInteger (xs.take 6) false), ofBits (xs.drop 6)) :=
    matchInteger_take xs 6 h
  have matchTake4 (xs : List Bool) (h : 4 ≤ xs.length) :
      matchInteger (ofBits xs) (.integer 4) 1 false false =
        some (.integer (decodeInteger (xs.take 4) false), ofBits (xs.drop 4)) :=
    matchInteger_take xs 4 h
  have matchTake2 (xs : List Bool) (h : 2 ≤ xs.length) :
      matchInteger (ofBits xs) (.integer 2) 1 false false =
        some (.integer (decodeInteger (xs.take 2) false), ofBits (xs.drop 2)) :=
    matchInteger_take xs 2 h
  have encodeMod4 : ∀ (bits : List Bool), bits.length % 8 = 0 →
      ∀ (acc : List Bool), acc.length % 32 = 0 →
      ∃ out : List Bool, out.length % 32 = 0 ∧
        Elixir.Pealist.Internal.Base64.«encode_loop/2» (ofBits bits) (ofBits acc) = .ok (ofBits out) := by
    intro bits
    induction hlen : bits.length using Nat.strongRecOn generalizing bits with
    | ind sz ih =>
      intro haligned acc hacc
      have hbinAcc := binSegAligned acc (by omega)
      by_cases h24 : 24 ≤ bits.length
      · have hm0 := matchTake6 bits (by omega)
        have hm1 := matchTake6 (bits.drop 6) (by simp; omega)
        have hm2 := matchTake6 ((bits.drop 6).drop 6) (by simp; omega)
        have hm3 := matchTake6 (((bits.drop 6).drop 6).drop 6) (by simp; omega)
        have hrestLen : ((((bits.drop 6).drop 6).drop 6).drop 6).length = bits.length - 24 := by simp
        have htail := tailAligned ((((bits.drop 6).drop 6).drop 6).drop 6) (by omega)
        have hlt0 : decodeInteger (bits.take 6) false < 64 := by
          have h := decodeInteger_lt (bits.take 6)
          rw [List.length_take_of_le (by omega)] at h; omega
        have hlt1 : decodeInteger ((bits.drop 6).take 6) false < 64 := by
          have h := decodeInteger_lt ((bits.drop 6).take 6)
          rw [List.length_take_of_le (by simp; omega)] at h; omega
        have hlt2 : decodeInteger (((bits.drop 6).drop 6).take 6) false < 64 := by
          have h := decodeInteger_lt (((bits.drop 6).drop 6).take 6)
          rw [List.length_take_of_le (by simp; omega)] at h; omega
        have hlt3 : decodeInteger ((((bits.drop 6).drop 6).drop 6).take 6) false < 64 := by
          have h := decodeInteger_lt ((((bits.drop 6).drop 6).drop 6).take 6)
          rw [List.length_take_of_le (by simp; omega)] at h; omega
        obtain ⟨c0, _, hc0⟩ := sextetOk _ hlt0
        obtain ⟨c1, _, hc1⟩ := sextetOk _ hlt1
        obtain ⟨c2, _, hc2⟩ := sextetOk _ hlt2
        obtain ⟨c3, _, hc3⟩ := sextetOk _ hlt3
        let nextAcc := acc ++ (integerBits c0 8 false ++ (integerBits c1 8 false ++ (integerBits c2 8 false ++ integerBits c3 8 false)))
        have hnextAcc : nextAcc.length % 32 = 0 := by
          simp only [nextAcc, List.length_append, integerBits_length]; omega
        obtain ⟨out, houtMod, houtEq⟩ :=
          ih ((((bits.drop 6).drop 6).drop 6).drop 6).length (by omega) _ rfl (by omega) nextAcc hnextAcc
        refine ⟨out, houtMod, ?_⟩
        conv => lhs; unfold Elixir.Pealist.Internal.Base64.«encode_loop/2»
        simp only [hm0, hm1, hm2, hm3, extract_some, htail, hc0, hc1, hc2, hc3,
          hbinAcc, intSeg8, append_bits, Except.bind, Lynx.Except.ok_bind]
        exact houtEq
      · have hcases : bits.length = 0 ∨ bits.length = 8 ∨ bits.length = 16 := by omega
        rcases hcases with h0 | h8 | h16
        · have hnil : bits = [] := List.eq_nil_of_length_eq_zero h0
          subst hnil
          refine ⟨acc, hacc, ?_⟩
          have hshort0 := matchShort6 [] (by decide)
          conv => lhs; unfold Elixir.Pealist.Internal.Base64.«encode_loop/2»
          simp only [hshort0, extract_none, matchEnd_bits]
          rfl
        · have hm0 := matchTake6 bits (by omega)
          have hm1 := matchTake2 (bits.drop 6) (by simp; omega)
          have hshort6 := matchShort6 (bits.drop 6) (by simp; omega)
          have hnil : (bits.drop 6).drop 2 = [] :=
            List.eq_nil_of_length_eq_zero (by simp; omega)
          have hend : matchEnd (ofBits ((bits.drop 6).drop 2)) = true := by
            rw [hnil]; exact matchEnd_bits []
          have hlt0 : decodeInteger (bits.take 6) false < 64 := by
            have h := decodeInteger_lt (bits.take 6)
            rw [List.length_take_of_le (by omega)] at h; omega
          have hlt1 : decodeInteger ((bits.drop 6).take 2) false < 4 := by
            have h := decodeInteger_lt ((bits.drop 6).take 2)
            rw [List.length_take_of_le (by simp; omega)] at h; omega
          obtain ⟨c0, _, hc0⟩ := sextetOk _ hlt0
          obtain ⟨c1, _, hc1⟩ := sextetOk (decodeInteger ((bits.drop 6).take 2) false * 16) (by omega)
          have hmul : Erlang.erlang.«*/2» (.integer (decodeInteger ((bits.drop 6).take 2) false)) (.integer 16) =
              .ok (.integer ((decodeInteger ((bits.drop 6).take 2) false * 16 : Nat) : Int)) := by
            simp
          refine ⟨acc ++ (integerBits c0 8 false ++ (integerBits c1 8 false ++ (integerBits 61 8 false ++ integerBits 61 8 false))),
            by simp only [List.length_append, integerBits_length]; omega, ?_⟩
          conv => lhs; unfold Elixir.Pealist.Internal.Base64.«encode_loop/2»
          simp only [hm0, hshort6, hm1, extract_some, extract_none, hend,
            hmul, hc0, hc1, hbinAcc, intSeg8, append_bits, Except.bind, Lynx.Except.ok_bind,
            show integerSegment (.integer 61) (.integer 8) 1 false = .ok (ofBits (integerBits 61 8 false)) by simp [integerSegment]]
        · have hm0 := matchTake6 bits (by omega)
          have hm1 := matchTake6 (bits.drop 6) (by simp; omega)
          have hm2 := matchTake4 ((bits.drop 6).drop 6) (by simp; omega)
          have hshort6 := matchShort6 ((bits.drop 6).drop 6) (by simp; omega)
          have hnil : ((bits.drop 6).drop 6).drop 4 = [] :=
            List.eq_nil_of_length_eq_zero (by simp; omega)
          have hend : matchEnd (ofBits (((bits.drop 6).drop 6).drop 4)) = true := by
            rw [hnil]; exact matchEnd_bits []
          have hlt0 : decodeInteger (bits.take 6) false < 64 := by
            have h := decodeInteger_lt (bits.take 6)
            rw [List.length_take_of_le (by omega)] at h; omega
          have hlt1 : decodeInteger ((bits.drop 6).take 6) false < 64 := by
            have h := decodeInteger_lt ((bits.drop 6).take 6)
            rw [List.length_take_of_le (by simp; omega)] at h; omega
          have hlt2 : decodeInteger (((bits.drop 6).drop 6).take 4) false < 16 := by
            have h := decodeInteger_lt (((bits.drop 6).drop 6).take 4)
            rw [List.length_take_of_le (by simp; omega)] at h; omega
          obtain ⟨c0, _, hc0⟩ := sextetOk _ hlt0
          obtain ⟨c1, _, hc1⟩ := sextetOk _ hlt1
          obtain ⟨c2, _, hc2⟩ := sextetOk (decodeInteger (((bits.drop 6).drop 6).take 4) false * 4) (by omega)
          have hmul : Erlang.erlang.«*/2» (.integer (decodeInteger (((bits.drop 6).drop 6).take 4) false)) (.integer 4) =
              .ok (.integer ((decodeInteger (((bits.drop 6).drop 6).take 4) false * 4 : Nat) : Int)) := by
            simp
          refine ⟨acc ++ (integerBits c0 8 false ++ (integerBits c1 8 false ++ (integerBits c2 8 false ++ integerBits 61 8 false))),
            by simp only [List.length_append, integerBits_length]; omega, ?_⟩
          conv => lhs; unfold Elixir.Pealist.Internal.Base64.«encode_loop/2»
          simp only [hm0, hm1, hshort6, hm2, extract_some, extract_none, hend,
            hmul, hc0, hc1, hc2, hbinAcc, intSeg8, append_bits, Except.bind, Lynx.Except.ok_bind,
            show integerSegment (.integer 61) (.integer 8) 1 false = .ok (ofBits (integerBits 61 8 false)) by simp [integerSegment]]
  have hrep : Lynx.Term.bitstring bs 0 valid = ofBits (toBits bs 0) :=
    (ofBits_toBits_aligned bs).symm
  have hlen : (toBits bs 0).length % 8 = 0 := by rw [toBits_length_aligned]; omega
  obtain ⟨out, houtMod, houtEq⟩ := encodeMod4 (toBits bs 0) hlen [] (by decide)
  have hsz : Erlang.erlang.«byte_size/1» (ofBits out) = .ok (.integer (out.length / 8 : Nat)) := by
    simp only [Erlang.erlang.«byte_size/1», ofBits, pack_size]
    congr 2; omega
  have hrem : ((out.length : Int) / 8).tmod 4 = 0 := by
    rw [Int.tmod_eq_emod_of_nonneg (by omega)]; omega
  have hencode : Elixir.Pealist.Internal.Base64.«encode/1» (Lynx.Term.bitstring bs 0 valid) =
      .ok (ofBits out) := by
    simp only [Elixir.Pealist.Internal.Base64.«encode/1»]
    rw [hrep]
    exact houtEq
  simp [«base64_length_mod_4:ensures/1», hencode, hsz, Erlang.erlang.«rem/2», hrem,
    Erlang.erlang.«=:=/2»]

end Elixir.Pealist.Base64LawsTest
