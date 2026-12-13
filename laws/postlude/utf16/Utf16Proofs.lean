module

public import Elixir.Pealist.Internal.Utf16
public import Elixir.Pealist.Utf16LawsTest

@[expose] public section

set_option maxHeartbeats 1000000

namespace Elixir.Pealist.Utf16LawsTest

open Lynx.Term.Bitstring

/-- Byte-aligned bit lists pass Erlang's `::binary` segment construction. -/
theorem binSegAligned (xs : List Bool) (h : xs.length % 8 = 0) :
    binarySegment (ofBits xs) (.atom "all") 8 = .ok (ofBits xs) := by
  simp only [binarySegment, ofBits, pack_bitSize]
  simp [h]

/-- Byte-aligned bit lists pass Erlang's `::binary` tail match. -/
theorem tailAligned (xs : List Bool) (h : xs.length % 8 = 0) :
    matchTail (ofBits xs) (.atom "all") 8 = true := by
  simp only [matchTail, ofBits, pack_bitSize]
  simp [h]

/-- `encode_code_point_be` on a valid scalar produces a non-empty, byte-aligned binary. -/
theorem encode_code_point_be_aligned (n : Int)
    (hscalar : (0 ≤ n ∧ n ≤ 55295) ∨ (57344 ≤ n ∧ n ≤ 1114111)) :
    ∃ bits : List Bool,
      bits.length % 8 = 0 ∧ bits.length ≥ 16 ∧
      Elixir.Pealist.Internal.Utf16.«encode_code_point_be/1» (.integer n) = .ok (ofBits bits) := by
  by_cases hbmp : n < 65536
  · have hlo : 0 ≤ n := by omega
    refine ⟨integerBits n 16 false, by simp [integerBits_length], by simp [integerBits_length], ?_⟩
    simp [Elixir.Pealist.Internal.Utf16.«encode_code_point_be/1», hlo, hbmp, integerSegment]
  · have hge : 65536 ≤ n := by omega
    have hle : n ≤ 1114111 := by omega
    let hi : Int := 55296 + (n - 65536).tdiv 1024
    let lo : Int := 56320 + (n - 65536).tmod 1024
    refine ⟨integerBits hi 16 false ++ integerBits lo 16 false,
      by simp [List.length_append, integerBits_length],
      by simp [List.length_append, integerBits_length], ?_⟩
    simp [Elixir.Pealist.Internal.Utf16.«encode_code_point_be/1», hbmp, hge, hle,
      Erlang.erlang.«div/2», Erlang.erlang.«rem/2», integerSegment, Except.bind, append_bits, hi, lo]

/-- Single Unicode scalar UTF-16BE round-trip (BMP + surrogate pairs, arbitrary trailing binary). -/
theorem scalar_roundtrip (cp rest : Lynx.Term)
    (requires : «unicode_scalar_roundtrip:requires/2» cp rest = .ok Lynx.Term.true) :
    «unicode_scalar_roundtrip:ensures/2» cp rest = .ok Lynx.Term.true := by
  cases cp <;> simp [«unicode_scalar_roundtrip:requires/2»,
    Elixir.Pealist.Internal.Utf16.«valid_scalar?/1»] at requires
  rename_i n
  cases rest <;> simp [Erlang.erlang.«is_binary/1»] at requires
  rename_i bs lastBits valid
  have hscalar_and_bin : ((0 ≤ n ∧ n ≤ 55295) ∨ (57344 ≤ n ∧ n ≤ 1114111)) ∧
      Erlang.erlang.«is_binary/1» (Lynx.Term.bitstring bs lastBits valid) = Except.ok (Lynx.Term.atom "true") := by
    by_cases h0 : 0 ≤ n <;> by_cases h1 : n ≤ 55295 <;>
      by_cases h2 : 57344 ≤ n <;> by_cases h3 : n ≤ 1114111 <;>
      simp [h0, h1, h2, h3] at requires <;>
      exact ⟨by omega, by simpa [Erlang.erlang.«is_binary/1»] using requires⟩
  rcases hscalar_and_bin with ⟨hscalar, hbin⟩
  simp only [Erlang.erlang.«is_binary/1»] at hbin
  split at hbin <;> simp at hbin
  rename_i bs' valid' hEq
  cases hEq
  have hrep : Lynx.Term.bitstring bs 0 valid = ofBits (toBits bs 0) :=
    (ofBits_toBits_aligned bs).symm
  have hbinSeg : binarySegment (ofBits (toBits bs 0)) (.atom "all") 8 = .ok (ofBits (toBits bs 0)) := by
    rw [← hrep]; exact binarySegment_aligned bs
  have htail : matchTail (ofBits (toBits bs 0)) (.atom "all") 8 = true := by
    rw [← hrep]
    simp only [matchTail, bitSize]
    split
    · split <;> simp
    · omega
  by_cases hbmp : n < 65536
  · have hlo : 0 ≤ n := by omega
    let p : Nat := n.toNat
    have hp : (p : Int) = n := by dsimp [p]; omega
    have hpLt : p < 2 ^ 16 := by omega
    have henc : Elixir.Pealist.Internal.Utf16.«encode_code_point_be/1» (.integer n) =
        .ok (ofBits (integerBits p 16 false)) := by
      simp [Elixir.Pealist.Internal.Utf16.«encode_code_point_be/1», hlo, hbmp, integerSegment, hp]
    have hbinEnc := binSegAligned (integerBits p 16 false) (by simp [integerBits_length])
    have hm16 : matchInteger (ofBits (integerBits p 16 false ++ toBits bs 0)) (.integer 16) 1 false false =
        some (.integer n, ofBits (toBits bs 0)) := by
      have h := matchInteger_prefix (integerBits p 16 false) (toBits bs 0)
      rw [integerBits_length, decodeInteger_integerBits, Nat.mod_eq_of_lt hpLt] at h
      simpa [hp] using h
    rw [hrep]
    simp only [«unicode_scalar_roundtrip:ensures/2», henc, hbinEnc, hbinSeg, append_bits,
      Except.bind, Lynx.Except.ok_bind, Elixir.Pealist.Internal.Utf16.«decode_code_point_be/1»,
      hm16, extract_some, htail, pure, Except.pure]
    rcases hscalar with ⟨_, hle55⟩ | ⟨hge57, _⟩
    · rcases hm2 : matchInteger (ofBits (toBits bs 0)) (.integer 16) 1 false false with _ | ⟨v2, r2⟩
      · simp [show ¬ 55296 ≤ n by omega, show ¬ 56320 ≤ n by omega, Erlang.erlang.«=:=/2»]
      · cases hmt : matchTail r2 (.atom "all") 8 <;>
          simp [hmt, show ¬ 55296 ≤ n by omega, show ¬ 56320 ≤ n by omega, Erlang.erlang.«=:=/2»]
    · rcases hm2 : matchInteger (ofBits (toBits bs 0)) (.integer 16) 1 false false with _ | ⟨v2, r2⟩
      · simp [show 55296 ≤ n by omega, show ¬ n ≤ 56319 by omega,
          show 56320 ≤ n by omega, show ¬ n ≤ 57343 by omega, Erlang.erlang.«=:=/2»]
      · cases hmt : matchTail r2 (.atom "all") 8 <;>
          simp [hmt, show 55296 ≤ n by omega, show ¬ n ≤ 56319 by omega,
            show 56320 ≤ n by omega, show ¬ n ≤ 57343 by omega, Erlang.erlang.«=:=/2»]
  · have hge : 65536 ≤ n := by omega
    have hle : n ≤ 1114111 := by omega
    let u : Nat := (n - 65536).toNat
    let hi : Nat := 55296 + u / 1024
    let lo : Nat := 56320 + u % 1024
    have hu : (u : Int) = n - 65536 := by dsimp [u]; omega
    have hhi : (hi : Int) = 55296 + (n - 65536).tdiv 1024 := by
      dsimp [hi]; rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
    have hlo : (lo : Int) = 56320 + (n - 65536).tmod 1024 := by
      dsimp [lo]; rw [Int.tmod_eq_emod_of_nonneg (by omega)]; omega
    have hhiBound : hi < 2 ^ 16 := by dsimp [hi, u]; omega
    have hloBound : lo < 2 ^ 16 := by dsimp [lo, u]; omega
    have hhiRange : 55296 ≤ (hi : Int) ∧ (hi : Int) ≤ 56319 := by dsimp [hi, u]; omega
    have hloRange : 56320 ≤ (lo : Int) ∧ (lo : Int) ≤ 57343 := by dsimp [lo, u]; omega
    have hrecon : 65536 + ((hi : Int) - 55296) * 1024 + ((lo : Int) - 56320) = n := by
      dsimp [hi, lo, u]; omega
    have henc : Elixir.Pealist.Internal.Utf16.«encode_code_point_be/1» (.integer n) =
        .ok (ofBits (integerBits hi 16 false ++ integerBits lo 16 false)) := by
      simp [Elixir.Pealist.Internal.Utf16.«encode_code_point_be/1», hbmp, hge, hle,
        Erlang.erlang.«div/2», Erlang.erlang.«rem/2», integerSegment, Except.bind,
        append_bits, ← hhi, ← hlo]
    have hbinEnc := binSegAligned (integerBits hi 16 false ++ integerBits lo 16 false)
      (by simp [List.length_append, integerBits_length])
    have hmHi : matchInteger (ofBits (integerBits hi 16 false ++ (integerBits lo 16 false ++ toBits bs 0)))
        (.integer 16) 1 false false =
        some (.integer hi, ofBits (integerBits lo 16 false ++ toBits bs 0)) := by
      have h := matchInteger_prefix (integerBits hi 16 false) (integerBits lo 16 false ++ toBits bs 0)
      rw [integerBits_length, decodeInteger_integerBits, Nat.mod_eq_of_lt hhiBound] at h
      exact h
    have hmLo : matchInteger (ofBits (integerBits lo 16 false ++ toBits bs 0)) (.integer 16) 1 false false =
        some (.integer lo, ofBits (toBits bs 0)) := by
      have h := matchInteger_prefix (integerBits lo 16 false) (toBits bs 0)
      rw [integerBits_length, decodeInteger_integerBits, Nat.mod_eq_of_lt hloBound] at h
      exact h
    rw [hrep]
    simp only [«unicode_scalar_roundtrip:ensures/2», henc, hbinEnc, hbinSeg, append_bits,
      List.append_assoc, Except.bind, Lynx.Except.ok_bind,
      Elixir.Pealist.Internal.Utf16.«decode_code_point_be/1»,
      hmHi, hmLo, extract_some, htail,
      Erlang.erlang.«-/2_integers», Erlang.erlang.«*/2_integers», Erlang.erlang.«+/2_integers»,
      hrecon, pure, Except.pure, Erlang.erlang.«=:=/2»]
    simp [hhiRange.1, hhiRange.2, hloRange.1, hloRange.2]

/-- Matching a UTF-8 code point and re-encoding it recovers the exact original bytes. -/
theorem matchUtf8_reconstruct {bits : List Bool} {cp : Lynx.Term} {rest : Lynx.Term}
    (haligned : bits.length % 8 = 0)
    (hm : matchUtf8 (ofBits bits) = some (cp, rest)) :
    ∃ (n : Nat) (restBits : List Bool),
      cp = .integer n ∧
      rest = ofBits restBits ∧
      restBits.length % 8 = 0 ∧
      restBits.length < bits.length ∧
      (n ≤ 55295 ∨ (57344 ≤ n ∧ n ≤ 1114111)) ∧
      (do
        let seg ← utf8Segment (.integer n)
        let tail ← binarySegment (ofBits restBits) (.atom "all") 8
        append seg tail) = .ok (ofBits bits) := by
  have byteBits (k : Nat) (hk : (k + 1) * 8 ≤ bits.length) :
      integerBits (Int.ofNat (decodeInteger ((bits.drop (k * 8)).take 8) false)) 8 false =
        (bits.drop (k * 8)).take 8 := by
    have hlen : ((bits.drop (k * 8)).take 8).length = 8 := by
      rw [List.length_take_of_le (by simp; omega)]
    have h := integerBits_decodeInteger ((bits.drop (k * 8)).take 8)
    rw [hlen] at h
    exact h
  have take_split (a b : Nat) (xs : List Bool) :
      xs.take a ++ (xs.drop a).take b = xs.take (a + b) := by
    rw [← List.take_append_drop a (xs.take (a + b))]
    congr 1
    · rw [List.take_take, Nat.min_eq_left (by omega)]
    · rw [List.drop_take, show a + b - a = b by omega]
  unfold matchUtf8 at hm
  simp only [ofBits, pack_toBits] at hm
  let byte : Nat → Nat := fun i => decodeInteger ((bits.drop (i * 8)).take 8) false
  let b0 : Nat := byte 0
  have hb0_lt : b0 < 256 := by
    have h := decodeInteger_lt ((bits.drop 0).take 8)
    have hle : ((bits.drop 0).take 8).length ≤ 8 := List.length_take_le _ _
    have hpow : 2 ^ ((bits.drop 0).take 8).length ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) hle
    dsimp [b0, byte]
    omega
  by_cases h1 : b0 < 0x80
  · simp only [show decodeInteger ((bits.drop (0 * 8)).take 8) false = b0 from rfl,
      h1, ↓reduceIte, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at hm
    obtain ⟨⟨-, hlen, -, -, hmax, hsc⟩, rfl, rfl⟩ := hm
    have htail := binSegAligned (bits.drop 8) (by simp; omega)
    have hseg : utf8Segment (.integer b0) = .ok (ofBits (integerBits (Int.ofNat b0) 8 false)) := by
      simp [utf8Segment, h1, show (b0 : Int) ≤ 0x10ffff by omega, show (b0 : Int) < 0xd800 by omega]
    refine ⟨b0, bits.drop 8, rfl, rfl, by simp; omega, by simp; omega, Or.inl (by omega), ?_⟩
    simp only [hseg, htail, Lynx.Except.ok_bind, append_bits]
    have hbb := byteBits 0 (by omega)
    simp only [Nat.zero_mul, List.drop_zero] at hbb
    rw [show integerBits (Int.ofNat b0) 8 false = bits.take 8 from hbb, List.take_append_drop]
  · by_cases h2 : 0xc2 ≤ b0 ∧ b0 ≤ 0xdf
    · simp only [show decodeInteger ((bits.drop (0 * 8)).take 8) false = b0 from rfl,
        h1, h2, and_self, ↓reduceIte, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at hm
      obtain ⟨⟨-, hlen, hcont, hmin, hmax, hsc⟩, rfl, rfl⟩ := hm
      have hrange1 : List.range 1 = [0] := rfl
      simp only [show (2 : Nat) - 1 = 1 by decide, show (2 : Nat) = 1 ↔ False by decide,
        show (7 : Nat) - 2 = 5 by decide, show (2 : Nat) ^ 5 = 32 by decide, ↓reduceIte, hrange1,
        List.foldl_cons, List.foldl_nil, List.all_cons, List.all_nil,
        Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hcont hmin hmax hsc ⊢
      let b1 := byte 1
      let v := b0 % 32 * 64 + b1 % 64
      have hv_lt : v < 0x800 := by dsimp [v]; omega
      have hv_ge : 0x80 ≤ v := by dsimp [v]; omega
      have hb0_eq : 0xc0 + v / 64 = b0 := by dsimp [v]; omega
      have hb1_eq : 0x80 + v % 64 = b1 := by dsimp [v, b1, byte] at hcont ⊢; omega
      have htail := binSegAligned (bits.drop 16) (by simp; omega)
      have hseg : utf8Segment (.integer v) =
          .ok (ofBits (integerBits (Int.ofNat b0) 8 false ++ integerBits (Int.ofNat b1) 8 false)) := by
        simp [utf8Segment, show ¬ v < 0x80 by omega, hv_lt,
          show (v : Int) ≤ 0x10ffff by omega, show (v : Int) < 0xd800 by omega, hb0_eq, hb1_eq]
      refine ⟨v, bits.drop 16, rfl, rfl, by simp; omega, by simp; omega, Or.inl (by omega), ?_⟩
      simp only [hseg, htail, Lynx.Except.ok_bind, append_bits]
      have hbb0 := byteBits 0 (by omega)
      have hbb1 := byteBits 1 (by omega)
      simp only [Nat.zero_mul, List.drop_zero, Nat.one_mul] at hbb0 hbb1
      rw [show integerBits (Int.ofNat b0) 8 false = bits.take 8 from hbb0,
        show integerBits (Int.ofNat b1) 8 false = (bits.drop 8).take 8 from hbb1,
        take_split 8 8 bits, List.take_append_drop]
    · by_cases h3 : 0xe0 ≤ b0 ∧ b0 ≤ 0xef
      · simp only [show decodeInteger ((bits.drop (0 * 8)).take 8) false = b0 from rfl,
          h1, h2, h3, and_self, ↓reduceIte, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at hm
        obtain ⟨⟨-, hlen, hcont, hmin, hmax, hsc⟩, rfl, rfl⟩ := hm
        have hrange2 : List.range 2 = [0, 1] := rfl
        simp only [show (3 : Nat) - 1 = 2 by decide, show (3 : Nat) = 1 ↔ False by decide,
          show (3 : Nat) = 2 ↔ False by decide,
          show (7 : Nat) - 3 = 4 by decide, show (2 : Nat) ^ 4 = 16 by decide, ↓reduceIte,
          hrange2, List.foldl_cons, List.foldl_nil, List.all_cons, List.all_nil,
          Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hcont hmin hmax hsc ⊢
        let b1 := byte 1
        let b2 := byte 2
        let v := (b0 % 16 * 64 + b1 % 64) * 64 + b2 % 64
        have hv_lt : v < 0x10000 := by dsimp [v]; omega
        have hv_ge : 0x800 ≤ v := by dsimp [v, b1, b2, byte] at hmin ⊢; omega
        have hb0_eq : 0xe0 + v / 4096 = b0 := by dsimp [v]; omega
        have hb1_eq : 0x80 + v / 64 % 64 = b1 := by dsimp [v, b1, byte] at hcont ⊢; omega
        have hb2_eq : 0x80 + v % 64 = b2 := by dsimp [v, b2, byte] at hcont ⊢; omega
        have hsc' : v < 0xd800 ∨ 0xdfff < v := by dsimp [v, b1, b2, byte] at hsc ⊢; exact hsc
        have htail := binSegAligned (bits.drop 24) (by simp; omega)
        have hseg : utf8Segment (.integer v) =
            .ok (ofBits (integerBits (Int.ofNat b0) 8 false ++
              integerBits (Int.ofNat b1) 8 false ++ integerBits (Int.ofNat b2) 8 false)) := by
          simp [utf8Segment, show ¬ v < 0x80 by omega, show ¬ v < 0x800 by omega, hv_lt,
            show (v : Int) ≤ 0x10ffff by omega,
            show (v : Int) < 0xd800 ∨ 0xdfff < (v : Int) by omega,
            hb0_eq, hb1_eq, hb2_eq, List.append_assoc]
        refine ⟨v, bits.drop 24, rfl, rfl, by simp; omega, by simp; omega, by omega, ?_⟩
        simp only [hseg, htail, Lynx.Except.ok_bind, append_bits]
        have hbb0 := byteBits 0 (by omega)
        have hbb1 := byteBits 1 (by omega)
        have hbb2 := byteBits 2 (by omega)
        simp only [Nat.zero_mul, List.drop_zero, Nat.one_mul] at hbb0 hbb1 hbb2
        rw [show integerBits (Int.ofNat b0) 8 false = bits.take 8 from hbb0,
          show integerBits (Int.ofNat b1) 8 false = (bits.drop 8).take 8 from hbb1,
          show integerBits (Int.ofNat b2) 8 false = (bits.drop 16).take 8 from hbb2,
          take_split 8 8 bits, take_split 16 8 bits, List.take_append_drop]
      · by_cases h4 : 0xf0 ≤ b0 ∧ b0 ≤ 0xf4
        · simp only [show decodeInteger ((bits.drop (0 * 8)).take 8) false = b0 from rfl,
            h1, h2, h3, h4, and_self, ↓reduceIte, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at hm
          obtain ⟨⟨-, hlen, hcont, hmin, hmax, hsc⟩, rfl, rfl⟩ := hm
          have hrange3 : List.range 3 = [0, 1, 2] := rfl
          simp only [show (4 : Nat) - 1 = 3 by decide, show (4 : Nat) = 1 ↔ False by decide,
            show (4 : Nat) = 2 ↔ False by decide, show (4 : Nat) = 3 ↔ False by decide,
            show (2 : Nat) ^ 3 = 8 by decide, ↓reduceIte,
            hrange3, List.foldl_cons, List.foldl_nil, List.all_cons, List.all_nil,
            Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hcont hmin hmax hsc ⊢
          let b1 := byte 1
          let b2 := byte 2
          let b3 := byte 3
          let v := ((b0 % 8 * 64 + b1 % 64) * 64 + b2 % 64) * 64 + b3 % 64
          have hv_ge : 0x10000 ≤ v := by dsimp [v, b1, b2, b3, byte] at hmin ⊢; omega
          have hv_le : v ≤ 0x10ffff := by dsimp [v, b1, b2, b3, byte] at hmax ⊢; omega
          have hb0_eq : 0xf0 + v / 262144 = b0 := by dsimp [v]; omega
          have hb1_eq : 0x80 + v / 4096 % 64 = b1 := by dsimp [v, b1, byte] at hcont ⊢; omega
          have hb2_eq : 0x80 + v / 64 % 64 = b2 := by dsimp [v, b2, byte] at hcont ⊢; omega
          have hb3_eq : 0x80 + v % 64 = b3 := by dsimp [v, b3, byte] at hcont ⊢; omega
          have htail := binSegAligned (bits.drop 32) (by simp; omega)
          have hseg : utf8Segment (.integer v) =
              .ok (ofBits (integerBits (Int.ofNat b0) 8 false ++
                integerBits (Int.ofNat b1) 8 false ++
                integerBits (Int.ofNat b2) 8 false ++ integerBits (Int.ofNat b3) 8 false)) := by
            simp [utf8Segment, show ¬ v < 0x80 by omega, show ¬ v < 0x800 by omega,
              show ¬ v < 0x10000 by omega, show (v : Int) ≤ 0x10ffff by omega,
              show 0xdfff < (v : Int) by omega,
              hb0_eq, hb1_eq, hb2_eq, hb3_eq, List.append_assoc]
          refine ⟨v, bits.drop 32, rfl, rfl, by simp; omega, by simp; omega, Or.inr (by omega), ?_⟩
          simp only [hseg, htail, Lynx.Except.ok_bind, append_bits]
          have hbb0 := byteBits 0 (by omega)
          have hbb1 := byteBits 1 (by omega)
          have hbb2 := byteBits 2 (by omega)
          have hbb3 := byteBits 3 (by omega)
          simp only [Nat.zero_mul, List.drop_zero, Nat.one_mul] at hbb0 hbb1 hbb2 hbb3
          rw [show integerBits (Int.ofNat b0) 8 false = bits.take 8 from hbb0,
            show integerBits (Int.ofNat b1) 8 false = (bits.drop 8).take 8 from hbb1,
            show integerBits (Int.ofNat b2) 8 false = (bits.drop 16).take 8 from hbb2,
            show integerBits (Int.ofNat b3) 8 false = (bits.drop 24).take 8 from hbb3,
            take_split 8 8 bits, take_split 16 8 bits, take_split 24 8 bits, List.take_append_drop]
        · simp only [show decodeInteger ((bits.drop (0 * 8)).take 8) false = b0 from rfl,
            h1, h2, h3, h4, ↓reduceIte, ne_eq, not_true_eq_false, false_and] at hm
          contradiction

/-- Exact equality of a 3-tuple `{:ok, integer, bitstring}` from `compareExact = .eq`. -/
theorem compareExact_eq_tuple3 (res : Lynx.Term) (n : Int) (bs : List Bool)
    (h : Lynx.Term.compareExact (res.fuel (.tuple #[.atom "ok", .integer n, ofBits bs]))
      res (.tuple #[.atom "ok", .integer n, ofBits bs]) = .eq) :
    res = .tuple #[.atom "ok", .integer n, ofBits bs] := by
  cases res with
  | tuple arr =>
    rcases arr with ⟨xs⟩
    cases xs with
    | nil =>
      rw [Lynx.Term.compareExact_step] at h
      simp [Lynx.Term.Compare.compareStep] at h
    | cons a xs1 =>
      cases xs1 with
      | nil =>
        rw [Lynx.Term.compareExact_step] at h
        simp [Lynx.Term.Compare.compareStep] at h
      | cons b xs2 =>
        cases xs2 with
        | nil =>
          rw [Lynx.Term.compareExact_step] at h
          simp [Lynx.Term.Compare.compareStep] at h
        | cons c xs3 =>
          cases xs3 with
          | cons d xs4 =>
            rw [Lynx.Term.compareExact_step] at h
            simp [Lynx.Term.Compare.compareStep] at h
          | nil =>
            rw [Lynx.Term.compareExact_step] at h
            simp only [Lynx.Term.Compare.compareStep, Array.size, List.length_cons, List.length_nil,
              List.compareLex] at h
            have hsz : Ord.compare (3 : Nat) 3 = .eq := by decide
            rw [hsz] at h
            simp only [Ordering.then] at h
            cases ha' : Lynx.Term.compareExact (a.fuel (.atom "ok")) a (.atom "ok") <;> simp [ha'] at h
            cases hb' : Lynx.Term.compareExact (b.fuel (.integer n)) b (.integer n) <;> simp [hb'] at h
            cases hc' : Lynx.Term.compareExact (c.fuel (ofBits bs)) c (ofBits bs) <;> simp [hc'] at h
            have ha : a = .atom "ok" := by
              cases a <;> rw [Lynx.Term.compareExact_step] at ha' <;> simp [Lynx.Term.Compare.compareStep] at ha'
              exact congrArg Lynx.Term.atom ha'
            have hb : b = .integer n := by
              cases b <;> rw [Lynx.Term.compareExact_step] at hb' <;> simp [Lynx.Term.Compare.compareStep] at hb'
              exact congrArg Lynx.Term.integer hb'
            have hc : c = ofBits bs := by
              cases c with
              | bitstring cbytes clast cvalid =>
                rw [Lynx.Term.compareExact_step] at hc'
                simp [Lynx.Term.Compare.compareStep] at hc'
                have hbits : toBits cbytes clast = bs := by
                  have heq := Std.LawfulEqCmp.eq_of_compare hc'
                  simpa [ofBits, pack_toBits] using heq
                have hclast : clast = ⟨bs.length % 8, Nat.mod_lt _ (by decide)⟩ := by
                  apply Fin.ext
                  change clast.val = bs.length % 8
                  have hlen : (toBits cbytes clast).length = bs.length := congrArg List.length hbits
                  simp only [toBits, List.length_map, List.length_range, bitSize] at hlen
                  by_cases hemp : cbytes.size = 0
                  · have h0 := cvalid.1 hemp
                    simp [hemp] at hlen
                    subst h0; omega
                  · by_cases h0 : clast = 0
                    · simp [hemp, h0] at hlen
                      subst h0; omega
                    · simp [hemp, h0] at hlen
                      have hlt := clast.isLt
                      have hpos : 0 < clast.val := Nat.pos_of_ne_zero (fun hv => h0 (Fin.ext hv))
                      omega
                have hcbytes : cbytes = pack bs := by
                  rw [← hbits, pack_toBits_valid cvalid]
                simp only [ofBits]
                cases hclast
                cases hcbytes
                rfl
              | _ =>
                rw [Lynx.Term.compareExact_step] at hc'
                simp [Lynx.Term.Compare.compareStep, ofBits] at hc'
            subst ha hb hc
            rfl
  | _ =>
    rw [Lynx.Term.compareExact_step] at h
    simp [Lynx.Term.Compare.compareStep] at h

/-- Whole-string UTF-16BE round-trip, proved by strong induction on UTF-8 bit length
directly in terms of the single-scalar law `hscalar`. -/
theorem string_roundtrip
    (hscalar : ∀ cp rest : Lynx.Term, cp.Canonical → rest.Canonical →
      «unicode_scalar_roundtrip:requires/2» cp rest = .ok Lynx.Term.true →
      «unicode_scalar_roundtrip:ensures/2» cp rest = .ok Lynx.Term.true)
    (str : Lynx.Term)
    (requires : «utf16_string_roundtrip:requires/1» str = .ok Lynx.Term.true) :
    «utf16_string_roundtrip:ensures/1» str = .ok Lynx.Term.true := by
  have hvalid : Elixir.Pealist.Internal.Utf16.«valid_utf8?/1» str = .ok Lynx.Term.true := by
    simpa [«utf16_string_roundtrip:requires/1»] using requires
  have hbin : ∃ bs : List Bool, bs.length % 8 = 0 ∧ str = ofBits bs := by
    cases str with
    | bitstring bytes last valid =>
      by_cases h0 : last = 0
      · subst h0
        exact ⟨toBits bytes 0, by rw [toBits_length_aligned]; omega, (ofBits_toBits_aligned bytes).symm⟩
      · unfold Elixir.Pealist.Internal.Utf16.«valid_utf8?/1» at hvalid
        have hne : matchEnd (Lynx.Term.bitstring bytes last valid) = false := by
          simp only [matchEnd, bitSize]
          have : bytes.size ≠ 0 := fun hz => h0 (valid.1 hz)
          simp [this, h0]
        cases hm : matchUtf8 (Lynx.Term.bitstring bytes last valid) with
        | none => simp [hne, hm] at hvalid
        | some pair =>
          rcases pair with ⟨cp, rest⟩
          have hnt : matchTail rest (.atom "all") 8 = false := by
            unfold matchUtf8 at hm
            dsimp only at hm
            simp only [Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at hm
            obtain ⟨hcond, -, rfl⟩ := hm
            have hle : _ * 8 ≤ (toBits bytes last).length := hcond.2.1
            simp only [matchTail, ofBits, pack_bitSize]
            simp only [List.length_drop, toBits, List.length_map, List.length_range, bitSize] at hle ⊢
            have : bytes.size ≠ 0 := fun hz => h0 (valid.1 hz)
            have hlt : last.val < 8 := last.isLt
            have hpos : 0 < last.val := Nat.pos_of_ne_zero (fun hv => h0 (Fin.ext hv))
            simp [this, h0] at hle ⊢
            omega
          simp [hne, hm, hnt] at hvalid
    | _ =>
      unfold Elixir.Pealist.Internal.Utf16.«valid_utf8?/1» at hvalid
      simp [matchEnd, matchUtf8] at hvalid
  have loop : ∀ (bits : List Bool), bits.length % 8 = 0 →
      Elixir.Pealist.Internal.Utf16.«valid_utf8?/1» (ofBits bits) = .ok Lynx.Term.true →
      ∃ outBits : List Bool, outBits.length % 8 = 0 ∧
        Elixir.Pealist.Internal.Utf16.«encode_be_bytes/1» (ofBits bits) = .ok (ofBits outBits) ∧
        Elixir.Pealist.Internal.Utf16.«decode_be_bytes/1» (ofBits outBits) = .ok (.tuple #[.atom "ok", ofBits bits]) := by
    intro bits
    induction hlen : bits.length using Nat.strongRecOn generalizing bits with
    | ind sz ih =>
      intro haligned hv
      by_cases hempty : bits = []
      · subst hempty
        refine ⟨[], by decide, ?_, ?_⟩
        · unfold Elixir.Pealist.Internal.Utf16.«encode_be_bytes/1»
          simp [matchEnd_bits]
          rfl
        · unfold Elixir.Pealist.Internal.Utf16.«decode_be_bytes/1»
          rfl
      · have hne : matchEnd (ofBits bits) = false := by
          simp [matchEnd_bits, hempty]
        cases hm : matchUtf8 (ofBits bits) with
        | none =>
          unfold Elixir.Pealist.Internal.Utf16.«valid_utf8?/1» at hv
          simp [hne, hm] at hv
        | some pair =>
          rcases pair with ⟨cpTerm, restTerm⟩
          obtain ⟨n, restBits, rfl, rfl, hrestAligned, hrestLt, hscalarN, hreconstruct⟩ :=
            matchUtf8_reconstruct (by omega) hm
          have htailRest := tailAligned restBits hrestAligned
          have hvRest : Elixir.Pealist.Internal.Utf16.«valid_utf8?/1» (ofBits restBits) = .ok Lynx.Term.true := by
            unfold Elixir.Pealist.Internal.Utf16.«valid_utf8?/1» at hv
            simpa [hne, hm, htailRest] using hv
          obtain ⟨encRest, hencRestAligned, hencRestEq, hdecRestEq⟩ :=
            ih restBits.length (by omega) restBits rfl hrestAligned hvRest
          obtain ⟨encCp, hencCpAligned, hencCpLen, hencCpEq⟩ :=
            encode_code_point_be_aligned n (by omega)
          have hbinCp := binSegAligned encCp hencCpAligned
          have hbinRest := binSegAligned encRest hencRestAligned
          have hencStep : Elixir.Pealist.Internal.Utf16.«encode_be_bytes/1» (ofBits bits) =
              .ok (ofBits (encCp ++ encRest)) := by
            conv => lhs; unfold Elixir.Pealist.Internal.Utf16.«encode_be_bytes/1»
            simp only [hne, hm, extract_some, htailRest, hencCpEq, hencRestEq,
              hbinCp, hbinRest, append_bits, Except.bind, Lynx.Except.ok_bind]
          -- Apply the verified `unicode_scalar_roundtrip` law to peel `n` off the front.
          have hlawReq : «unicode_scalar_roundtrip:requires/2» (.integer n) (ofBits encRest) =
              .ok Lynx.Term.true := by
            have hbinTerm : Erlang.erlang.«is_binary/1» (ofBits encRest) = .ok Lynx.Term.true := by
              simp only [Erlang.erlang.«is_binary/1», ofBits]
              have hfin : (⟨encRest.length % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) = 0 :=
                Fin.ext hencRestAligned
              simp [hfin]
            rcases hscalarN with hle | ⟨hge, hle⟩
            · simp [«unicode_scalar_roundtrip:requires/2»,
                Elixir.Pealist.Internal.Utf16.«valid_scalar?/1»,
                show (n : Int) ≤ 55295 by omega, hbinTerm]
            · simp [«unicode_scalar_roundtrip:requires/2»,
                Elixir.Pealist.Internal.Utf16.«valid_scalar?/1»,
                show 57344 ≤ (n : Int) by omega, show (n : Int) ≤ 1114111 by omega,
                show ¬ (n : Int) ≤ 55295 by omega, hbinTerm]
          have hlaw := hscalar (.integer n) (ofBits encRest)
            (Lynx.Term.Canonical.integer _) (Lynx.Term.Canonical.bitstring _ _ _) hlawReq
          simp only [«unicode_scalar_roundtrip:ensures/2», hencCpEq, hbinCp, hbinRest, append_bits,
            Except.bind, Lynx.Except.ok_bind, Erlang.erlang.«=:=/2»] at hlaw
          have hdecHead : Elixir.Pealist.Internal.Utf16.«decode_code_point_be/1» (ofBits (encCp ++ encRest)) =
              .ok (.tuple #[.atom "ok", .integer n, ofBits encRest]) := by
            cases hd : Elixir.Pealist.Internal.Utf16.«decode_code_point_be/1» (ofBits (encCp ++ encRest)) with
            | error e => simp [hd] at hlaw
            | ok res =>
              simp only [hd, Lynx.Except.ok_bind] at hlaw
              have hcmp : Lynx.Term.compareExact (res.fuel (.tuple #[.atom "ok", .integer n, ofBits encRest]))
                  res (.tuple #[.atom "ok", .integer n, ofBits encRest]) = .eq := by
                split at hlaw
                · rename_i heqEx
                  exact (Lynx.Term.equalExact_iff _ _ _).mp heqEx
                · injection hlaw with hfalse
                  injection hfalse with hstr
                  exact absurd hstr (by decide)
              rw [compareExact_eq_tuple3 res n encRest hcmp]
          have hdecStep : Elixir.Pealist.Internal.Utf16.«decode_be_bytes/1» (ofBits (encCp ++ encRest)) =
              .ok (.tuple #[.atom "ok", ofBits bits]) := by
            have hpackEq : ∃ b bs, pack (encCp ++ encRest) = { data := { toList := b :: bs } } := by
              cases hba : pack (encCp ++ encRest) with
              | mk arr =>
                cases arr with
                | mk lst =>
                  cases lst with
                  | nil =>
                    have hsz : (pack (encCp ++ encRest)).size = 0 := by simp [hba, ByteArray.size]
                    rw [pack_size, List.length_append] at hsz
                    omega
                  | cons b bs => exact ⟨b, bs, rfl⟩
            obtain ⟨b, bs, hpack⟩ := hpackEq
            have hof : ofBits (encCp ++ encRest) =
                Lynx.Term.bitstring { data := { toList := b :: bs } }
                  ⟨(encCp ++ encRest).length % 8, Nat.mod_lt _ (by decide)⟩
                  (by rw [← hpack]; exact pack_valid _) := by
              simp only [ofBits, hpack]
            conv => lhs; unfold Elixir.Pealist.Internal.Utf16.«decode_be_bytes/1»
            rw [hof]
            dsimp only
            rw [← hof, hdecHead]
            simp only [Lynx.Except.ok_bind, hdecRestEq, pure, Except.pure]
            change (do
              let joined ← (do
                let seg ← utf8Segment (.integer n)
                let tail ← binarySegment (ofBits restBits) (.atom "all") 8
                append seg tail)
              Except.ok (Lynx.Term.tuple #[Lynx.Term.atom "ok", joined])) = _
            rw [hreconstruct]
            rfl
          exact ⟨encCp ++ encRest, by simp [List.length_append]; omega, hencStep, hdecStep⟩
  obtain ⟨bits, haligned, rfl⟩ := hbin
  obtain ⟨outBits, houtAligned, hencEq, hdecEq⟩ := loop bits haligned hvalid
  have hdecWrap : Elixir.Pealist.Internal.Utf16.«decode_be/2» (ofBits outBits) (.integer 0) =
      .ok (.tuple #[.atom "ok", ofBits bits]) := by
    have hfin : (⟨outBits.length % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) = 0 := Fin.ext houtAligned
    have hdecEq' : Elixir.Pealist.Internal.Utf16.«decode_be_bytes/1»
        (Lynx.Term.bitstring (pack outBits) 0 (by simp [← hfin]; exact pack_valid outBits)) =
        .ok (.tuple #[.atom "ok", ofBits bits]) := by
      simpa [ofBits, hfin] using hdecEq
    unfold Elixir.Pealist.Internal.Utf16.«decode_be/2»
    simp [ofBits, hfin, hdecEq']
  simp [«utf16_string_roundtrip:ensures/1», hencEq, hdecWrap, Erlang.erlang.«=:=/2»]

/-- ASCII fast-path decode is identity on all ASCII binaries. -/
theorem ascii_roundtrip_proof (bin : Lynx.Term)
    (requires : «ascii_roundtrip:requires/1» bin = .ok Lynx.Term.true) :
    «ascii_roundtrip:ensures/1» bin = .ok Lynx.Term.true := by
  cases bin <;> simp [«ascii_roundtrip:requires/1», Erlang.erlang.«is_binary/1»] at requires
  rename_i bs lastBits valid
  split at requires <;> simp at requires
  rename_i bs' valid' hEq
  cases hEq
  simp [«ascii_roundtrip:ensures/1», Elixir.Pealist.Internal.Utf16.«decode_ascii/2»,
    requires, Erlang.erlang.«=:=/2»]

end Elixir.Pealist.Utf16LawsTest
