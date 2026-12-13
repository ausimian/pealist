module

public import Elixir.Pealist.Internal.Bytes
public import Elixir.Pealist.BytesLawsTest

@[expose] public section

set_option maxHeartbeats 1000000

namespace Elixir.Pealist.BytesLawsTest

open Lynx.Term.Bitstring

theorem binSegAligned (xs : List Bool) (h : xs.length % 8 = 0) :
    binarySegment (ofBits xs) (.atom "all") 8 = .ok (ofBits xs) := by
  simp only [binarySegment, ofBits, pack_bitSize]
  simp [h]

theorem tailAligned (xs : List Bool) (h : xs.length % 8 = 0) :
    matchTail (ofBits xs) (.atom "all") 8 = true := by
  simp only [matchTail, ofBits, pack_bitSize]
  simp [h]

/-- Exact round-trip for Apple `bplist00` signed/unsigned integer encoding over `[-2^127, 2^127 - 1]`. -/
theorem bplist_int_roundtrip_proof (v : Lynx.Term)
    (requires : «bplist_int_roundtrip:requires/1» v = .ok Lynx.Term.true) :
    «bplist_int_roundtrip:ensures/1» v = .ok Lynx.Term.true := by
  cases v <;> simp [«bplist_int_roundtrip:requires/1», Erlang.erlang.«is_integer/1»] at requires
  rename_i n
  have hlo : -170141183460469231731687303715884105728 ≤ n := requires.1
  have hhi : n ≤ 170141183460469231731687303715884105727 := requires.2
  have packRoundtrip (exp width : Nat) (payload : Nat) (hexp : exp < 16) :
      matchInteger
        (ofBits (integerBits (16 + exp : Nat) 8 false ++ integerBits (payload : Nat) (width * 8) false))
        (.integer 4) 1 false false =
        some (.integer 1,
          ofBits (integerBits exp 4 false ++ integerBits (payload : Nat) (width * 8) false)) := by
    have hsplit : integerBits (16 + exp : Nat) 8 false =
        integerBits 1 4 false ++ integerBits exp 4 false := by
      have h1 : integerBits (16 + exp : Nat) 8 false =
          integerBits (((16 + exp : Nat) >>> 4 : Nat) : Int) 4 false ++ integerBits (16 + exp : Nat) 4 false :=
        integerBits_add (16 + exp : Nat) 4 4
      have hq : ((16 + exp) >>> 4 : Nat) = 1 := by
        rw [Nat.shiftRight_eq_div_pow]; omega
      have hr : integerBits (16 + exp : Nat) 4 false = integerBits exp 4 false := by
        have := integerBits_decodeInteger (integerBits (16 + exp : Nat) 4 false)
        have h2 := integerBits_decodeInteger (integerBits exp 4 false)
        simp only [integerBits_length, decodeInteger_integerBits] at this h2
        rw [← this, ← h2]
        congr 1; omega
      rw [h1, hq, hr]
      rfl
    rw [hsplit, List.append_assoc]
    have hm := matchInteger_prefix (integerBits 1 4 false) (integerBits exp 4 false ++ integerBits payload (width * 8) false)
    have hdec1 : decodeInteger (integerBits 1 4 false) false = 1 := by decide
    rw [integerBits_length, hdec1] at hm
    exact hm
  have payloadDecode (bits : Nat) (payload : Nat) (hbound : payload < 2 ^ bits) :
      matchInteger (ofBits (integerBits payload bits false)) (.integer bits) 1 false false =
        some (.integer payload, ofBits []) := by
    have hm := matchInteger_prefix (integerBits payload bits false) []
    rw [List.append_nil, integerBits_length, decodeInteger_integerBits, Nat.mod_eq_of_lt hbound] at hm
    exact hm
  have byteSizeBits (width : Nat) (payload : Nat) :
      Erlang.erlang.«byte_size/1» (ofBits (integerBits payload (width * 8) false)) = .ok (.integer width) := by
    simp only [Erlang.erlang.«byte_size/1», ofBits, pack_size, integerBits_length]
    congr 2; omega
  have checkCase (exp width : Nat) (payload : Nat)
      (hexp : exp < 16)
      (hspec : Elixir.Pealist.Internal.Bytes.«encode_plist_int_spec/1» (.integer n) =
        .ok (.tuple #[.atom "ok", .tuple #[.integer exp, .integer width, .integer payload]]))
      (henc : Elixir.Pealist.Internal.Bytes.«encode_uint_be/2» (.integer payload) (.integer width) =
        .ok (ofBits (integerBits payload (width * 8) false)))
      (hdec : Elixir.Pealist.Internal.Bytes.«decode_plist_int/2»
        (ofBits (integerBits payload (width * 8) false)) (.integer width) =
        .ok (.tuple #[.atom "ok", .integer n])) :
      «bplist_int_roundtrip:ensures/1» (.integer n) = .ok (.atom "true") := by
    have hadd : Erlang.erlang.«+/2» (.integer 16) (.integer exp) = .ok (.integer (16 + exp : Nat)) := by
      simp
    have hseg1 : integerSegment (.integer (16 + exp : Nat)) (.integer 8) 1 false =
        .ok (ofBits (integerBits (16 + exp : Nat) 8 false)) := integerSegment_bits _ 8
    have hbin := binSegAligned (integerBits payload (width * 8) false) (by simp [integerBits_length])
    have hm1 := packRoundtrip exp width payload hexp
    have hm2 : matchInteger (ofBits (integerBits exp 4 false ++ integerBits payload (width * 8) false))
        (.integer 4) 1 false false =
        some (.integer exp, ofBits (integerBits payload (width * 8) false)) := by
      have h := matchInteger_prefix (integerBits exp 4 false) (integerBits payload (width * 8) false)
      rw [integerBits_length, decodeInteger_integerBits, show 2 ^ 4 = 16 by decide, Nat.mod_eq_of_lt hexp] at h
      exact h
    have htail := tailAligned (integerBits payload (width * 8) false) (by simp [integerBits_length])
    simp only [«bplist_int_roundtrip:ensures/1», «bplist_int_roundtrips?/1»,
      Elixir.Pealist.Internal.Bytes.«encode_plist_int/1», hspec, hadd, henc,
      hseg1, hbin, append_bits, Except.bind, Lynx.Except.ok_bind,
      hm1, hm2, extract_some, htail, byteSizeBits, hdec, pure, Except.pure,
      Erlang.erlang.«=:=/2»]
    simp
  by_cases hneg : n < 0
  · by_cases h64 : -9223372036854775808 ≤ n
    · let p : Nat := (n + 18446744073709551616).toNat
      have hpInt : (p : Int) = n + 18446744073709551616 := by dsimp [p]; omega
      have hpBound : p < 2 ^ 64 := by dsimp [p]; omega
      apply checkCase 3 8 p (by decide)
      · simp [Elixir.Pealist.Internal.Bytes.«encode_plist_int_spec/1»,
          show ¬ n < -170141183460469231731687303715884105728 by omega,
          show ¬ 170141183460469231731687303715884105727 < n by omega,
          hneg, h64, hpInt]
      · simp [Elixir.Pealist.Internal.Bytes.«encode_uint_be/2», integerSegment]
      · have hd : matchInteger (ofBits (integerBits p 64 false)) (.integer 64) 1 false false =
            some (.integer p, ofBits []) := payloadDecode 64 p hpBound
        simp only [Elixir.Pealist.Internal.Bytes.«decode_plist_int/2», hd, extract_some, matchEnd_bits]
        simp [hpInt, show ¬ n + 18446744073709551616 < 9223372036854775808 by omega]
    · let p : Nat := (n + 340282366920938463463374607431768211456).toNat
      have hpInt : (p : Int) = n + 340282366920938463463374607431768211456 := by dsimp [p]; omega
      have hpBound : p < 2 ^ 128 := by dsimp [p]; omega
      apply checkCase 4 16 p (by decide)
      · simp [Elixir.Pealist.Internal.Bytes.«encode_plist_int_spec/1»,
          show ¬ n < -170141183460469231731687303715884105728 by omega,
          show ¬ 170141183460469231731687303715884105727 < n by omega,
          hneg, h64, hpInt]
      · simp [Elixir.Pealist.Internal.Bytes.«encode_uint_be/2», integerSegment]
      · have hd : matchInteger (ofBits (integerBits p 128 false)) (.integer 128) 1 false false =
            some (.integer p, ofBits []) := payloadDecode 128 p hpBound
        simp only [Elixir.Pealist.Internal.Bytes.«decode_plist_int/2», hd, extract_some, matchEnd_bits]
        simp [hpInt, show ¬ n + 340282366920938463463374607431768211456 < 170141183460469231731687303715884105728 by omega]
  · let p : Nat := n.toNat
    have hpInt : (p : Int) = n := by dsimp [p]; omega
    by_cases h8 : n < 256
    · apply checkCase 0 1 p (by decide)
      · simp [Elixir.Pealist.Internal.Bytes.«encode_plist_int_spec/1»,
          Elixir.Pealist.Internal.Bytes.«encode_nonneg_plist_int_spec/1»,
          show ¬ n < -170141183460469231731687303715884105728 by omega,
          show ¬ 170141183460469231731687303715884105727 < n by omega,
          hneg, h8, hpInt]
      · simp [Elixir.Pealist.Internal.Bytes.«encode_uint_be/2», integerSegment]
      · have hd : matchInteger (ofBits (integerBits p 8 false)) (.integer 8) 1 false false =
            some (.integer p, ofBits []) := payloadDecode 8 p (by omega)
        simp only [Elixir.Pealist.Internal.Bytes.«decode_plist_int/2», hd, extract_some, matchEnd_bits]
        simp [hpInt]
    · by_cases h16 : n < 65536
      · apply checkCase 1 2 p (by decide)
        · simp [Elixir.Pealist.Internal.Bytes.«encode_plist_int_spec/1»,
            Elixir.Pealist.Internal.Bytes.«encode_nonneg_plist_int_spec/1»,
            show ¬ n < -170141183460469231731687303715884105728 by omega,
            show ¬ 170141183460469231731687303715884105727 < n by omega,
            hneg, h8, h16, hpInt]
        · simp [Elixir.Pealist.Internal.Bytes.«encode_uint_be/2», integerSegment]
        · have hd : matchInteger (ofBits (integerBits p 16 false)) (.integer 16) 1 false false =
              some (.integer p, ofBits []) := payloadDecode 16 p (by omega)
          simp only [Elixir.Pealist.Internal.Bytes.«decode_plist_int/2», hd, extract_some, matchEnd_bits]
          simp [hpInt]
      · by_cases h32 : n < 4294967296
        · apply checkCase 2 4 p (by decide)
          · simp [Elixir.Pealist.Internal.Bytes.«encode_plist_int_spec/1»,
              Elixir.Pealist.Internal.Bytes.«encode_nonneg_plist_int_spec/1»,
              show ¬ n < -170141183460469231731687303715884105728 by omega,
              show ¬ 170141183460469231731687303715884105727 < n by omega,
              hneg, h8, h16, h32, hpInt]
          · simp [Elixir.Pealist.Internal.Bytes.«encode_uint_be/2», integerSegment]
          · have hd : matchInteger (ofBits (integerBits p 32 false)) (.integer 32) 1 false false =
                some (.integer p, ofBits []) := payloadDecode 32 p (by omega)
            simp only [Elixir.Pealist.Internal.Bytes.«decode_plist_int/2», hd, extract_some, matchEnd_bits]
            simp [hpInt]
        · by_cases h63 : n < 9223372036854775808
          · apply checkCase 3 8 p (by decide)
            · simp [Elixir.Pealist.Internal.Bytes.«encode_plist_int_spec/1»,
                Elixir.Pealist.Internal.Bytes.«encode_nonneg_plist_int_spec/1»,
                show ¬ n < -170141183460469231731687303715884105728 by omega,
                show ¬ 170141183460469231731687303715884105727 < n by omega,
                hneg, h8, h16, h32, h63, hpInt]
            · simp [Elixir.Pealist.Internal.Bytes.«encode_uint_be/2», integerSegment]
            · have hd : matchInteger (ofBits (integerBits p 64 false)) (.integer 64) 1 false false =
                  some (.integer p, ofBits []) := payloadDecode 64 p (by omega)
              simp only [Elixir.Pealist.Internal.Bytes.«decode_plist_int/2», hd, extract_some, matchEnd_bits]
              simp [hpInt, h63]
          · apply checkCase 4 16 p (by decide)
            · simp [Elixir.Pealist.Internal.Bytes.«encode_plist_int_spec/1»,
                Elixir.Pealist.Internal.Bytes.«encode_nonneg_plist_int_spec/1»,
                show ¬ n < -170141183460469231731687303715884105728 by omega,
                show ¬ 170141183460469231731687303715884105727 < n by omega,
                hneg, h8, h16, h32, h63, hpInt]
            · simp [Elixir.Pealist.Internal.Bytes.«encode_uint_be/2», integerSegment]
            · have hd : matchInteger (ofBits (integerBits p 128 false)) (.integer 128) 1 false false =
                  some (.integer p, ofBits []) := payloadDecode 128 p (by omega)
              simp only [Elixir.Pealist.Internal.Bytes.«decode_plist_int/2», hd, extract_some, matchEnd_bits]
              simp [hpInt, show n < 170141183460469231731687303715884105728 by omega]

/-- Out-of-range integers outside `[-2^127, 2^127 - 1]` are rejected with `{:error, {:int_out_of_range, v}}`. -/
theorem bplist_int_out_of_range_proof (v : Lynx.Term)
    (requires : «bplist_int_out_of_range:requires/1» v = .ok Lynx.Term.true) :
    «bplist_int_out_of_range:ensures/1» v = .ok Lynx.Term.true := by
  cases v <;> simp [«bplist_int_out_of_range:requires/1», Erlang.erlang.«is_integer/1»] at requires
  rename_i n
  by_cases hlo : n < -170141183460469231731687303715884105728
  · simp [«bplist_int_out_of_range:ensures/1»,
      Elixir.Pealist.Internal.Bytes.«encode_plist_int/1»,
      Elixir.Pealist.Internal.Bytes.«encode_plist_int_spec/1»,
      hlo, Erlang.erlang.«=:=/2»]
  · have hhi : 170141183460469231731687303715884105727 < n := requires (by omega)
    simp [«bplist_int_out_of_range:ensures/1»,
      Elixir.Pealist.Internal.Bytes.«encode_plist_int/1»,
      Elixir.Pealist.Internal.Bytes.«encode_plist_int_spec/1»,
      hlo, hhi, Erlang.erlang.«=:=/2»]

/-- Minimal width selector returns a tight valid width for all `0 <= n < 2^64`. -/
theorem min_width_1248_valid_proof (n : Lynx.Term)
    (requires : «min_width_1248_valid:requires/1» n = .ok Lynx.Term.true) :
    «min_width_1248_valid:ensures/1» n = .ok Lynx.Term.true := by
  cases n <;> simp [«min_width_1248_valid:requires/1», Erlang.erlang.«is_integer/1»] at requires
  rename_i k
  rcases requires with ⟨hge, hlt⟩
  by_cases h8 : k < 256
  · simp [«min_width_1248_valid:ensures/1», «min_width_valid?/1»,
      Elixir.Pealist.Internal.Bytes.«min_width_1248/1», hge, h8]
  · by_cases h16 : k < 65536
    · simp [«min_width_1248_valid:ensures/1», «min_width_valid?/1»,
        Elixir.Pealist.Internal.Bytes.«min_width_1248/1», hge, h8, h16]
    · by_cases h32 : k < 4294967296
      · simp [«min_width_1248_valid:ensures/1», «min_width_valid?/1»,
          Elixir.Pealist.Internal.Bytes.«min_width_1248/1», hge, h8, h16, h32]
      · simp [«min_width_1248_valid:ensures/1», «min_width_valid?/1»,
          Elixir.Pealist.Internal.Bytes.«min_width_1248/1», hge, h8, h16, h32, hlt]

end Elixir.Pealist.BytesLawsTest
