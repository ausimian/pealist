module

public import Elixir.Pealist.Internal.Iso8601
public import Elixir.Pealist.Iso8601LawsTest

@[expose] public section

set_option maxHeartbeats 1000000

namespace Elixir.Pealist.Iso8601LawsTest

/-- Proleptic Gregorian leap-year predicate is 400-year periodic for all `y : Int`. -/
theorem leap_year_periodic_400_proof (y : Lynx.Term)
    (requires : «leap_year_periodic_400:requires/1» y = .ok Lynx.Term.true) :
    «leap_year_periodic_400:ensures/1» y = .ok Lynx.Term.true := by
  cases y <;> simp [«leap_year_periodic_400:requires/1», Erlang.erlang.«is_integer/1»] at requires
  rename_i n
  have hmod0 (k d : Int) : k.tmod d = 0 ↔ k % d = 0 := by
    rw [← Int.dvd_iff_tmod_eq_zero, ← Int.dvd_iff_emod_eq_zero]
  simp only [«leap_year_periodic_400:ensures/1»,
    Elixir.Pealist.Internal.Iso8601.«leap_year?/1»,
    Erlang.erlang.«+/2_integers», Erlang.erlang.«rem/2»,
    Erlang.erlang.«=:=/2», Erlang.erlang.«=/=/2», Lynx.Except.ok_bind]
  have h4 : (n + 400).tmod 4 = 0 ↔ n.tmod 4 = 0 := by rw [hmod0, hmod0]; omega
  have h100 : (n + 400).tmod 100 = 0 ↔ n.tmod 100 = 0 := by rw [hmod0, hmod0]; omega
  have h400 : (n + 400).tmod 400 = 0 ↔ n.tmod 400 = 0 := by rw [hmod0, hmod0]; omega
  by_cases c4 : n.tmod 4 = 0 <;> by_cases c100 : n.tmod 100 = 0 <;> by_cases c400 : n.tmod 400 = 0 <;>
    simp [h4, h100, h400, c4, c100, c400]

/-- Hinnant `civil_from_days` / `days_from_civil` round-trip and calendar date validity for every `z : Int`. -/
theorem gregorian_calendar_roundtrip_proof (z : Lynx.Term)
    (requires : «gregorian_calendar_roundtrip:requires/1» z = .ok Lynx.Term.true) :
    «gregorian_calendar_roundtrip:ensures/1» z = .ok Lynx.Term.true := by
  cases z <;> simp [«gregorian_calendar_roundtrip:requires/1», Erlang.erlang.«is_integer/1»] at requires
  rename_i n
  have ediv_eq (a d : Int) (hd : 0 < d) :
      Elixir.Pealist.Internal.Iso8601.«ediv/2» (.integer a) (.integer d) = .ok (.integer (a / d)) := by
    simp only [Elixir.Pealist.Internal.Iso8601.«ediv/2», Erlang.erlang.«div/2», Erlang.erlang.«rem/2»,
      show d ≠ 0 by omega, ↓reduceIte, Lynx.Except.ok_bind,
      Erlang.erlang.«</2_integers», Erlang.erlang.«-/2_integers», pure, Except.pure]
    have hsign : Int.sign d = 1 := Int.sign_eq_one_of_pos hd
    have hnat : (d.natAbs : Int) = d := by omega
    by_cases ha : 0 ≤ a
    · have htm : ¬ a.tmod d < 0 := by
        rw [Int.tmod_eq_emod_of_nonneg ha]; exact Int.not_lt.mpr (Int.emod_nonneg a (by omega))
      simp [hd, htm, Int.tdiv_eq_ediv_of_nonneg ha]
    · have hdiv := @Int.tdiv_eq_ediv a d
      have hmod := @Int.tmod_eq_emod a d
      rw [hsign] at hdiv
      simp only [Int.dvd_iff_emod_eq_zero] at hdiv hmod
      by_cases h0 : a % d = 0
      · simp [hd, hdiv, hmod, ha, h0]
      · have hlt : a % d - d < 0 := by have := Int.emod_lt_of_pos a hd; omega
        have htm : a.tmod d < 0 := by
          rw [hmod]; simp [ha, h0, hnat, hlt]
        simp [hd, htm, hdiv, ha, h0]
  have eraBounds (r : Int) (lo : 0 ≤ r) (hi : r < 146097) :
      let y := (r - r / 1460 + r / 36524 - r / 146096) / 365
      let d := r - (365 * y + y / 4 - y / 100)
      0 ≤ y ∧ y < 400 ∧ 0 ≤ d ∧ d ≤ 365 ∧ (d = 365 → y % 4 = 3 ∧ (y % 100 ≠ 99 ∨ y = 399)) := by
    dsimp
    let y := (r - r / 1460 + r / 36524 - r / 146096) / 365
    have rem : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3 := by omega
    have centuries : r / 36524 = 0 ∨ r / 36524 = 1 ∨ r / 36524 = 2 ∨ r / 36524 = 3 ∨ r / 36524 = 4 := by omega
    have last : r / 146096 = 0 ∨ r / 146096 = 1 := by omega
    have century : y / 100 = min (r / 36524) 3 := by
      change ((r - r / 1460 + r / 36524 - r / 146096) / 365) / 100 = min (r / 36524) 3
      rcases centuries with c|c|c|c|c <;> rcases last with e|e <;> simp [c] <;> omega
    rcases rem with h | h | h | h <;> dsimp [y] at h <;>
      rcases centuries with c | c | c | c | c <;> rcases last with e | e <;>
      simp [c] at century <;> simp only [y] at century <;> omega
  have monthBounds (y d : Int) (yl : 0 ≤ y) (yh : y < 400) (dl : 0 ≤ d) (dh : d ≤ 365)
      (extra : d = 365 → y % 4 = 3 ∧ (y % 100 ≠ 99 ∨ y = 399)) :
      let mp := (5 * d + 2) / 153
      let day := d - (153 * mp + 2) / 5 + 1
      let month := if mp < 10 then mp + 3 else mp - 9
      1 ≤ month ∧ month ≤ 12 ∧ 1 ≤ day ∧
        day ≤ (if month = 2 then
          if y % 4 = 3 ∧ (y % 100 ≠ 99 ∨ y = 399) then 29 else 28
          else if month = 4 ∨ month = 6 ∨ month = 9 ∨ month = 11 then 30 else 31) := by
    let mp := (5 * d + 2) / 153
    have choices : mp = 0 ∨ mp = 1 ∨ mp = 2 ∨ mp = 3 ∨ mp = 4 ∨ mp = 5 ∨
        mp = 6 ∨ mp = 7 ∨ mp = 8 ∨ mp = 9 ∨ mp = 10 ∨ mp = 11 := by dsimp [mp]; omega
    rcases choices with h|h|h|h|h|h|h|h|h|h|h|h <;>
      simp only <;>
      dsimp [mp] at h <;> split <;> omega
  obtain ⟨z1, hz1⟩ : ∃ x : Int, x = n + 719468 := ⟨_, rfl⟩
  obtain ⟨era, heraDef⟩ : ∃ x : Int, x = z1 / 146097 := ⟨_, rfl⟩
  obtain ⟨doe, hdoeDef⟩ : ∃ x : Int, x = z1 - era * 146097 := ⟨_, rfl⟩
  have hdoeLo : 0 ≤ doe := by rw [hdoeDef, heraDef]; omega
  have hdoeHi : doe < 146097 := by rw [hdoeDef, heraDef]; omega
  obtain ⟨yoe, hyoeDef⟩ : ∃ x : Int, x = (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365 := ⟨_, rfl⟩
  obtain ⟨doy, hdoyDef⟩ : ∃ x : Int, x = doe - (365 * yoe + yoe / 4 - yoe / 100) := ⟨_, rfl⟩
  have hera := eraBounds doe hdoeLo hdoeHi
  have hyoeLo : 0 ≤ yoe := by rw [hyoeDef]; exact hera.1
  have hyoeHi : yoe < 400 := by rw [hyoeDef]; exact hera.2.1
  have hdoyLo : 0 ≤ doy := by rw [hdoyDef, hyoeDef]; exact hera.2.2.1
  have hdoyHi : doy ≤ 365 := by rw [hdoyDef, hyoeDef]; exact hera.2.2.2.1
  have hdoy365 : doy = 365 → yoe % 4 = 3 ∧ (yoe % 100 ≠ 99 ∨ yoe = 399) := by
    rw [hdoyDef, hyoeDef]; exact hera.2.2.2.2
  obtain ⟨mp, hmpDef⟩ : ∃ x : Int, x = (5 * doy + 2) / 153 := ⟨_, rfl⟩
  have hmpBounds : 0 ≤ mp ∧ mp ≤ 11 := by rw [hmpDef]; omega
  obtain ⟨d, hdDef⟩ : ∃ x : Int, x = doy - (153 * mp + 2) / 5 + 1 := ⟨_, rfl⟩
  obtain ⟨m, hmDef⟩ : ∃ x : Int, x = (if mp < 10 then mp + 3 else mp - 9) := ⟨_, rfl⟩
  obtain ⟨y, hyDef⟩ : ∃ x : Int, x = yoe + era * 400 := ⟨_, rfl⟩
  obtain ⟨yFinal, hyFinalDef⟩ : ∃ x : Int, x = (if m ≤ 2 then y + 1 else y) := ⟨_, rfl⟩
  have hcivil : Elixir.Pealist.Internal.Iso8601.«civil_from_days/1» (.integer n) =
      .ok (.tuple #[.integer yFinal, .integer m, .integer d]) := by
    have ht1 : doe.tdiv 1460 = doe / 1460 := Int.tdiv_eq_ediv_of_nonneg hdoeLo
    have ht2 : doe.tdiv 36524 = doe / 36524 := Int.tdiv_eq_ediv_of_nonneg hdoeLo
    have ht3 : doe.tdiv 146096 = doe / 146096 := Int.tdiv_eq_ediv_of_nonneg hdoeLo
    have ht4 : (doe - doe / 1460 + doe / 36524 - doe / 146096).tdiv 365 = yoe := by
      rw [hyoeDef]; exact Int.tdiv_eq_ediv_of_nonneg (by omega)
    have ht5 : yoe.tdiv 4 = yoe / 4 := Int.tdiv_eq_ediv_of_nonneg hyoeLo
    have ht6 : yoe.tdiv 100 = yoe / 100 := Int.tdiv_eq_ediv_of_nonneg hyoeLo
    have ht7 : (5 * doy + 2).tdiv 153 = mp := by
      rw [hmpDef]; exact Int.tdiv_eq_ediv_of_nonneg (by omega)
    have ht8 : (153 * mp + 2).tdiv 5 = (153 * mp + 2) / 5 := Int.tdiv_eq_ediv_of_nonneg (by omega)
    by_cases hmp10 : mp < 10
    · have hmEq : m = mp + 3 := by rw [hmDef]; simp [hmp10]
      have hmGt2 : ¬ (mp + 3 ≤ 2) := by omega
      have hyEq : yFinal = y := by rw [hyFinalDef, hmEq]; simp [hmGt2]
      simp [Elixir.Pealist.Internal.Iso8601.«civil_from_days/1»,
        ← hz1, ediv_eq z1 146097 (by decide), ← heraDef, ← hdoeDef,
        Erlang.erlang.«div/2», ht1, ht2, ht3, ht4, ht5, ht6,
        ← hdoyDef, ht7, ht8, ← hdDef, hmp10, hmGt2, hmEq, hyEq, ← hyDef]
    · have hmEq : m = mp - 9 := by rw [hmDef]; simp [hmp10]
      have hmLe2 : mp - 9 ≤ 2 := by omega
      have hyEq : yFinal = y + 1 := by rw [hyFinalDef, hmEq]; simp [hmLe2]
      simp [Elixir.Pealist.Internal.Iso8601.«civil_from_days/1»,
        ← hz1, ediv_eq z1 146097 (by decide), ← heraDef, ← hdoeDef,
        Erlang.erlang.«div/2», ht1, ht2, ht3, ht4, ht5, ht6,
        ← hdoyDef, ht7, ht8, ← hdDef, hmp10, hmLe2, hmEq, hyEq, ← hyDef]
  have hdaysBack : Elixir.Pealist.Internal.Iso8601.«days_from_civil/3»
      (.integer yFinal) (.integer m) (.integer d) = .ok (.integer n) := by
    have heraBack : y / 400 = era := by rw [hyDef]; omega
    have hyoeBack : y - era * 400 = yoe := by rw [hyDef]; omega
    have hm1 : (if 2 < m then m - 3 else m + 9) = mp := by rw [hmDef]; split <;> omega
    have hdoyBack : (153 * mp + 2) / 5 + d - 1 = doy := by rw [hdDef]; omega
    have hdoeBack : yoe * 365 + yoe / 4 - yoe / 100 + doy = doe := by rw [hdoyDef]; omega
    have hzBack : era * 146097 + doe - 719468 = n := by rw [hdoeDef, hz1]; omega
    have h1 : (153 * mp + 2).tdiv 5 = (153 * mp + 2) / 5 :=
      Int.tdiv_eq_ediv_of_nonneg (by omega)
    have h2 : yoe.tdiv 4 = yoe / 4 := Int.tdiv_eq_ediv_of_nonneg hyoeLo
    have h3 : yoe.tdiv 100 = yoe / 100 := Int.tdiv_eq_ediv_of_nonneg hyoeLo
    by_cases hm2 : m ≤ 2
    · have hgt : ¬ (2 < m) := by omega
      simp [Elixir.Pealist.Internal.Iso8601.«days_from_civil/3», hm2, hgt,
        show yFinal - 1 = y by rw [hyFinalDef]; simp [hm2],
        ediv_eq _ 400 (by decide), heraBack, hyoeBack,
        show m + 9 = mp by simp [hgt] at hm1; exact hm1,
        Erlang.erlang.«div/2», h1, h2, h3, hdoyBack, hdoeBack, hzBack]
    · have hgt : 2 < m := by omega
      simp [Elixir.Pealist.Internal.Iso8601.«days_from_civil/3», hm2, hgt,
        show yFinal = y by rw [hyFinalDef]; simp [hm2],
        ediv_eq _ 400 (by decide), heraBack, hyoeBack,
        show m - 3 = mp by simp [hgt] at hm1; exact hm1,
        Erlang.erlang.«div/2», h1, h2, h3, hdoyBack, hdoeBack, hzBack]
  have hmb := monthBounds yoe doy hyoeLo hyoeHi hdoyLo hdoyHi hdoy365
  have hmLo : 1 ≤ m := by rw [hmDef, hmpDef]; exact hmb.1
  have hmHi : m ≤ 12 := by rw [hmDef, hmpDef]; exact hmb.2.1
  have hdLo : 1 ≤ d := by rw [hdDef, hmpDef]; exact hmb.2.2.1
  have hdHi : d ≤ (if m = 2 then
      if yoe % 4 = 3 ∧ (yoe % 100 ≠ 99 ∨ yoe = 399) then 29 else 28
      else if m = 4 ∨ m = 6 ∨ m = 9 ∨ m = 11 then 30 else 31) := by
    rw [hdDef, hmDef, hmpDef]; exact hmb.2.2.2
  have hdim : ∃ dim : Int, Elixir.Pealist.Internal.Iso8601.«days_in_month/2» (.integer yFinal) (.integer m) =
      .ok (.integer dim) ∧ d ≤ dim := by
    have hmCases : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨
        m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 := by omega
    rcases hmCases with h | h | h | h | h | h | h | h | h | h | h | h
    · refine ⟨31, by simp [Elixir.Pealist.Internal.Iso8601.«days_in_month/2», h], by simp [h] at hdHi; exact hdHi⟩
    · have hyf2 : yFinal = yoe + era * 400 + 1 := by rw [hyFinalDef, hyDef, h]; simp
      have hleapIff : ((yFinal % 4 = 0 ∧ yFinal % 100 ≠ 0) ∨ yFinal % 400 = 0) ↔
          (yoe % 4 = 3 ∧ (yoe % 100 ≠ 99 ∨ yoe = 399)) := by rw [hyf2]; omega
      have hleap : Elixir.Pealist.Internal.Iso8601.«leap_year?/1» (.integer yFinal) =
          .ok (if (yFinal % 4 = 0 ∧ yFinal % 100 ≠ 0) ∨ yFinal % 400 = 0 then Lynx.Term.true else Lynx.Term.false) := by
        simp only [Elixir.Pealist.Internal.Iso8601.«leap_year?/1», Erlang.erlang.«rem/2»,
          Erlang.erlang.«=:=/2», Erlang.erlang.«=/=/2»]
        have hmod0 (k d : Int) : k.tmod d = 0 ↔ k % d = 0 := by
          rw [← Int.dvd_iff_tmod_eq_zero, ← Int.dvd_iff_emod_eq_zero]
        by_cases c4 : yFinal % 4 = 0 <;> by_cases c100 : yFinal % 100 = 0 <;> by_cases c400 : yFinal % 400 = 0 <;>
          simp [hmod0, c4, c100, c400]
      by_cases cl : (yFinal % 4 = 0 ∧ yFinal % 100 ≠ 0) ∨ yFinal % 400 = 0
      · have cl' := hleapIff.mp cl
        refine ⟨29, by simp [Elixir.Pealist.Internal.Iso8601.«days_in_month/2», h, hleap, cl],
          by simp [h, cl'] at hdHi; exact hdHi⟩
      · have cl' : ¬ (yoe % 4 = 3 ∧ (yoe % 100 ≠ 99 ∨ yoe = 399)) := mt hleapIff.mpr cl
        refine ⟨28, by simp [Elixir.Pealist.Internal.Iso8601.«days_in_month/2», h, hleap, cl],
          by simp [h, cl'] at hdHi; exact hdHi⟩
    · refine ⟨31, by simp [Elixir.Pealist.Internal.Iso8601.«days_in_month/2», h], by simp [h] at hdHi; exact hdHi⟩
    · refine ⟨30, by simp [Elixir.Pealist.Internal.Iso8601.«days_in_month/2», h], by simp [h] at hdHi; exact hdHi⟩
    · refine ⟨31, by simp [Elixir.Pealist.Internal.Iso8601.«days_in_month/2», h], by simp [h] at hdHi; exact hdHi⟩
    · refine ⟨30, by simp [Elixir.Pealist.Internal.Iso8601.«days_in_month/2», h], by simp [h] at hdHi; exact hdHi⟩
    · refine ⟨31, by simp [Elixir.Pealist.Internal.Iso8601.«days_in_month/2», h], by simp [h] at hdHi; exact hdHi⟩
    · refine ⟨31, by simp [Elixir.Pealist.Internal.Iso8601.«days_in_month/2», h], by simp [h] at hdHi; exact hdHi⟩
    · refine ⟨30, by simp [Elixir.Pealist.Internal.Iso8601.«days_in_month/2», h], by simp [h] at hdHi; exact hdHi⟩
    · refine ⟨31, by simp [Elixir.Pealist.Internal.Iso8601.«days_in_month/2», h], by simp [h] at hdHi; exact hdHi⟩
    · refine ⟨30, by simp [Elixir.Pealist.Internal.Iso8601.«days_in_month/2», h], by simp [h] at hdHi; exact hdHi⟩
    · refine ⟨31, by simp [Elixir.Pealist.Internal.Iso8601.«days_in_month/2», h], by simp [h] at hdHi; exact hdHi⟩
  obtain ⟨dim, hdimEq, hdimLe⟩ := hdim
  simp [«gregorian_calendar_roundtrip:ensures/1», «calendar_roundtrip?/1»,
    hcivil, hmLo, hmHi, hdLo, hdimEq, hdimLe, hdaysBack, Erlang.erlang.«=:=/2»]

end Elixir.Pealist.Iso8601LawsTest
