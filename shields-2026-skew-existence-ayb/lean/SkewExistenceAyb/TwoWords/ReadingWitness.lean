/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.TwoWords.Reading
import SkewExistenceAyb.TwoWords.WordWitness

/-!
# The reading data and the comparison on an actual diagram

`stair` satisfies `ReadingData`, and `compared_of_tplaced` applies to it with its nonzero leading
list.  The individual differences of `stair` vanish, so the conclusion holds there trivially.
-/

namespace SkewExistenceAyb.TwoWords

open SkewExistenceAyb SkewExistenceAyb.Columns SkewExistenceAyb.Placements SkewGluing

/-- Every individual difference of `stair` under the trivial translation vanishes. -/
theorem stair_reading_zero : reading stairMeasured 0 = fun _ _ => 0 := by
  funext T x
  simp only [reading, delta, Nat.add_zero]
  exact sub_self _

/-- **`ReadingData` on an actual diagram**, with the translation `0`. -/
theorem stair_readingData : ReadingData (d := 5) dvd_rfl stairMeasured 0 0 where
  width := by norm_num
  dvd := dvd_zero 5
  room := by norm_num
  invariant T y _ _ := by simp only [delta, Nat.add_zero, sub_self]
  large T y _ _ _ := by simp only [delta, Nat.add_zero, sub_self]
  long x j _ h := stair_ent_upper x j (by omega)
  residual T x r _ _ _ _ := by
    refine Finset.sum_eq_zero fun u _ => ?_
    simp only [stair_reading_zero, mul_zero, add_zero]

/-- The leading list of `stair` satisfies the hypotheses of the descending comparison. -/
theorem stair_lists : Lists (d := 5) dvd_rfl (sF 0) sF 1 1 where
  c_pos := by norm_num
  c_lt := by norm_num
  h_pos := by norm_num
  h_lt := by norm_num
  leading r := by simp
  refl i := by
    have h := sF_reflect (u := 0) (by norm_num) i
    simpa using h
  blank := by
    have h := stair_shorter.lead_blank 1 (by norm_num) (by norm_num)
    simpa using h
  least p hp := by
    have h := stair_shorter.lead_least p fun x => by rw [add_comm]; exact hp x
    have := ZMod.val_lt p
    have z : p.val = 0 := Nat.eq_zero_of_dvd_of_lt h this
    exact (ZMod.val_eq_zero p).1 z

/-- The leading list vanishes at `0`. -/
theorem stair_lead_zero : sF 0 0 = 0 := by
  have h := stair_shorter.lead_blank 0 (by norm_num) (by norm_num)
  simpa using h

/-- **The descending comparison on an actual diagram.** -/
theorem stair_compared (T : ℕ) :
    Compared (d := 5) (b := 5) (M := 5) dvd_rfl dvd_rfl 1 (reading stairMeasured 0) T := by
  have placed := tPlaced_reading stair_readingData
  refine compared_of_tplaced stair_lists (by norm_num) (κ := 1) (by simp [res]) placed ?_
    ⟨0, fun T _ x => by rw [stair_reading_zero]⟩ (Or.inl stair_lead_zero) T
  intro T x r _ _ _
  refine Or.inl (Finset.sum_eq_zero fun u _ => ?_)
  simp only [turned, stair_reading_zero, mul_zero, add_zero]
end SkewExistenceAyb.TwoWords
