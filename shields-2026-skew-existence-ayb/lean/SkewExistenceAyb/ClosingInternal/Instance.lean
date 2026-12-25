/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.ClosingInternal.Refine

/-!
# The inputs of the refinement are consistent

`refineData_nonvacuous`: at `b = 8`, `d = 2`, `c = 5`, `e = 0` there are lists whose growth moves
from `d` to `b`, and the zero difference satisfies `RefineData`.
-/

namespace SkewExistenceAyb.ClosingInternal

open SkewExistenceAyb.Slab

/-- Lists on the cycle of length `8`. -/
private def exampleList (u : ℕ) (s : ZMod 8) : ℤ :=
  if u = 0 then (if s.val % 2 = 0 then 1 else -1)
  else if u = 1 then (if s = 4 then 1 else if s = 0 then -1 else 0)
  else 0

private def lists (u : ℕ) (s : ZMod 8) : ℚ := exampleList u s

private theorem lists_slab : SlabLists 8 2 5 0 lists := by
  have h0 : ∀ s : ZMod 8, exampleList 0 (5 - s) = -exampleList 0 s := by decide
  have h1 : ∀ s : ZMod 8, exampleList 1 (5 - 1 - s) = -exampleList 1 s := by decide
  have h2 : ∀ s : ZMod 8, exampleList 0 (s + 2) = exampleList 0 s := by decide
  refine ⟨by omega, by decide, by omega, fun s => ?_, fun u s hu _ _ => ?_, fun s => ?_,
    fun l hl => ?_, fun i h h' => by omega, fun i h h' => by omega⟩
  · simpa [lists] using congrArg (Int.cast : ℤ → ℚ) (h0 s)
  · rcases eq_or_ne u 1 with rfl | hu1
    · simpa [lists] using congrArg (Int.cast : ℤ → ℚ) (h1 s)
    · have hz : ∀ t, exampleList u t = 0 := fun t => by simp [exampleList, hu.ne', hu1]
      simp [lists, hz]
  · exact congrArg (Int.cast : ℤ → ℚ) (h2 s)
  · have h := Int.cast_injective (α := ℚ) (hl 0)
    rw [zero_add] at h
    simp only [exampleList, ite_true, ZMod.val_natCast, ZMod.val_zero] at h
    by_contra hc
    rw [ite_eq_right (by omega : ¬l % 8 % 2 = 0)] at h
    exact absurd h (by decide)

private theorem lists_succ : IsSucc 5 0 lists 2 8 := by
  refine ⟨by omega, dvd_rfl, fun u _ s _ => ?_, fun t _ ht => ?_⟩
  · rw [ZMod.natCast_self, add_zero]
  · have hadm : ¬(((2 : ℕ) : ℤ) ∣ ((5 : ℕ) : ℤ) - (0 : ℕ) + (1 : ℕ) ∧
        (4 : ZMod 8) - ((((5 : ℕ) : ℤ) - (0 : ℕ) : ℤ) : ZMod 8) ∈ H 8 2) := by
      rintro ⟨-, h⟩
      have h' : (((-1 : ℤ)) : ZMod 8) ∈ H 8 2 := by
        have e1 : (4 : ZMod 8) - ((((5 : ℕ) : ℤ) - (0 : ℕ) : ℤ) : ZMod 8)
            = (((-1 : ℤ)) : ZMod 8) := by decide
        rwa [e1] at h
      rw [mem_H (by decide)] at h'
      omega
    have h := Int.cast_injective (α := ℚ) (ht 1 (by omega) 4 hadm)
    have key : ∀ t : ZMod 8, exampleList 1 (4 + t) = exampleList 1 4 → t = 0 := by decide
    rw [key t h]
    exact zero_mem _

/-- The hypotheses of `RefineData.internal_vanish` are satisfiable. -/
theorem refineData_nonvacuous :
    ∃ Q : ℕ → ZMod 8 → ℚ, RefineData 2 5 0 (fun _ _ => (0 : ℚ)) Q := by
  refine ⟨lists, by omega, lists_slab, .succ .base lists_succ, fun _ _ _ h => absurd rfl h,
    fun _ _ _ _ _ _ _ _ _ _ h => absurd rfl h, fun D D' _ _ _ _ => ?_⟩
  have zero : ∀ y j, response 8 5 D (fun _ _ => (0 : ℚ)) y j = 0 := by
    rintro (y | y | y) j <;> rfl
  have col : ∀ y : Sites 8 5 D, D ∣ column y := by
    rintro (y | y | y) <;> exact y.2.2.2.1
  exact ⟨col, column_ne_zero (by omega), fun y k _ _ => ⟨5 % D, fun _ => 0, fun _ _ => 0,
    by simp, fun _ _ => (zero _ _).symm, fun _ _ _ h => absurd rfl h, fun _ _ _ h => absurd rfl h,
    fun s _ _ => by simp [firstSum]⟩⟩

end SkewExistenceAyb.ClosingInternal
