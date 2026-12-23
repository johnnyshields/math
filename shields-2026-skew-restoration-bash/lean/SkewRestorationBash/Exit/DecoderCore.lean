/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.BlockCompare

/-!
# The step of the head decoder

Two weak forests whose lowest blocks above the same lower forest start at the same column, and
whose lower coframes agree at that column, have the same lowest block.
-/

namespace SkewRestorationBash

open SkewRibbonPeriod SkewRibbonPeriod.Response SkewGluing

section Core

variable {p p' m b b' : ℕ} {I C : Fin (p + (m + (b + 1))) → ℤ} {I' C' : Fin (p' + (m + (b' + 1))) → ℤ}

/-- The kind of a block: positive, or a genuine unit. -/
theorem block_kind (hI : StrictAnti I) (hC : StrictAnti C) (hle : ∀ i, C i ≤ I i)
    (hpos : ∀ j, 0 < C j) (hb : BlockAt I C p (p + (b + 1))) :
    Split I C ∨ (b = 0 ∧ I ⟨p, by omega⟩ = C ⟨p, by omega⟩) := by
  rcases Nat.eq_zero_or_pos b with hb0 | hb0
  · subst hb0
    by_cases hu : I ⟨p, by omega⟩ = C ⟨p, by omega⟩
    · exact Or.inr ⟨rfl, hu⟩
    · refine Or.inl (hb.toSplit hI hC hle hpos fun j => ?_)
      have hj : j.val = 0 := by have := j.isLt; omega
      have := hle ⟨p + j, by omega⟩
      have e : (⟨p + j, by omega⟩ : Fin (p + (m + (0 + 1)))) = ⟨p, by omega⟩ :=
        Fin.ext (by simp only; omega)
      rw [e] at this ⊢
      exact lt_of_le_of_ne this (fun h => hu h.symm)
  · exact Or.inl (hb.toSplit hI hC hle hpos fun j =>
      hb.strict_of_pos hI hC hb0 (p + j) (by omega) (by have := j.isLt; omega))

/-- **The step of the head decoder.**  Two blocks above the same lower forest, with the same
lowest column and equal coefficients of the lower coframes at it, are the same block. -/
theorem step_core (hI : StrictAnti I) (hC : StrictAnti C) (hle : ∀ i, C i ≤ I i)
    (hpos : ∀ j, 0 < C j) (hb : BlockAt I C p (p + (b + 1)))
    (hI' : StrictAnti I') (hC' : StrictAnti C') (hle' : ∀ i, C' i ≤ I' i)
    (hpos' : ∀ j, 0 < C' j) (hb' : BlockAt I' C' p' (p' + (b' + 1)))
    (hlow : ∀ t : Fin m, I ⟨p + (b + 1) + t, by omega⟩ = I' ⟨p' + (b' + 1) + t, by omega⟩ ∧
      C ⟨p + (b + 1) + t, by omega⟩ = C' ⟨p' + (b' + 1) + t, by omega⟩)
    (hc : C ⟨p + b, by omega⟩ = C' ⟨p' + b', by omega⟩)
    (hcoef : (srcR I C).coeff (C ⟨p + b, by omega⟩).toNat =
      (srcR I' C').coeff (C' ⟨p' + b', by omega⟩).toNat) :
    b = b' ∧ ∀ (j : ℕ) (hj : j < b + 1) (hj' : j < b' + 1),
      I ⟨p + j, by omega⟩ = I' ⟨p' + j, by omega⟩ ∧ C ⟨p + j, by omega⟩ = C' ⟨p' + j, by omega⟩ := by
  have hlI : ∀ _ : True, lowerList I = lowerList I' := fun _ => funext fun t => (hlow t).1
  have hlC : ∀ _ : True, lowerList C = lowerList C' := fun _ => funext fun t => (hlow t).2
  rcases block_kind hI hC hle hpos hb with hs | ⟨hb0, hu⟩ <;>
    rcases block_kind hI' hC' hle' hpos' hb' with hs' | ⟨hb0', hu'⟩
  · exact block_eq_pos hs hs' (hlI trivial) (hlC trivial) hc hcoef
  · exfalso
    subst hb0'
    have hus := hb'.toUSplit hI' hC' hle' hpos' hu'
    exact block_unit_ne_pos hs hus (hlI trivial) (hlC trivial) hc hcoef
  · exfalso
    subst hb0
    have hus := hb.toUSplit hI hC hle hpos hu
    exact block_unit_ne_pos hs' hus (hlI trivial).symm (hlC trivial).symm hc.symm hcoef.symm
  · subst hb0 hb0'
    refine ⟨rfl, fun j hj hj' => ?_⟩
    have hj0 : j = 0 := by omega
    subst hj0
    simp only [Nat.add_zero] at hc ⊢
    exact ⟨hu.trans (hc.trans hu'.symm), hc⟩

end Core

end SkewRestorationBash
