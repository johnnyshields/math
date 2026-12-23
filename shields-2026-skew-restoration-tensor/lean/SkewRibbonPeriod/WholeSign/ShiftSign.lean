-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/WholeSign/ShiftSign.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/WholeSign/ShiftSign.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/WholeSign/ShiftSign.lean (dependency closure of the cell admission)
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Nat.Find
import SkewRibbonPeriod.WholeSign.ShiftSlide
import SkewRibbonPeriod.Poles.WeakSignSpecialization

/-!
# Feasibility and signs of a row replacement

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Whole-determinant noncancellation"
(`sec:whole-sign`, `lem:shift-sign`), for the row replacement `x ↦ x - q`.

Let `X`, `Y` be strictly decreasing with `Y_i ≤ X_i`, let `w = X_r - q ≥ 0` be a label not in `X`,
and suppose the height `#{X > u} - #{Y > u}` is at least one on `[w, X_r)`.  Then the determinant
`ℛ_x` with row `X_r` replaced by `w` in the original order equals `(-1)^m` times a weak
Jacobi--Trudi determinant of strictly decreasing feasible lists, where `m` is the number of labels
of `X` strictly between `w` and `X_r`, and the exponent satisfies
`η(X', Y) + #{Y ∩ [w, X_r)} = η(X, Y)`.  Hence, at any specialization realizing the reference signs,
`ℛ_x` is nonzero with sign `(-1)^{η(X,Y) + m + #(Y ∩ [w, X_r))}`.

**Differs from the paper's route.**  The sorting sign is computed by sliding the replaced row past
the intermediate labels one adjacent transposition at a time, and the change of `η` from the
change of the positive-entry count.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing Matrix

variable {k : ℕ}

/-- The number of cells strictly above the diagonal pairs, depending only on `k`. -/
def upperPairs (k : ℕ) : ℕ := ∑ i : Fin k, ∑ j : Fin k, if i < j then 1 else 0

theorem etaSum_add_upperPairs (Z Y : Fin k → ℤ) (hY : StrictAnti Y) (hZ : ∀ i, Y i ≤ Z i) :
    etaSum Z Y + upperPairs k = pairCount Z Y := by
  unfold etaSum upperPairs pairCount
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib, Finset.card_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i < j
  · have : Y j < Z i := lt_of_lt_of_le (hY hij) (hZ i)
    simp [hij, this, not_le.mpr hij]
  · by_cases h : Y j < Z i <;> simp [hij, h, not_lt.mp hij]

theorem pairCount_replace (X Y : Fin k → ℤ) (r : Fin k) (w : ℤ) :
    pairCount (slideList X r.val 0 w) Y + (Finset.univ.filter fun j => Y j < X r).card
      = pairCount X Y + (Finset.univ.filter fun j => Y j < w).card := by
  unfold pairCount
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r),
    ← Finset.add_sum_erase _ (fun i => (Finset.univ.filter fun j => Y j < X i).card)
      (Finset.mem_univ r)]
  have h1 : ∑ i ∈ Finset.univ.erase r,
      (Finset.univ.filter fun j => Y j < slideList X r.val 0 w i).card
      = ∑ i ∈ Finset.univ.erase r, (Finset.univ.filter fun j => Y j < X i).card := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [slideList_zero, if_neg (Finset.ne_of_mem_erase hi)]
  rw [h1, slideList_zero, if_pos rfl]
  ring

/-- Counting in a strictly decreasing list: if `u < f i` at least `i + 1` entries exceed `u`. -/
theorem card_gt_ge (f : Fin k → ℤ) (hf : StrictAnti f) (i : Fin k) (u : ℤ) (h : u < f i) :
    i.val + 1 ≤ (Finset.univ.filter fun j => u < f j).card := by
  have : Finset.Iic i ⊆ Finset.univ.filter fun j => u < f j := by
    intro j hj
    simp only [Finset.mem_Iic] at hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact lt_of_lt_of_le h (hf.antitone hj)
  simpa using Finset.card_le_card this

/-- If all entries from position `i` on are at most `u`, at most `i` entries exceed `u`. -/
theorem card_gt_le (f : Fin k → ℤ) (u : ℤ) (i : ℕ) (h : ∀ j : Fin k, i ≤ j.val → f j ≤ u) :
    (Finset.univ.filter fun j => u < f j).card ≤ i := by
  have : (Finset.univ.filter fun j => u < f j) ⊆
      (Finset.univ.filter fun j : Fin k => j.val < i) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    by_contra hc
    exact absurd (h j (by omega)) (not_le.mpr hj)
  refine (Finset.card_le_card this).trans ?_
  calc (Finset.univ.filter fun j : Fin k => j.val < i).card ≤ (Finset.range i).card := by
        refine Finset.card_le_card_of_injOn (fun j => j.val) ?_ ?_
        · intro j hj; simpa using hj
        · intro a _ b _ hab; exact Fin.ext hab
    _ = i := Finset.card_range i

end SkewRibbonPeriod
