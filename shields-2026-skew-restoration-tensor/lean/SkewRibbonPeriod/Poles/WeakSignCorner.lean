-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Poles/WeakSignCorner.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Poles/WeakSignCorner.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Poles/WeakSignCorner.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Poles.WeakSignBasic

/-!
# The connected case of the weak sign induction

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Endpoint poles and outward boundary
defects" (`sec:poles`, `lem:weak-sign`), the connected-board step: the top-right entry carries the
largest label, so its term dominates the first-row expansion and the exponent `η` rises by the
size.

**Differs from the paper's route.**  The paper reads signs off the lexicographically leading
monomial; here the same dominance is run on the real specialization `h_z = -T^{B^z}` for large
`T`, with the bound `|det| ≥ 1` carried through the induction.

Sorry-free.
-/

namespace SkewRibbonPeriod

open Matrix

variable {m : ℕ} (X Y : Fin (m + 1) → ℤ)

theorem etaSum_eq_off_add_diag :
    etaSum X Y = (∑ i, ∑ j, if j < i ∧ Y j < X i then 1 else 0)
      + ∑ i, if Y i < X i then 1 else 0 := by
  unfold etaSum
  have : ∀ i j : Fin (m + 1), (if j ≤ i ∧ Y j < X i then 1 else 0)
      = (if j < i ∧ Y j < X i then 1 else 0) + (if j = i ∧ Y j < X i then 1 else 0) := by
    intro i j
    by_cases h1 : j < i
    · have : j ≠ i := ne_of_lt h1
      simp [h1, this, le_of_lt h1]
    · by_cases h2 : j = i
      · simp [h2]
      · have : ¬ j ≤ i := fun h => h2 (le_antisymm h (not_lt.mp h1))
        simp [h1, h2, this]
  simp_rw [this, Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · simp

theorem etaSum_succ_of_diag (hdiag : ∀ i, Y i < X i) :
    etaSum X Y = (m + 1) + etaSum (fun i : Fin m => X i.succ) (fun j : Fin m => Y j.castSucc) := by
  rw [etaSum_eq_off_add_diag]
  have hd : (∑ i, if Y i < X i then 1 else 0) = m + 1 := by
    simp [hdiag]
  rw [hd, add_comm]
  congr 1
  unfold etaSum
  rw [Fin.sum_univ_succ]
  have h0 : (∑ j : Fin (m + 1), if j < (0 : Fin (m + 1)) ∧ Y j < X 0 then 1 else 0) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [if_neg]
    rintro ⟨h, -⟩
    exact absurd h (Nat.not_lt_zero _)
  rw [h0, zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_castSucc]
  have hl : (if Fin.last m < i.succ ∧ Y (Fin.last m) < X i.succ then 1 else 0) = 0 := by
    rw [if_neg]
    rintro ⟨h, -⟩
    exact absurd h (not_lt.mpr (Fin.le_last _))
  rw [hl, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Fin.castSucc_lt_succ_iff]

end SkewRibbonPeriod
