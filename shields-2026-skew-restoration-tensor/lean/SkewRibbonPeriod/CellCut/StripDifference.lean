-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/CellCut/StripDifference.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/CellCut/StripDifference.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/CellCut/StripDifference.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.CellCut.ShiftedGradient

/-!
# Differences of the physical cuts

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Integral cuts with a cell-only proper
interior" (`app:cell-cut`, `thm:cell-cut`), the subsection "Two actual strips and the connected
predecessor": increasing `t` from `e` to `e + 1` adds the boundary `y = e` and removes the boundary
`x = L + e`, so
`N_{e+1} - N_e = ∑_{y_j = e} 𝒞_j - ∑_{x_i = L + e} ℛ_i`
(raw, before the board phase).  When `x - y = L` both boundaries occur together and the created
`h_0 = 1` contributions cancel in the difference.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewJacobiNegative Finset

theorem colRep_eq_sum {s : ℕ} (q : ℕ) (X Y : Fin s → ℤ) (j : Fin s) :
    colRep q X Y j = ∑ i, complete (X i - Y j - q) * boardCof X Y i j := by
  rw [colRep_eq_det_updateCol, det_updateCol_eq_sum_cof]
  apply Finset.sum_congr rfl; intro i _
  have : X i - (Y j + q) = X i - Y j - q := by ring
  simp only [this]; rfl

theorem rowRep_eq_sum {s : ℕ} (q : ℕ) (X Y : Fin s → ℤ) (i : Fin s) :
    rowRep q X Y i = ∑ j, complete (X i - Y j - q) * boardCof X Y i j := by
  rw [rowRep_eq_det_updateRow, det_updateRow_eq_sum_cof]
  apply Finset.sum_congr rfl; intro j _
  have : X i - (q : ℤ) - Y j = X i - Y j - q := by ring
  simp only [this]; rfl

/-- Successive physical cuts differ by the boundary column and row replacements. -/
theorem physCut_succ_sub {s : ℕ} (L : ℕ) (X Y : Fin s → ℤ) (e : ℤ) :
    physCut L X Y (e + 1) - physCut L X Y e =
      ∑ j ∈ Finset.univ.filter (fun j => Y j = e), colRep L X Y j -
        ∑ i ∈ Finset.univ.filter (fun i => X i = L + e), rowRep L X Y i := by
  have h1 : ∑ j ∈ Finset.univ.filter (fun j => Y j = e), colRep L X Y j =
      ∑ i, ∑ j, (if Y j = e then complete (X i - Y j - L) * boardCof X Y i j else 0) := by
    rw [Finset.sum_filter, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    by_cases h : Y j = e
    · rw [colRep_eq_sum, if_pos h]
      simp only [if_pos h]
    · simp [h]
  have h2 : ∑ i ∈ Finset.univ.filter (fun i => X i = L + e), rowRep L X Y i =
      ∑ i, ∑ j, (if X i = L + e then complete (X i - Y j - L) * boardCof X Y i j else 0) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro i _
    by_cases h : X i = L + e
    · rw [rowRep_eq_sum, if_pos h]
      simp only [if_pos h]
    · simp [h]
  rw [h1, h2]
  unfold physCut
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro i _
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro j _
  by_cases hle : Y j ≤ X i - L
  · by_cases a1 : Y j = e <;> by_cases a2 : X i = L + e <;> by_cases a3 : Y j < e + 1 ∧ e + 1 ≤ X i - L <;>
      by_cases a4 : Y j < e ∧ e ≤ X i - L <;> simp [a1, a2, a3, a4] <;> omega
  · have : complete (X i - Y j - L) = 0 := complete_of_neg (by omega)
    simp [this]

end SkewRibbonPeriod
