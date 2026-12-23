-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/CellCut/ShiftedGradient.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/CellCut/ShiftedGradient.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/CellCut/ShiftedGradient.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.CellCut.BoardMatrix

/-!
# Shifted gradient of a Jacobi--Trudi determinant

Formalizes `shields-2026-skew-ribbon-period.tex`, section "The complete scalar and its second
channel" (`lem:shifted-gradient`, `eq:shifted-gradient`).

For beta lists `X, Y` and `q ≥ 1`, with `ℛ_x` the determinant after replacing the row label `x_i`
by `x_i - q` and `𝒞_y` the determinant after replacing the column label `y_j` by `y_j + q`:
`δ_q det = ∑ ℛ_x = ∑ 𝒞_y` and `V_q det = ∑ (x_i - q) ℛ_x - ∑ y_j 𝒞_j`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewJacobiNegative Finset Function

/-- The determinant after replacing the row label `x_i` by `x_i - q`. -/
noncomputable def rowRep {s : ℕ} (q : ℕ) (X Y : Fin s → ℤ) (i : Fin s) : CompleteRing :=
  boardDet (Function.update X i (X i - q)) Y

/-- The determinant after replacing the column label `y_j` by `y_j + q`. -/
noncomputable def colRep {s : ℕ} (q : ℕ) (X Y : Fin s → ℤ) (j : Fin s) : CompleteRing :=
  boardDet X (Function.update Y j (Y j + q))

theorem rowRep_eq_det_updateRow {s : ℕ} (q : ℕ) (X Y : Fin s → ℤ) (i : Fin s) :
    rowRep q X Y i = ((boardMat X Y).updateRow i (fun j => complete (X i - q - Y j))).det := by
  unfold rowRep boardDet
  congr 1
  ext a b
  by_cases h : a = i
  · subst h; simp [boardMat]
  · simp [boardMat, Matrix.updateRow_ne h, Function.update_of_ne h]

theorem colRep_eq_det_updateCol {s : ℕ} (q : ℕ) (X Y : Fin s → ℤ) (j : Fin s) :
    colRep q X Y j = ((boardMat X Y).updateCol j (fun i => complete (X i - (Y j + q)))).det := by
  unfold colRep boardDet
  congr 1
  ext a b
  by_cases h : b = j
  · subst h; simp [boardMat]
  · simp [boardMat, Matrix.updateCol_ne h, Function.update_of_ne h]

/-- Hall derivative as the sum over row replacements. -/
theorem hallDer_boardDet_rows {s : ℕ} {q : ℕ} (hq : 1 ≤ q) (X Y : Fin s → ℤ) :
    hallDer q (boardDet X Y) = ∑ i, rowRep q X Y i := by
  unfold boardDet
  rw [derivation_det_eq_sum_updateRow]
  apply Finset.sum_congr rfl; intro i _
  rw [rowRep_eq_det_updateRow]
  congr 2
  ext j
  simp only [boardMat, Matrix.of_apply, hallDer_complete hq]
  congr 1; ring_nf

/-- Hall derivative as the sum over column replacements. -/
theorem hallDer_boardDet_cols {s : ℕ} {q : ℕ} (hq : 1 ≤ q) (X Y : Fin s → ℤ) :
    hallDer q (boardDet X Y) = ∑ j, colRep q X Y j := by
  unfold boardDet
  rw [derivation_det_eq_sum_updateCol]
  apply Finset.sum_congr rfl; intro j _
  rw [colRep_eq_det_updateCol]
  congr 2
  ext i
  simp only [boardMat, Matrix.of_apply, hallDer_complete hq]
  congr 1; ring_nf

/-- The weighted derivative of the determinant in replacement form. -/
theorem weightDer_boardDet_rep {s : ℕ} {q : ℕ} (hq : 1 ≤ q) (X Y : Fin s → ℤ) :
    weightDer q (boardDet X Y) =
      ∑ i, (((X i - q : ℤ) : ℚ)) • rowRep q X Y i -
        ∑ j, (((Y j : ℤ) : ℚ)) • colRep q X Y j := by
  have hr : ∀ i, rowRep q X Y i = ∑ j, complete (X i - Y j - q) * boardCof X Y i j := by
    intro i
    rw [rowRep_eq_det_updateRow, det_updateRow_eq_sum_cof]
    apply Finset.sum_congr rfl; intro j _
    have : X i - (q : ℤ) - Y j = X i - Y j - q := by ring
    simp only [this]; rfl
  have hc : ∀ j, colRep q X Y j = ∑ i, complete (X i - Y j - q) * boardCof X Y i j := by
    intro j
    rw [colRep_eq_det_updateCol, det_updateCol_eq_sum_cof]
    apply Finset.sum_congr rfl; intro i _
    have : X i - (Y j + q) = X i - Y j - q := by ring
    simp only [this]; rfl
  rw [weightDer_boardDet hq]
  simp only [hr, hc, Finset.smul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun j i =>
    (((Y j : ℤ) : ℚ)) • (complete (X i - Y j - q) * boardCof X Y i j)), ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro i _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro j _
  rw [← sub_smul]
  congr 1
  push_cast; ring

/-- **Shifted gradient** (`lem:shifted-gradient`, Hall part): the row and column replacement sums
agree. -/
theorem sum_rowRep_eq_sum_colRep {s : ℕ} {q : ℕ} (hq : 1 ≤ q) (X Y : Fin s → ℤ) :
    ∑ i, rowRep q X Y i = ∑ j, colRep q X Y j := by
  rw [← hallDer_boardDet_rows hq, ← hallDer_boardDet_cols hq]

end SkewRibbonPeriod
