/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/ChiDet.lean (proper square)
import SkewRestorationClock.Operators.Diagram
import SkewRestorationClock.Operators.Bordered
import SkewRestorationClock.Operators.SelectionInv
import SkewRestorationClock.Operators.Chi

/-!
# `[z^m] V_B = χ_B` and the facts on `U_B`, `V_B`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The two readings of the Jacobi--Trudi
determinant» (`sec:clock`: "`U_B(0) = 1`, `U_B` is supported on `Y_B`, `V_B` vanishes at the proper
rows, and `[z^m] V_B = χ_B`; the last equality is the Schur complement").

For the profile `P` of a connected diagram, with `L` the padded inverse of the proper square and
`χ = [z^m] V` (`V = H U`, `U = 1 - L H`):

* `Prof.det_full_eq`: `det (h_{ξ_i - ζ_j}) = (-1)^n det (h_{ξ_{i+1} - ζ_j}) · χ` — the bordered
  determinant formula applied to the full and proper squares;
* `Prof.unitU_zero`, `Prof.unitU_support`, `Prof.valueV_proper`: `U(0) = 1`, `U` is supported on the
  selected columns together with `0`, and `V` vanishes at the proper rows.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing PowerSeries Matrix

namespace Prof

variable {n : ℕ} (P : Profile n)

/-- `U_B(0) = 1`. -/
theorem unitU_zero : constantCoeff (unitU (span P) (properPaddedInverse P) jtSeries) = 1 :=
  constantCoeff_unitU _ _ ((isPaddedInverse_properPaddedInverse P).row_eq_zero 0
    (properPadded_zero_notMem P))

/-- `U_B` is supported on the selected columns `Y_B` (with `0`): the coefficient at any other
degree vanishes. -/
theorem unitU_support {k : Fin (span P + 1)} (hk0 : k ≠ 0)
    (hk : k ∉ Finset.univ.image (properCol P)) :
    coeff (k : ℕ) (unitU (span P) (properPaddedInverse P) jtSeries) = 0 := by
  have hL := isPaddedInverse_properPaddedInverse P
  have h1 : coeff (k : ℕ) (unitU (span P) (properPaddedInverse P) jtSeries) =
      coeffVec (span P) (unitU (span P) (properPaddedInverse P) jtSeries) k := rfl
  rw [h1, ← borderU_eq_unitU]
  simp only [borderU, Pi.sub_apply, Matrix.mulVec, dotProduct]
  have : ∀ i, properPaddedInverse P k i = 0 := fun i => hL.row_eq_zero k hk i
  simp [this, Pi.single_apply, hk0]

/-- `V_B` vanishes at the proper rows. -/
theorem valueV_proper (i : Fin n) :
    coeff (properRow P i : ℕ) (valueV (span P) (properPaddedInverse P) jtSeries) = 0 :=
  coeff_valueV_of_mem (isPaddedInverse_properPaddedInverse P) (Finset.mem_image_of_mem _
    (Finset.mem_univ i))

/-- The full matrix `F = (M_H[ξ_i, ζ_j])`. -/
noncomputable def fullMat : Matrix (Fin (n + 1)) (Fin (n + 1)) LambdaField :=
  Matrix.of fun i j => mulMat (span P) jtSeries (rowIdx P i) (colIdx P j)

theorem fullMat_submatrix :
    (fullMat P).submatrix Fin.succ Fin.castSucc =
      Matrix.of fun i j => mulMat (span P) jtSeries (properRow P i) (properCol P j) := rfl

theorem det_fullMat : (fullMat P).det = algebraMap Lambda LambdaField P.schur := by
  rw [← det_fullSquare, fullPairing, det_squareOf_selectEquiv]
  rfl

theorem det_proper_mat :
    ((fullMat P).submatrix Fin.succ Fin.castSucc).det =
      algebraMap Lambda LambdaField (jtMatrix (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc)).det := by
  rw [← det_properSquare, properPairing, det_squareOf_selectEquiv]
  rfl

/-- **`χ_B` is the Schur complement**: `borderChi` of the proper padded inverse is the Schur
complement `F_{0,n} - F_{0,·} P⁻¹ F_{·,n}` of the full matrix. -/
theorem borderChi_eq_schur :
    borderChi (mulMat (span P) jtSeries) (properPaddedInverse P) 0 (Fin.last (span P)) =
      (fullMat P) 0 (Fin.last n) - (fun j : Fin n => (fullMat P) 0 j.castSucc) ⬝ᵥ
        (((fullMat P).submatrix Fin.succ Fin.castSucc)⁻¹ *ᵥ
          fun i : Fin n => (fullMat P) i.succ (Fin.last n)) := by
  have hL := isPaddedInverse_properPaddedInverse P
  unfold borderChi
  have h1 : (fullMat P) 0 (Fin.last n) = mulMat (span P) jtSeries (Fin.last (span P)) 0 := by
    simp [fullMat, rowIdx_zero, colIdx_last]
  rw [h1]
  congr 1
  simp only [dotProduct, Matrix.mulVec]
  rw [sum_over_selection (properRow P) (properCol P) (properRow_injective P) (properCol_injective P)
    (properPaddedInverse P) hL.row_eq_zero hL.col_eq_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have := paddedInv_apply_select (mulMat (span P) jtSeries) (properRow P) (properCol P)
    (properRow_injective P) (properCol_injective P) j i
  change properPaddedInverse P (properCol P j) (properRow P i) * _ = _
  rw [show properPaddedInverse P (properCol P j) (properRow P i) = _ from this, fullMat_submatrix]
  congr 1
  simp [fullMat, properRow, colIdx_last]

/-- **The determinant relation**: `s_B = (-1)^n · det(proper square) · χ_B`, `χ_B = [z^m] V_B`. -/
theorem det_full_eq :
    algebraMap Lambda LambdaField P.schur =
      (-1) ^ n * algebraMap Lambda LambdaField
          (jtMatrix (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc)).det *
        coeff (span P) (valueV (span P) (properPaddedInverse P) jtSeries) := by
  have hP : IsUnit ((fullMat P).submatrix Fin.succ Fin.castSucc).det := by
    rw [det_proper_mat, ← det_properSquare]
    exact isUnit_iff_ne_zero.mpr (det_properSquare_ne_zero P)
  rw [← det_fullMat, det_bordered (fullMat P) hP, det_proper_mat, ← borderChi_eq_schur,
    borderChi_eq_coeff]

end Prof

end SkewRestorationClock.Operators
