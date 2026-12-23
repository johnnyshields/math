/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import SkewCoframeRigidity.RowCap.Inverse

/-!
# Component corners and caps

The inverse entries and the row extension in `eq:corner` and `lem:cap` use the
same physical complete generators, including units at index zero.
-/

namespace SkewRibbonThickening.BoundaryResponse

open Matrix
open SkewCofactorIndependence
open SkewCoframeRigidity.RowCap

variable {n m : ℕ}

/-- The actual complete function viewed in its fraction field. -/
noncomputable def completeFrac (j : ℤ) : K := toFrac (complete j)

@[simp] theorem completeFrac_zero : completeFrac 0 = 1 := by simp [completeFrac]

@[simp] theorem completeFrac_of_neg {j : ℤ} (hj : j < 0) : completeFrac j = 0 := by
  simp [completeFrac, hj]

/-- The component matrix over the physical fraction field. -/
noncomputable def componentMatrix (J : Flags n) : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  (board J.x J.y).map toFrac

@[simp] theorem componentMatrix_apply (J : Flags n) (i j : Fin (n + 1)) :
    componentMatrix J i j = completeFrac (J.x i - J.y j) := rfl

@[simp] theorem det_componentMatrix (J : Flags n) : (componentMatrix J).det = toFrac J.whole :=
  (toFrac.map_det (board J.x J.y)).symm

theorem det_componentMatrix_ne_zero (J : Flags n) : (componentMatrix J).det ≠ 0 := by
  rw [det_componentMatrix, toFrac_ne_zero]
  exact J.whole_ne_zero

/-- The corner cofactor is nonsingular by connectivity, even for unit diagonal entries. -/
theorem component_corner_minor_ne_zero (J : Flags n) :
    ((componentMatrix J).submatrix (Fin.last n).succAbove (0 : Fin (n + 1)).succAbove).det ≠ 0 := by
  have hm : ((componentMatrix J).submatrix (Fin.last n).succAbove (0 : Fin (n + 1)).succAbove) =
      (board (J.x ∘ Fin.castSucc) (J.y ∘ Fin.succ)).map toFrac := by
    ext i j
    simp only [componentMatrix, board, Matrix.submatrix_apply, Matrix.map_apply, Matrix.of_apply,
      Function.comp_apply, Fin.succAbove_last, Fin.succAbove_zero]
  rw [hm]
  change (toFrac.mapMatrix (board (J.x ∘ Fin.castSucc) (J.y ∘ Fin.succ))).det ≠ 0
  rw [← toFrac.map_det, toFrac_ne_zero]
  apply board_det_ne_zero
  · exact fun _ _ h => J.x_strictMono h
  · exact fun i j h => J.y_strictMono (show i.succ < j.succ from Nat.succ_lt_succ h)
  · exact J.adjacent

/-- The upper right inverse corner of each connected component is nonzero (`eq:corner`). -/
theorem component_corner_ne_zero (J : Flags n) : (componentMatrix J)⁻¹ 0 (Fin.last n) ≠ 0 := by
  let M := componentMatrix J
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr (det_componentMatrix_ne_zero J)
  change M⁻¹ 0 (Fin.last n) ≠ 0
  rw [M.nonsing_inv_apply hu, Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_fin_succ_eq_det_submatrix]
  exact mul_ne_zero (Units.ne_zero _) (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (component_corner_minor_ne_zero J))

/-- The cap column is exactly the column with the signed flag displaced by `-c`. -/
theorem component_updateCol (J : Flags n) (c : ℤ) :
    (componentMatrix J).updateCol 0 (fun i => completeFrac (c + J.x i)) =
      (board J.x (capCols J.y c)).map toFrac := by
  ext i j
  by_cases hj : j = 0
  · subst j
    simp [board, capCols, J.y_zero, completeFrac, add_comm]
  · simp [hj, board, capCols, completeFrac]

/-- The physical cap ratio is the inverse row contracted against the forcing column. -/
theorem cap_ratio_eq_inverse_mulVec (J : Flags n) (c : ℤ) :
    J.ratio c = ((componentMatrix J)⁻¹ *ᵥ fun i => completeFrac (c + J.x i)) 0 := by
  let M := componentMatrix J
  let b : Fin (n + 1) → K := fun i => completeFrac (c + J.x i)
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr (det_componentMatrix_ne_zero J)
  have he := congrFun (Matrix.det_smul_inv_mulVec_eq_cramer M b hu) 0
  change M.det * (M⁻¹ *ᵥ b) 0 = Matrix.cramer M b 0 at he
  rw [Matrix.cramer_apply, show M.updateCol 0 b = _ from component_updateCol J c] at he
  change M.det * (M⁻¹ *ᵥ b) 0 = (toFrac.mapMatrix (board J.x (capCols J.y c))).det at he
  rw [← toFrac.map_det, show M.det = _ from det_componentMatrix J] at he
  change toFrac (J.cap c) / toFrac J.whole = (M⁻¹ *ᵥ b) 0
  apply (div_eq_iff (toFrac_ne_zero.mpr J.whole_ne_zero)).2
  simpa only [Flags.cap, mul_comm] using he.symm

/-- Inverse-row cap contractions of distinct normalized components cannot agree. -/
theorem cap_response_ne (J : Flags n) (J' : Flags m) {c : ℤ} (hc : 0 < c)
    (h : ¬ J.SameFlags J') :
    ((componentMatrix J)⁻¹ *ᵥ fun i => completeFrac (c + J.x i)) 0 ≠
      ((componentMatrix J')⁻¹ *ᵥ fun i => completeFrac (c + J'.x i)) 0 := by
  rw [← cap_ratio_eq_inverse_mulVec, ← cap_ratio_eq_inverse_mulVec]
  exact fun he => h (J.ratio_injective J' hc he)

/-- The scalar complement after adding the first grid row cannot vanish:
the cap ratio necessarily uses its top generator, above the scalar index `a`. -/
theorem cap_complement_ne_zero (J : Flags n) {a : ℤ} (ha : 0 < a) :
    completeFrac a - J.ratio a ≠ 0 := by
  intro he
  have hs : toFrac (complete a) / toFrac (1 : CompleteRing) = J.ratio a := by
    simpa only [map_one, div_one, completeFrac] using sub_eq_zero.mp he
  have hv := (J.ratio_largest_dependent_index ha).1 _ _ one_ne_zero hs
  rw [MvPolynomial.vars_one, Finset.union_empty, mem_vars_complete_iff,
    J.capTopIndex_val a ha] at hv
  have hlast := J.x_zero_pos.trans_le (J.x_strictMono.monotone (Fin.zero_le (Fin.last n)))
  omega

end SkewRibbonThickening.BoundaryResponse
