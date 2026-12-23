/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/TwoMarkProjectionLists.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.FreeHeadNativeFlags
import SkewRestorationClock.Compensation.Comp2PairRunBoards
import SkewRestorationClock.Ribbon.WindowLists

/-! Exact equality to a neutral projection determines the literal head flags. This is the
output needed after an entering-edge run, without any special-head action theorem. -/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Words SkewRestorationClock.Compensation PowerSeries Matrix

private theorem inverse_of_projOpOf_eq {w : ℕ} {U : LambdaField⟦X⟧}
    (hU : constantCoeff U ≠ 0) {L Z : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField}
    (h : projOpOf L jtSeries U = projOpOf Z jtSeries U) : L = Z := by
  have hV : constantCoeff (jtSeries * U) ≠ 0 := by
    rw [map_mul, constantCoeff_jtSeries, one_mul]
    exact hU
  have hleft : mulMat w U * mulMat w U⁻¹ = 1 := by
    rw [← mulMat_mul, PowerSeries.mul_inv_cancel _ hU, mulMat_one]
  have hright : mulMat w (jtSeries * U) * mulMat w (jtSeries * U)⁻¹ = 1 := by
    rw [← mulMat_mul, PowerSeries.mul_inv_cancel _ hV, mulMat_one]
  have hcancel (Z' : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField) :
      mulMat w U * projOpOf Z' jtSeries U * mulMat w (jtSeries * U)⁻¹ = Z' := by
    unfold projOpOf
    calc
      _ = (mulMat w U * mulMat w U⁻¹) * Z' *
          (mulMat w (jtSeries * U) * mulMat w (jtSeries * U)⁻¹) := by simp only [Matrix.mul_assoc]
      _ = Z' := by rw [hleft, hright, one_mul, mul_one]
  exact (hcancel L).symm.trans ((congrArg (fun B => mulMat w U * B *
    mulMat w (jtSeries * U)⁻¹) h).trans (hcancel Z))

/-- The cut window has the neutral list of its reference padded inverse when their gauged
projections agree. -/
theorem headLists_eq_of_projOpOf_eq {r p w j : ℕ} (PH : Profile (r + 1))
    (hj0 : 0 < j * p) (hj : j * p + w < Prof.span PH)
    (c1 : IsCut (Prof.properPaddedInverse PH) (j * p))
    (c2 : IsCut (Prof.properPaddedInverse PH) (j * p + (w + 1)))
    {Z : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField} {CZ IZ : Finset (Fin (w + 1))}
    (hZ : IsPaddedInverse (mulMat w jtSeries) Z CZ IZ)
    (hproj : pB (Prof.span PH) (Prof.properPaddedInverse PH) (j * p) w =
      projOpOf Z jtSeries (unitU (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)) :
    headLists (wordX PH.cells) (wordY PH.cells) p w j = (IZ.image Fin.val, CZ.image Fin.val) := by
  have hL := Prof.isPaddedInverse_properPaddedInverse (P := PH)
  have hw : j * p + (w + 1) ≤ Prof.span PH + 1 := by omega
  have hU : constantCoeff (unitU (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hL.row_eq_zero 0 (Prof.properPadded_zero_notMem PH))]
    exact one_ne_zero
  change blk (projOpOf (Prof.properPaddedInverse PH) jtSeries
    (unitU (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)) (j * p) (j * p) (w + 1) = _ at hproj
  rw [blk_projOpOf _ _ _ hw c1 c2] at hproj
  have he : blk (Prof.properPaddedInverse PH) (j * p) (j * p) (w + 1) = Z :=
    inverse_of_projOpOf_eq hU hproj
  have hpad := isPaddedInverse_blk hL hw c1 c2
  rw [he] at hpad
  have eI : winSel (j * p) w hw (Finset.univ.image (Prof.properRow PH)) = IZ := by
    ext i
    exact iff_of_ite_one ((hpad.flags_right i).symm.trans (hZ.flags_right i))
  have eC : winSel (j * p) w hw (Finset.univ.image (Prof.properCol PH)) = CZ := by
    ext i
    exact iff_of_ite_one ((hpad.flags_left i).symm.trans (hZ.flags_left i))
  refine Prod.ext ?_ ?_
  · have e := (winSel_rows_map PH hw hj).symm
    rw [Finset.map_eq_image, eI] at e
    exact e
  · have e := (winSel_cols_map PH hw hj0).symm
    rw [Finset.map_eq_image, eC] at e
    exact e

end SkewRestorationClock.Grid
