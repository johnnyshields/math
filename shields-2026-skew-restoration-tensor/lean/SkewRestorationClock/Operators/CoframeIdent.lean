/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/CoframeIdent.lean (incident-end signal or its nonvanishing support)
import SkewRestorationClock.Operators.CoframeBridge
import SkewRestorationClock.Operators.ChiDet

/-!
# `U_B` is the coframe of the diagram

Formalizes `shields-2026-skew-restoration-clock.tex`, «The two readings of the Jacobi--Trudi
determinant» (`sec:clock`: "the available coefficients of `U_B`, `V_B` at `1, …, m-1` recover all
`m-1` letters").

Over `K = Frac Λ` with the letters `h_k` (and `h_0 = 1`, i.e. the coherent unit `ϑ = 1`), the
native coefficients of `U_B = 1 - L_B H` at the selected columns are the coframe coefficients
`-T⁻¹ (H_i)_{i ∈ I_A}` of the coframe library (`coeff_unitU_eq_coframeVec`).  In particular `U_B`
is the coframe `G` and `V_B = H U_B` has the numerator `P = [H G]_{<m}` as its low part.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing SkewCofactorIndependence SkewCoframeRigidity.Coframe PowerSeries Matrix

namespace Prof

variable {n : ℕ} (P : Profile n)

/-- The letters `h_k ∈ K`, `h_0 = 1`. -/
noncomputable def letters : ℕ → LambdaField := fun k => coeff k jtSeries

theorem letterOf_letters (z : ℤ) :
    letterOf (letters) z = algebraMap Lambda LambdaField (hh z) := by
  unfold letterOf letters
  by_cases hz : z < 0
  · simp [hz, hh_of_neg hz]
  · simp only [hz, if_false, jtSeries, coeff_mk]
    congr 2
    exact Int.toNat_of_nonneg (not_lt.mp hz)

theorem properMatrixOf_letters :
    properMatrixOf letters (toBeta P) =
      Matrix.of fun i j => mulMat (span P) jtSeries (properRow P i) (properCol P j) := by
  ext i j
  simp only [properMatrixOf, Matrix.of_apply, letterOf_letters]
  have := mulMat_jtSeries_rowIdx_colIdx P i.succ j.castSucc
  exact this.symm

theorem topVecOf_letters :
    topVecOf letters (toBeta P) = fun i => mulMat (span P) jtSeries (properRow P i) 0 := by
  ext i
  simp only [topVecOf, letterOf_letters]
  have := mulMat_jtSeries_rowIdx_colIdx P i.succ (Fin.last n)
  rw [colIdx_last] at this
  simpa [toBeta, P.zeta_last, properRow] using this.symm

/-- **`U_B` is the coframe**: the coefficient of `U_B` at the selected column `ζ_j` is the `j`-th
native coframe coefficient `-(T⁻¹ (H_i))_j`. -/
theorem coeff_unitU_eq_coframeVec (j : Fin n) :
    coeff (properCol P j : ℕ) (unitU (span P) (properPaddedInverse P) jtSeries) =
      coframeVecOf letters (toBeta P) j := by
  have hL := isPaddedInverse_properPaddedInverse P
  have hj0 : (properCol P j : Fin (span P + 1)) ≠ 0 := fun h =>
    properPadded_zero_notMem P (by rw [← h]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j))
  have h1 : coeff (properCol P j : ℕ) (unitU (span P) (properPaddedInverse P) jtSeries) =
      borderU (mulMat (span P) jtSeries) (properPaddedInverse P) 0 (properCol P j) := by
    rw [borderU_eq_unitU]; rfl
  rw [h1]
  simp only [borderU, Pi.sub_apply, Matrix.mulVec, dotProduct, Pi.single_apply, hj0, if_false,
    zero_sub]
  unfold coframeVecOf
  rw [properMatrixOf_letters, topVecOf_letters]
  simp only [Pi.neg_apply, Matrix.mulVec, dotProduct]
  congr 1
  have hin : ∑ i, properPaddedInverse P (properCol P j) i * mulMat (span P) jtSeries i 0 =
      ∑ i', properPaddedInverse P (properCol P j) (properRow P i') *
        mulMat (span P) jtSeries (properRow P i') 0 := by
    rw [← Finset.sum_image (f := fun i => properPaddedInverse P (properCol P j) i *
      mulMat (span P) jtSeries i 0) (s := Finset.univ) (g := properRow P)
      (fun a _ b _ h => properRow_injective P h)]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    rw [hL.col_eq_zero _ i hi, zero_mul]
  rw [hin]
  refine Finset.sum_congr rfl fun i' _ => ?_
  have := paddedInv_apply_select (mulMat (span P) jtSeries) (properRow P) (properCol P)
    (properRow_injective P) (properCol_injective P) j i'
  change properPaddedInverse P (properCol P j) (properRow P i') * _ = _
  rw [show properPaddedInverse P (properCol P j) (properRow P i') = _ from this]

theorem seriesOf_letters : seriesOf letters = jtSeries := by
  ext k; simp [seriesOf, letters]

theorem colPos_toBeta (j : Fin n) :
    colPos (toBeta P) j = ((properCol P j : Fin (span P + 1)) : ℕ) := by
  simp [colPos, toBeta, properCol, colIdx, P.zeta_last]

/-- **`U_B` is the coframe `G`**: the coefficients of `U_B` and of the coframe agree through degree
`m`. -/
theorem coeff_unitU_eq_coframeOf (k : Fin (span P + 1)) :
    coeff (k : ℕ) (unitU (span P) (properPaddedInverse P) jtSeries) =
      coeff (k : ℕ) (coframeOf letters (toBeta P) : PowerSeries LambdaField) := by
  have hG : (coframeOf letters (toBeta P)) =
      uniPoly (coframeVecOf letters (toBeta P)) (colPos (toBeta P)) := rfl
  rw [hG, Polynomial.coeff_coe]
  by_cases hk0 : (k : ℕ) = 0
  · rw [hk0]
    have := unitU_zero P
    rw [coeff_zero_eq_constantCoeff_apply, this]
    simp only [uniPoly_coeff, if_true]
    rw [Finset.sum_eq_zero, add_zero]
    intro j _
    rw [if_neg (colPos_pos (toBeta P) j).ne']
  · by_cases hk : ∃ j : Fin n, ((properCol P j : Fin (span P + 1)) : ℕ) = k
    · obtain ⟨j, hj⟩ := hk
      rw [← hj, coeff_unitU_eq_coframeVec, ← colPos_toBeta,
        uniPoly_coeff_apply _ _ (colPos_injective (toBeta P)) (colPos_pos (toBeta P))]
    · rw [uniPoly_coeff_of_ne _ _ _ (Nat.pos_of_ne_zero hk0) (fun j hj => hk ⟨j, by
        rw [← colPos_toBeta]; exact hj⟩)]
      refine unitU_support P (k := k) (fun h => hk0 (by rw [h]; rfl)) ?_
      intro h
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
      exact hk ⟨j, by rw [hj]⟩

/-- **The low part of `V_B = H U_B` is the numerator `P = [H G]_{<m}`** of the coframe. -/
theorem coeff_valueV_eq_numeratorOf {i : ℕ} (hi : i < span P) :
    coeff i (valueV (span P) (properPaddedInverse P) jtSeries) =
      (numeratorOf letters (toBeta P)).coeff i := by
  unfold numeratorOf
  rw [PowerSeries.coeff_trunc, span_toBeta, if_pos hi, seriesOf_letters, valueV]
  exact coeff_mul_congr (B := i + 1) (fun _ _ => rfl)
    (fun k hk => coeff_unitU_eq_coframeOf P ⟨k, by omega⟩) (by omega)

end Prof

end SkewRestorationClock.Operators
