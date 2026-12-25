/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-coframe-rigidity/lean/SkewCoframeRigidity/Exchange/Minors/Vector.lean (the cited common cut window of the coframe paper)
import SkewCoframeRigidity.Exchange.Minors.Field

/-!
# The generic kernel vector and the letters it determines

Formalizes `shields-2026-skew-coframe-rigidity.tex`, `thm:finite-exchange`: on the hypersurface
`f = 0` the generic causal matrix `L_{X_A,Y_A}` has a kernel vector `P` supported on `Y_A` with
`P_0 = 1`; with `Q = LP / L_{00}`, the letters `h = Q / P (mod z^{M+1})` specialize, under the
Toeplitz map to the function field of the graph, to the letters of the generic point.  Sorry-free.
-/

namespace SkewCoframeRigidity.Exchange

open SkewCofactorIndependence SkewCoframeRigidity.Coframe Polynomial
open scoped Polynomial Matrix

variable {n : ℕ} (S : Setting n)

/-- The matrix `L_{X_A,Y_A}` over the localization. -/
noncomputable def NL : Matrix (Fin (n + 1)) (Fin (n + 1)) (LR S) :=
  (rho S).mapMatrix (causalMat (genSigma S) S.M S.A)

theorem NL_apply (i j : Fin (n + 1)) :
    NL S i j = rho S (genericL (genSigma S) S.M (S.A.row i).toNat (S.A.col j).toNat) := rfl

theorem det_NL : (NL S).det = 0 := by
  unfold NL
  rw [← RingHom.map_det]
  change rho S (minorOf (genericL (genSigma S) S.M) S.A) = 0
  exact rho_fA S

theorem isUnit_det_NL_proper : IsUnit ((NL S).submatrix Fin.succ Fin.castSucc).det := by
  have : (NL S).submatrix Fin.succ Fin.castSucc =
      (rho S).mapMatrix ((causalMat (genSigma S) S.M S.A).submatrix Fin.succ Fin.castSucc) := rfl
  rw [this, ← RingHom.map_det]
  exact isUnit_rho_pm S

theorem exists_vL : ∃ v : Fin (n + 1) → LR S, v (Fin.last n) = 1 ∧ NL S *ᵥ v = 0 :=
  exists_kernel (NL S) (isUnit_det_NL_proper S) (det_NL S)

/-- The generic kernel vector. -/
noncomputable def vL : Fin (n + 1) → LR S := (exists_vL S).choose

theorem vL_last : vL S (Fin.last n) = 1 := (exists_vL S).choose_spec.1

theorem NL_mulVec_vL : NL S *ᵥ vL S = 0 := (exists_vL S).choose_spec.2

/-- The entries of the generic causal matrix on all indices. -/
noncomputable def Lf (x y : ℕ) : LR S := rho S (genericL (genSigma S) S.M x y)

theorem Lf_eq_zero_of_lt {x y : ℕ} (h : x < y) : Lf S x y = 0 := by
  unfold Lf genericL
  rw [ite_eq_right (by omega), map_zero]

/-- The inverse of `L_{00}`. -/
noncomputable def l0inv : LR S := ↑((isUnit_rho_l0 S).unit⁻¹)

theorem l0inv_mul : l0inv S * Lf S 0 0 = 1 := by
  have : Lf S 0 0 = rho S (l0 S) := rfl
  rw [this]
  exact (isUnit_rho_l0 S).unit.inv_mul

/-- The polynomial `P = 1 + ∑_{s ∈ S_A} P_s z^s`. -/
noncomputable def Ppoly : (LR S)[X] := uniPoly (fun j : Fin n => vL S j.castSucc) (colPos S.A)

/-- The coefficients of `Q = L P / L_{00}`. -/
noncomputable def Qvec (x : ℕ) : LR S :=
  l0inv S * ∑ b : Fin (n + 1), Lf S x (S.A.col b).toNat * vL S b

/-- The letters `h = Q / P (mod z^{M+1})`. -/
noncomputable def hL (k : ℕ) : LR S :=
  PowerSeries.coeff k (PowerSeries.mk (Qvec S) * PowerSeries.invOfUnit (Ppoly S : PowerSeries (LR S)) 1)

theorem constantCoeff_Ppoly : PowerSeries.constantCoeff (Ppoly S : PowerSeries (LR S)) = 1 :=
  constantCoeff_uniPoly _ _ (colPos_pos S.A)

theorem mk_hL_mul_Ppoly :
    PowerSeries.mk (hL S) * (Ppoly S : PowerSeries (LR S)) = PowerSeries.mk (Qvec S) := by
  have h1 : PowerSeries.mk (hL S) = PowerSeries.mk (Qvec S) *
      PowerSeries.invOfUnit (Ppoly S : PowerSeries (LR S)) 1 := by
    ext k; simp [hL]
  rw [h1, mul_assoc, mul_comm (PowerSeries.invOfUnit _ 1),
    PowerSeries.mul_invOfUnit _ 1 (by rw [constantCoeff_Ppoly]; rfl), mul_one]

theorem Qvec_row (i : Fin (n + 1)) : Qvec S (S.A.row i).toNat = 0 := by
  unfold Qvec
  have := congrFun (NL_mulVec_vL S) i
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this
  rw [show (∑ b, Lf S (S.A.row i).toNat (S.A.col b).toNat * vL S b) = 0 from this, mul_zero]

theorem Qvec_zero : Qvec S 0 = 1 := by
  unfold Qvec
  rw [Finset.sum_eq_single (Fin.last n)]
  · rw [S.normalized_A, vL_last, mul_one]
    simpa using l0inv_mul S
  · intro b _ hb
    have hlt : b < Fin.last n := Fin.lt_last_iff_ne_last.mpr hb
    have := S.A.col_strictAnti hlt
    rw [S.normalized_A] at this
    rw [Lf_eq_zero_of_lt S (by omega), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem hL_zero : hL S 0 = 1 := by
  unfold hL
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, PowerSeries.constantCoeff_invOfUnit]
  have : PowerSeries.constantCoeff (PowerSeries.mk (Qvec S)) = Qvec S 0 := by simp
  rw [this, Qvec_zero]
  simp

section Specialization

theorem eps_mapMatrix : (eps S).mapMatrix (causalMat (genSigma S) S.M S.A) =
    fullMatrixOf (genericPoint S).h S.A := by
  have h1 := toeplitzHom_causalMat (genSigma S) S.M S.A S.normalized_A
    (show span S.A ≤ S.M from le_rfl)
  refine Matrix.ext fun i j => ?_
  have h2 := congrFun (congrFun h1 i) j
  have h3 := congrFun (congrFun (mapMatrix_fullMatrixOf (genericPoint S).h S.A) i) j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply] at h2 h3 ⊢
  rw [← h3, ← h2]
  rfl

theorem tau_mapMatrix_NL : (tau S).mapMatrix (NL S) = fullMatrixOf (genericPoint S).h S.A := by
  rw [← eps_mapMatrix]
  refine Matrix.ext fun i j => ?_
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, NL_apply]
  exact tau_rho S _

theorem tau_vL : (fun b => tau S (vL S b)) = kerVec (genericPoint S).h S.A := by
  have hT := (genericPoint S).properDet_ne_zero (Or.inl rfl : S.IsMember S.A)
  have h0 : fullMatrixOf (genericPoint S).h S.A *ᵥ (fun b => tau S (vL S b)) = 0 := by
    rw [← tau_mapMatrix_NL]
    funext i
    have := RingHom.map_mulVec (tau S) (NL S) (vL S) i
    rw [NL_mulVec_vL, Pi.zero_apply, map_zero] at this
    exact this.symm
  have := eq_smul_kerVec (genericPoint S).h S.A hT _ h0
  rw [this]
  simp [vL_last]

theorem tau_Ppoly : (Ppoly S).map (tau S) = coframeOf (genericPoint S).h S.A := by
  unfold Ppoly
  rw [uniPoly_map, coframeOf_eq_uniPoly]
  congr 1
  funext j
  have := congrFun (tau_vL S) j.castSucc
  rw [this]
  simp [kerVec, coframeVecOf]

theorem tau_Lf (x y : ℕ) : tau S (Lf S x y) =
    if y ≤ x ∧ x ≤ S.M then (genericPoint S).h (x - y) else 0 := by
  unfold Lf
  rw [tau_rho]
  unfold eps
  simp only [RingHom.comp_apply]
  change evalLetters (genericPoint S).h (toeplitzHom (genSigma S) S.M _) = _
  rw [toeplitzHom_genericL]
  split_ifs
  · simp [evalLetters]
  · simp

theorem tau_l0inv : tau S (l0inv S) = 1 := by
  have h1 := congrArg (tau S) (l0inv_mul S)
  rw [map_mul, map_one, tau_Lf] at h1
  simpa [(genericPoint S).h_zero, Nat.zero_le] using h1

theorem tau_Qvec {x : ℕ} (hx : x ≤ S.M) : tau S (Qvec S x) =
    PowerSeries.coeff x (PowerSeries.mk (genericPoint S).h *
      (coframeOf (genericPoint S).h S.A : PowerSeries (GenField S))) := by
  unfold Qvec
  rw [map_mul, tau_l0inv, one_mul, map_sum, coframeOf_eq_uniPoly, coeff_series_mul_uniPoly,
    Fin.sum_univ_castSucc]
  simp only [map_mul, tau_Lf]
  have hv := tau_vL S
  have h1 : ∀ j : Fin n, tau S (vL S j.castSucc) = coframeVecOf (genericPoint S).h S.A j :=
    fun j => by
      have := congrFun hv j.castSucc
      rw [this]; simp [kerVec, coframeVecOf]
  rw [add_comm]
  congr 1
  · rw [S.normalized_A, vL_last]
    simp [hx]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [h1 j, col_castSucc_eq S.A S.normalized_A j]
    simp only [Int.toNat_natCast]
    unfold letterOf
    by_cases hc : colPos S.A j ≤ x
    · rw [ite_eq_left ⟨hc, hx⟩, ite_eq_right (by omega)]
      simp only [mul_comm]
      congr 2
      omega
    · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      simp

theorem tau_hL {k : ℕ} (hk : k ≤ S.M) : tau S (hL S k) = (genericPoint S).h k := by
  set Ug : PowerSeries (GenField S) := (coframeOf (genericPoint S).h S.A : PowerSeries (GenField S))
    with hUg
  have hc : PowerSeries.constantCoeff Ug ≠ 0 := by
    rw [hUg, constantCoeff_coframeOf]; exact one_ne_zero
  have h1 := congrArg (PowerSeries.map (tau S)) (mk_hL_mul_Ppoly S)
  rw [map_mul, ← Polynomial.polynomial_map_coe, tau_Ppoly] at h1
  have h2 : PowerSeries.map (tau S) (PowerSeries.mk (hL S)) = PowerSeries.mk fun k => tau S (hL S k) := by
    ext k; simp
  have h3 : PowerSeries.map (tau S) (PowerSeries.mk (Qvec S)) =
      PowerSeries.mk fun k => tau S (Qvec S k) := by
    ext k; simp
  rw [h2, h3] at h1
  have e1 : PowerSeries.coeff k ((PowerSeries.mk fun k => tau S (Qvec S k)) * Ug⁻¹) =
      PowerSeries.coeff k ((PowerSeries.mk (genericPoint S).h * Ug) * Ug⁻¹) :=
    coeff_mul_congr _ _ _ k fun j hj => by
      rw [PowerSeries.coeff_mk]
      exact tau_Qvec S (by omega)
  rw [← h1, mul_assoc, PowerSeries.mul_inv_cancel _ hc, mul_one] at e1
  rw [mul_assoc, PowerSeries.mul_inv_cancel _ hc, mul_one] at e1
  simpa using e1

end Specialization

end SkewCoframeRigidity.Exchange
