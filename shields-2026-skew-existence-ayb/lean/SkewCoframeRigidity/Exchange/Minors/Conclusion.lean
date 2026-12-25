/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-coframe-rigidity/lean/SkewCoframeRigidity/Exchange/Minors/Conclusion.lean (the cited common cut window of the coframe paper)
import SkewCoframeRigidity.Exchange.Minors.FPoint
import SkewCoframeRigidity.Exchange.Flags
import SkewCoframeRigidity.Exchange.BetaAction
import SkewCoframeRigidity.Exchange.Inclusive
import SkewCoframeRigidity.Exchange.Commutant

/-!
# Equality of the generic causal minors

Formalizes `shields-2026-skew-coframe-rigidity.tex`, `thm:finite-exchange`, `eq:exchange-minors`.
At the generic point of `f = det L_{X_A,Y_A} = 0`, the kernel vector `P` of `L_{X_A,Y_A}` is the
coframe `U_A` of a point of the graph and `Q = L P / L_{00}` is `V_A`.  The generic causal matrix
commutes with `β(S)`, so `β(S) P = U_B` is a kernel vector of `L_{X_B,Y_B}`.  Hence `f` divides
`det L_{X_B,Y_B}`; both are homogeneous of degree `r` and specialize to the same coherent
determinant, so the quotient is one.  Sorry-free.
-/

namespace SkewCoframeRigidity.Exchange

open SkewCofactorIndependence SkewCoframeRigidity.Coframe Polynomial
open scoped Polynomial Matrix

variable {n : ℕ} (S : Setting n)

/-- The entries of the generic causal matrix at the generic point of the hypersurface. -/
noncomputable def LF (x y : ℕ) : FF S := algebraMap (LR S) (FF S) (Lf S x y)

theorem kerVec_fPoint : kerVec (fPoint S).h S.A =
    fun b => algebraMap (LR S) (FF S) (vL S b) := by
  funext b
  refine Fin.lastCases ?_ (fun j => ?_) b
  · simp [kerVec, vL_last]
  · have := congrFun (coframeVecOf_hF S) j
    simp only [kerVec, Fin.snoc_castSucc]
    exact this

theorem coeff_fPoint_mul_U (x : ℕ) :
    PowerSeries.coeff x (PowerSeries.mk (fPoint S).h * ((fPoint S).U S.A : PowerSeries (FF S))) =
      algebraMap (LR S) (FF S) (Qvec S x) := by
  unfold Point.U
  rw [coframeOf_eq_uniPoly]
  have e : (fPoint S).h = hF S := rfl
  rw [e, coframeVecOf_hF]
  have h2 : uniPoly (fun j : Fin n => algebraMap (LR S) (FF S) (vL S j.castSucc))
      (colPos S.A) = (Ppoly S).map (algebraMap (LR S) (FF S)) := by
    unfold Ppoly; rw [uniPoly_map]
  rw [h2, Polynomial.polynomial_map_coe]
  have h3 : PowerSeries.mk (hF S) * PowerSeries.map (algebraMap (LR S) (FF S))
      (Ppoly S : PowerSeries (LR S)) =
      PowerSeries.map (algebraMap (LR S) (FF S))
        (PowerSeries.mk (hL S) * (Ppoly S : PowerSeries (LR S))) := by
    rw [map_mul]
    congr 1
  rw [h3, mk_hL_mul_Ppoly, PowerSeries.coeff_map, PowerSeries.coeff_mk]

theorem LF_mul_U {x : ℕ} (hx : x ≤ S.M) :
    ∑ y ∈ Finset.range (S.M + 1), LF S x y * ((fPoint S).U S.A).coeff y =
      LF S 0 0 * ((fPoint S).V S.A).coeff x := by
  have hV := (fPoint S).coeff_V S.A hx
  rw [Polynomial.coeff_coe] at hV
  rw [← (fPoint S).sum_col_U (Or.inl rfl : S.IsMember S.A), kerVec_fPoint, hV,
    coeff_fPoint_mul_U]
  unfold Qvec LF
  simp only [map_mul, map_sum]
  rw [← mul_assoc, ← map_mul, mul_comm (Lf S 0 0), l0inv_mul, map_one, one_mul]

/-- The generic causal matrix at the generic point of the hypersurface. -/
noncomputable def Lmat : Matrix (Fin (S.M + 1)) (Fin (S.M + 1)) (FF S) :=
  Matrix.of fun x y => LF S x.val y.val

theorem LF_shift {j : ℕ} (hj : j ∈ genSigma S) (x y : ℕ) (hx : x + j ≤ S.M) :
    LF S (x + j) (y + j) = LF S x y := by
  unfold LF Lf
  rw [genericL_shift _ _ hj x y hx]

theorem LF_causal {x y : ℕ} (h : x < y) : LF S x y = 0 := by
  unfold LF; rw [Lf_eq_zero_of_lt S h, map_zero]

theorem Lmat_comm_betaOp : Lmat S * betaOp (fPoint S) = betaOp (fPoint S) * Lmat S := by
  have hcomm : ∀ j ∈ genSigma S, Lmat S * shiftMat S.M (FF S) ^ j =
      shiftMat S.M (FF S) ^ j * Lmat S := by
    intro j hj
    rw [comm_shift_iff (Lmat S) (fun x y hxy => LF_causal S (by exact_mod_cast hxy))]
    intro x y hx hy
    have e : ∀ a b : ℕ, a ≤ S.M → b ≤ S.M → extendNat (Lmat S) a b = LF S a b := by
      intro a b ha hb
      unfold extendNat
      rw [dite_eq_left ⟨by omega, by omega⟩]
      rfl
    rw [e _ _ (by omega) (by omega), e _ _ (by omega) (by omega), LF_shift S hj x y hx]
  unfold betaOp
  apply commutes_betaOpOf (genSigma S) (Lmat S) _ hcomm
  intro j hj1 hjM hne
  have : j ∈ (fPoint S).sigma := by
    simp only [Point.sigma, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hj1, hjM⟩, hne⟩
  rw [(fPoint S).sigma_eq_generic] at this
  exact this

theorem Lmat_mulVec_U_B (x : Fin (S.M + 1)) :
    (Lmat S *ᵥ fun y : Fin (S.M + 1) => ((fPoint S).U S.B).coeff y.val) x =
      LF S 0 0 * ((fPoint S).V S.B).coeff x.val := by
  set p := fPoint S with hp
  set uA : Fin (S.M + 1) → FF S := fun y => (p.U S.A).coeff y.val with huA
  set uB : Fin (S.M + 1) → FF S := fun y => (p.U S.B).coeff y.val with huB
  set vA : Fin (S.M + 1) → FF S := fun y => (p.V S.A).coeff y.val with hvA
  set vB : Fin (S.M + 1) → FF S := fun y => (p.V S.B).coeff y.val with hvB
  have h1 : Lmat S *ᵥ uA = LF S 0 0 • vA := by
    funext y
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Lmat, Matrix.of_apply, huA,
      hvA]
    rw [Fin.sum_univ_eq_sum_range (fun z => LF S y.val z * (p.U S.A).coeff z) (S.M + 1)]
    exact LF_mul_U S (by have := y.2; omega)
  have h2 : uB = betaOp p *ᵥ uA := by
    funext y
    unfold betaOp
    rw [betaOpOf_mulVec p.beta (p.U S.A) y]
    exact p.inclusive.2.1 y.val
  have h3 : vB = betaOp p *ᵥ vA := by
    funext y
    unfold betaOp
    rw [betaOpOf_mulVec p.beta (p.V S.A) y]
    exact (p.inclusive.2.2.1 y.val (by have := y.2; omega))
  have h4 : Lmat S *ᵥ uB = LF S 0 0 • vB := by
    rw [h2, Matrix.mulVec_mulVec, Lmat_comm_betaOp, ← Matrix.mulVec_mulVec, h1, h3,
      Matrix.mulVec_smul]
  exact congrFun h4 x

theorem rho_minor_B : rho S (minorOf (genericL (genSigma S) S.M) S.B) = 0 := by
  set p := fPoint S with hp
  have hBm : S.IsMember S.B := Or.inr rfl
  let f : CR S →+* FF S := (algebraMap (LR S) (FF S)).comp (rho S)
  have hmat : f.mapMatrix (causalMat (genSigma S) S.M S.B) =
      Matrix.of fun i j : Fin (n + 1) => LF S (S.B.row i).toNat (S.B.col j).toNat := rfl
  have hdet : (Matrix.of fun i j : Fin (n + 1) => LF S (S.B.row i).toNat (S.B.col j).toNat).det
      = f (minorOf (genericL (genSigma S) S.M) S.B) := by
    rw [← hmat, minorOf_eq_det, RingHom.map_det]
  have hker : (Matrix.of fun i j : Fin (n + 1) => LF S (S.B.row i).toNat (S.B.col j).toNat) *ᵥ
      kerVec p.h S.B = 0 := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    rw [p.sum_col_U hBm (fun y => LF S (S.B.row i).toNat y)]
    have hx : (S.B.row i).toNat < S.M + 1 := by
      have hM := hBm.span_eq
      have hDn := hBm.normalized
      have := S.B.row_strictAnti.antitone (Fin.zero_le i)
      have := Coframe.row_zero_eq S.B hDn
      omega
    have := Lmat_mulVec_U_B S ⟨(S.B.row i).toNat, hx⟩
    simp only [Matrix.mulVec, dotProduct, Lmat, Matrix.of_apply] at this
    rw [Fin.sum_univ_eq_sum_range (fun z => LF S (S.B.row i).toNat z * (p.U S.B).coeff z)
      (S.M + 1)] at this
    rw [this, p.V_row_eq_zero hBm i, mul_zero]
  have hne : kerVec p.h S.B ≠ 0 := by
    intro h0
    have := congrFun h0 (Fin.last n)
    simp [kerVec] at this
  have := (Matrix.exists_mulVec_eq_zero_iff).mp ⟨_, hne, hker⟩
  rw [hdet] at this
  exact (map_eq_zero_iff _ ((IsFractionRing.injective (LR S) (FF S)))).mp this

/-- `eq:exchange-minors` at the generic point. -/
theorem minors_eq_generic :
    minorOf (genericL (genSigma S) S.M) S.A = minorOf (genericL (genSigma S) S.M) S.B := by
  obtain ⟨u, hu⟩ := fA_dvd_of_rho_eq_zero S (rho_minor_B S)
  set fB := minorOf (genericL (genSigma S) S.M) S.B with hfB
  have hσA : toeplitzHom (genSigma S) S.M (fA S) = cohSchur S.A := toeplitzHom_fA S
  have hσB : toeplitzHom (genSigma S) S.M fB = cohSchur S.B :=
    toeplitzHom_minor (genSigma S) S.M S.B S.normalized_B (by
      have := (show S.IsMember S.B from Or.inr rfl).span_eq; omega)
  have hAne : cohSchur S.A ≠ 0 := (cohSchur_irreducible S.A S.connected_A).ne_zero
  have hfB0 : fB ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hσB
    exact hAne (S.cohSchur_eq.trans hσB.symm)
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu; exact hfB0 hu
  have hdA : (fA S).totalDegree = n + 1 :=
    (isHomogeneous_minor (genSigma S) S.M S.A).totalDegree (fA_ne_zero S)
  have hdB : fB.totalDegree = n + 1 :=
    (isHomogeneous_minor (genSigma S) S.M S.B).totalDegree hfB0
  have h1 := MvPolynomial.totalDegree_mul_of_isDomain (fA_ne_zero S) hu0
  rw [← hu, hdB, hdA] at h1
  have hud : u.totalDegree = 0 := by omega
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hud
  have h2 := congrArg (toeplitzHom (genSigma S) S.M) hu
  rw [hσB, map_mul, hσA, hud, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
    MvPolynomial.algebraMap_eq, ← S.cohSchur_eq] at h2
  have h3 : MvPolynomial.C (u.coeff 0) = (1 : CohRing) := by
    have : cohSchur S.A * (MvPolynomial.C (u.coeff 0) - 1) = 0 := by
      rw [mul_sub, ← h2]; ring
    have := (mul_eq_zero.mp this).resolve_left hAne
    exact sub_eq_zero.mp this
  have h5 : u.coeff 0 = 1 := by
    have : (MvPolynomial.C (u.coeff 0) : CohRing) = MvPolynomial.C 1 := by rw [h3]; simp
    exact MvPolynomial.C_injective _ _ this
  have h4 : u = 1 := by rw [hud, h5]; simp
  rw [h4, mul_one] at hu
  exact hu.symm

end SkewCoframeRigidity.Exchange
