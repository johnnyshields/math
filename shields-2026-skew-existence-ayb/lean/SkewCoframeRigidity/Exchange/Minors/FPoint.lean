/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-coframe-rigidity/lean/SkewCoframeRigidity/Exchange/Minors/FPoint.lean (the cited common cut window of the coframe paper)
import SkewCoframeRigidity.Exchange.Minors.Vector

/-!
# The generic point of the hypersurface is a point of the graph

Formalizes `shields-2026-skew-coframe-rigidity.tex`, `thm:finite-exchange`: over the fraction
field `F` of the quotient by `f = det L_{X_A,Y_A}`, the letters `h = Q / P (mod z^{M+1})`
are a point of the graph.  Their algebraic independence is the independence of the native
coordinates of the kernel vector: a relation would clear to a relation on the ordinary Toeplitz
graph, where the coordinates are those of `sc:atlas`.  Sorry-free.
-/

namespace SkewCoframeRigidity.Exchange

open SkewCofactorIndependence SkewCoframeRigidity.Coframe Polynomial
open scoped Polynomial Matrix

variable {n : ℕ} (S : Setting n)

instance : CharZero (FF S) := by
  have hinj : Function.Injective
      ((algebraMap (LR S) (FF S)).comp ((rho S).comp (algebraMap ℚ (CR S)))) :=
    RingHom.injective _
  exact (RingHom.charZero_iff hinj).mp inferInstance

/-- The letters of the generic point of the hypersurface. -/
noncomputable def hF (k : ℕ) : FF S := algebraMap (LR S) (FF S) (hL S k)

theorem hF_zero : hF S 0 = 1 := by
  unfold hF; rw [hL_zero, map_one]

/-- The letters `h = Q / P (mod z^{M+1})` of the generic point of the hypersurface are
algebraically independent.

**Differs from the paper's route.**  The paper embeds the native coordinates of `(P, Q)` and
shows that a relation among them clears to a relation on the Toeplitz graph, where they specialize
to the independent coordinates of `sc:atlas`.  Here the ring map `Λ → E` that specializes
`L_{x,y} ↦ h_{x-y}` carries each letter `h^F_k` to the letter `h_k` itself, so the independence of
the letters `h₁, …, h_{M-1}` of the graph (the definition of `E`) is used and the atlas coordinates
are not. -/
theorem hF_indep : AlgebraicIndependent ℚ (fun k : Set.Ioo 0 S.M => hF S k) := by
  rw [algebraicIndependent_iff_injective_aeval]
  rw [injective_iff_map_eq_zero]
  intro q hq
  let φL : MvPolynomial (Set.Ioo 0 S.M) ℚ →+* LR S :=
    MvPolynomial.eval₂Hom ((rho S).comp (algebraMap ℚ (CR S))) (fun k => hL S k)
  have h1 : MvPolynomial.aeval (fun k : Set.Ioo 0 S.M => hF S k) q =
      algebraMap (LR S) (FF S) (φL q) := by
    unfold φL
    change MvPolynomial.eval₂ (algebraMap ℚ (FF S)) (fun k : Set.Ioo 0 S.M => hF S k) q = _
    rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left (algebraMap (LR S) (FF S))]
    congr 1
    exact RingHom.ext_rat _ _
  have h2 : tau S (φL q) = MvPolynomial.aeval
      (fun k : Set.Ioo 0 S.M => (genericPoint S).h k) q := by
    unfold φL
    change _ = MvPolynomial.eval₂ (algebraMap ℚ (GenField S))
      (fun k : Set.Ioo 0 S.M => (genericPoint S).h k) q
    rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left (tau S)]
    have h3 : (tau S).comp ((rho S).comp (algebraMap ℚ (CR S))) = algebraMap ℚ (GenField S) :=
      RingHom.ext_rat _ _
    rw [h3]
    congr 1
    funext k
    exact tau_hL S k.2.2.le
  rw [h1] at hq
  have h4 : φL q = 0 := (map_eq_zero_iff _ (IsFractionRing.injective (LR S) (FF S))).mp hq
  have h5 := h2
  rw [h4, map_zero] at h5
  exact (algebraicIndependent_iff_injective_aeval.mp (genericPoint S).indep)
    (by rw [← h5, map_zero])

theorem hF_lowerGeneric : LowerGeneric S (hF S) := ⟨hF_zero S, hF_indep S⟩

/-- `P` solves the proper equations at the letters `hL`, over the localization. -/
theorem properMatrix_hL_mulVec : properMatrixOf (hL S) S.A *ᵥ (fun j : Fin n => vL S j.castSucc) =
    -topVecOf (hL S) S.A := by
  funext i
  have h1 := coeff_rowPos (hL S) S.A (fun j : Fin n => vL S j.castSucc) i
  have h2 := congrArg (PowerSeries.coeff (rowPos S.A i)) (mk_hL_mul_Ppoly S)
  unfold Ppoly at h2
  rw [h2, PowerSeries.coeff_mk] at h1
  have h3 : rowPos S.A i = (S.A.row i.succ).toNat := by
    unfold rowPos; rw [S.normalized_A]; simp
  rw [h3, Qvec_row S i.succ] at h1
  simp only [Pi.neg_apply]
  linear_combination -h1

theorem coframeVecOf_hF : coframeVecOf (hF S) S.A =
    fun j : Fin n => algebraMap (LR S) (FF S) (vL S j.castSucc) := by
  have hT := (hF_lowerGeneric S).properDet_ne_zero (Or.inl rfl : S.IsMember S.A)
  have h1 := properMatrix_mulVec_coframeVecOf (hF S) S.A hT
  have h2 : properMatrixOf (hF S) S.A *ᵥ
      (fun j : Fin n => algebraMap (LR S) (FF S) (vL S j.castSucc)) = -topVecOf (hF S) S.A := by
    have := properMatrixOf_map (algebraMap (LR S) (FF S)) (hL S) S.A
    have h4 : (fun k => algebraMap (LR S) (FF S) (hL S k)) = hF S := rfl
    rw [h4] at this
    have h5 : topVecOf (hF S) S.A = fun i => algebraMap (LR S) (FF S) (topVecOf (hL S) S.A i) := by
      rw [← h4]; exact topVecOf_map (algebraMap (LR S) (FF S)) (hL S) S.A
    rw [this, h5]
    funext i
    have := congrArg (algebraMap (LR S) (FF S)) (congrFun (properMatrix_hL_mulVec S) i)
    rw [RingHom.map_mulVec, Pi.neg_apply, map_neg] at this
    exact this
  have := Matrix.eq_zero_of_mulVec_eq_zero hT
    (v := coframeVecOf (hF S) S.A -
      fun j : Fin n => algebraMap (LR S) (FF S) (vL S j.castSucc))
    (by rw [Matrix.mulVec_sub, h1, h2, sub_self])
  exact sub_eq_zero.mp this

theorem hF_graph : schurOf (hF S) S.A = 0 := by
  have hT := (hF_lowerGeneric S).properDet_ne_zero (Or.inl rfl : S.IsMember S.A)
  rw [schurOf_eq_cornerOf_mul_topQuotientOf _ _ hT]
  have h1 : topQuotientOf (hF S) S.A = 0 := by
    unfold topQuotientOf
    rw [coframeOf_eq_uniPoly, coframeVecOf_hF]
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
    rw [seriesOf, h3, mk_hL_mul_Ppoly, PowerSeries.coeff_map]
    have h4 : span S.A = (S.A.row 0).toNat := by
      have := Coframe.row_zero_eq S.A S.normalized_A
      omega
    rw [h4, PowerSeries.coeff_mk, Qvec_row S 0, map_zero]
  rw [h1, mul_zero]

/-- The generic point of the hypersurface `f = 0`, as a point of the graph. -/
noncomputable def fPoint : Point S (FF S) where
  h := hF S
  h_zero := hF_zero S
  indep := hF_indep S
  graph := hF_graph S

end SkewCoframeRigidity.Exchange
