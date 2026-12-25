/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-coframe-rigidity/lean/SkewCoframeRigidity/Exchange/Scaling.lean (the cited common cut window of the coframe paper)
import SkewCoframeRigidity.Exchange.Natural

/-!
# The weight scaling of the graph

Formalizes the weight homogeneity used in `shields-2026-skew-coframe-rigidity.tex`,
`thm:finite-exchange`: under `h_i ↦ t^i h_i` the graph is preserved, the coefficient `[U_D]_s` of the
physical coframe scales by `t^s`, hence `[β]_j` scales by `t^j`.  Realized as a field endomorphism
of the function field `E = ℚ(h₁, …, h_{M-1})` for every rational `t ≠ 0`.  Sorry-free.
-/

namespace SkewCoframeRigidity.Exchange

open SkewCofactorIndependence SkewCoframeRigidity.Coframe Polynomial
open scoped Polynomial Matrix

variable {n : ℕ}

section Lemmas

variable {E : Type*} [Field E]

theorem letterOf_scale (h h' : ℕ → E) (t : E) {m : ℤ} (hm : 0 ≤ m) {N : ℕ} (hmN : m < N)
    (hh : ∀ k < N, h' k = t ^ k * h k) : letterOf h' m = t ^ m.toNat * letterOf h m := by
  rw [letterOf_of_nonneg _ hm, letterOf_of_nonneg _ hm]
  exact hh _ (by omega)

theorem coframeVecOf_scale (h h' : ℕ → E) (t : E) (D : BetaDiagram (n + 1))
    (hT : (properMatrixOf h D).det ≠ 0) (hT' : (properMatrixOf h' D).det ≠ 0)
    (hh : ∀ k < span D, h' k = t ^ k * h k) (hDn : D.col (Fin.last n) = 0) :
    coframeVecOf h' D = fun j => t ^ colPos D j * coframeVecOf h D j := by
  have hg := properMatrix_mulVec_coframeVecOf h D hT
  have hg' := properMatrix_mulVec_coframeVecOf h' D hT'
  have hsol : properMatrixOf h' D *ᵥ (fun j => t ^ colPos D j * coframeVecOf h D j) =
      -topVecOf h' D := by
    funext i
    have h1 := congrFun hg i
    simp only [Matrix.mulVec, dotProduct, Pi.neg_apply, topVecOf, properMatrixOf,
      Matrix.of_apply] at h1 ⊢
    have hrow : ∀ j : Fin n, letterOf h' (D.row i.succ - D.col j.castSucc) * (t ^ colPos D j *
        coframeVecOf h D j) = t ^ rowPos D i * (letterOf h (D.row i.succ - D.col j.castSucc) *
        coframeVecOf h D j) := by
      intro j
      by_cases hm : 0 ≤ D.row i.succ - D.col j.castSucc
      · rw [letterOf_scale h h' t hm (proper_index_lt D i j) hh]
        have e : ((D.row i.succ - D.col j.castSucc).toNat) + colPos D j = rowPos D i := by
          have := rowPos_sub_colPos D i j
          omega
        rw [← e, pow_add]
        ring
      · rw [letterOf_of_neg _ (by omega), letterOf_of_neg _ (by omega)]
        ring
    have htop : letterOf h' (D.row i.succ - D.col (Fin.last n)) =
        t ^ rowPos D i * letterOf h (D.row i.succ - D.col (Fin.last n)) := by
      have hm : 0 ≤ D.row i.succ - D.col (Fin.last n) := by
        have := rowPos_cast D i
        omega
      rw [letterOf_scale h h' t hm (top_index_lt D i) hh]
      congr 2
    rw [Finset.sum_congr rfl fun j _ => hrow j, ← Finset.mul_sum, htop, ← mul_neg, ← h1]
  have := Matrix.eq_zero_of_mulVec_eq_zero hT'
    (v := coframeVecOf h' D - fun j => t ^ colPos D j * coframeVecOf h D j)
    (by rw [Matrix.mulVec_sub, hg', hsol, sub_self])
  exact sub_eq_zero.mp this

theorem coeff_coframeOf_scale (h h' : ℕ → E) (t : E) (D : BetaDiagram (n + 1))
    (hT : (properMatrixOf h D).det ≠ 0) (hT' : (properMatrixOf h' D).det ≠ 0)
    (hh : ∀ k < span D, h' k = t ^ k * h k) (hDn : D.col (Fin.last n) = 0) (k : ℕ) :
    (coframeOf h' D).coeff k = t ^ k * (coframeOf h D).coeff k := by
  rw [coframeOf_eq_uniPoly, coframeOf_eq_uniPoly, uniPoly_coeff, uniPoly_coeff,
    coframeVecOf_scale h h' t D hT hT' hh hDn, mul_add, Finset.mul_sum]
  congr 1
  · by_cases hk : k = 0 <;> simp [hk]
  · refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : colPos D j = k
    · simp [hj]
    · simp [hj]

end Lemmas

section Scale

variable (S : Setting n)

/-- The rescaling `h_k ↦ t^k h_k` of the polynomial ring. -/
noncomputable def scaleRing (t : ℚ) : GenRing S →ₐ[ℚ] GenRing S :=
  MvPolynomial.aeval fun k => MvPolynomial.C (t ^ (k : ℕ)) * MvPolynomial.X k

theorem scaleRing_comp_inv {t : ℚ} (ht : t ≠ 0) :
    (scaleRing S t).comp (scaleRing S t⁻¹) = AlgHom.id ℚ (GenRing S) := by
  apply MvPolynomial.algHom_ext
  intro k
  simp only [AlgHom.comp_apply, scaleRing, MvPolynomial.aeval_X, map_mul, MvPolynomial.aeval_C,
    AlgHom.id_apply]
  rw [MvPolynomial.algebraMap_eq, ← mul_assoc, ← MvPolynomial.C_mul]
  simp [ht]

theorem scaleRing_injective {t : ℚ} (ht : t ≠ 0) : Function.Injective (scaleRing S t) := by
  have h1 := scaleRing_comp_inv S ht
  have h2 := scaleRing_comp_inv S (inv_ne_zero ht)
  rw [inv_inv] at h2
  intro a b hab
  have := congrArg (scaleRing S t⁻¹) hab
  have e1 : ∀ x, scaleRing S t⁻¹ (scaleRing S t x) = x := fun x => by
    have := congrArg (fun f : GenRing S →ₐ[ℚ] GenRing S => f x) h2
    simpa using this
  rwa [e1, e1] at this

/-- The rescaling of the function field. -/
noncomputable def scaleField (t : ℚ) (ht : t ≠ 0) : GenField S →+* GenField S :=
  IsFractionRing.lift (A := GenRing S) (K := GenField S)
    (g := (algebraMap (GenRing S) (GenField S)).comp (scaleRing S t : GenRing S →+* GenRing S))
    ((IsFractionRing.injective (GenRing S) (GenField S)).comp (scaleRing_injective S ht))

theorem scaleField_algebraMap (t : ℚ) (ht : t ≠ 0) (x : GenRing S) :
    scaleField S t ht (algebraMap (GenRing S) (GenField S) x) =
      algebraMap (GenRing S) (GenField S) (scaleRing S t x) := by
  unfold scaleField
  rw [IsFractionRing.lift_algebraMap]
  rfl

theorem algebraMap_C_rat (t : ℚ) :
    algebraMap (GenRing S) (GenField S) (MvPolynomial.C t) = (t : GenField S) := by
  rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply ℚ (GenRing S) (GenField S)]
  exact eq_ratCast _ _

theorem scaleField_low (t : ℚ) (ht : t ≠ 0) {k : ℕ} (hk : k < S.M) :
    scaleField S t ht (genLetters S k) = (t : GenField S) ^ k * genLetters S k := by
  rw [genLetters_low S hk]
  unfold lowLetters
  by_cases h1 : 0 < k
  · rw [dite_eq_left ⟨h1, hk⟩, scaleField_algebraMap]
    simp [scaleRing, algebraMap_C_rat]
  · have : k = 0 := by omega
    subst this
    simp

/-- The rescaled generic point. -/
noncomputable def scaledPoint (t : ℚ) (ht : t ≠ 0) : Point S (GenField S) :=
  (genericPoint S).map (scaleField S t ht)

theorem scaledPoint_low (t : ℚ) (ht : t ≠ 0) {k : ℕ} (hk : k < S.M) :
    (scaledPoint S t ht).h k = (t : GenField S) ^ k * (genericPoint S).h k :=
  scaleField_low S t ht hk

theorem scaledPoint_coframeVec (t : ℚ) (ht : t ≠ 0) :
    coframeVecOf (scaledPoint S t ht).h S.A =
      fun j => (t : GenField S) ^ colPos S.A j * coframeVecOf (genericPoint S).h S.A j := by
  have hAm : S.IsMember S.A := Or.inl rfl
  exact coframeVecOf_scale (genericPoint S).h (scaledPoint S t ht).h (t : GenField S) S.A
    ((genericPoint S).properDet_ne_zero hAm) ((scaledPoint S t ht).properDet_ne_zero hAm)
    (fun k hk => scaledPoint_low S t ht hk) S.normalized_A

theorem scaledPoint_top (t : ℚ) (ht : t ≠ 0) :
    (scaledPoint S t ht).h S.M = (t : GenField S) ^ S.M * (genericPoint S).h S.M := by
  rw [(scaledPoint S t ht).top_eq, (genericPoint S).top_eq, scaledPoint_coframeVec, mul_neg,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have hlt : S.A.row 0 - S.A.col j.castSucc < (S.M : ℤ) := by
    have := S.A.index_lt_largestLabel 0 j.castSucc (Or.inr (Fin.castSucc_lt_last j).ne)
    rw [← span_cast S.A] at this
    exact this
  have hge : 0 ≤ S.A.row 0 - S.A.col j.castSucc := by
    have h1 := S.A.row_nonempty j.castSucc
    have h2 := S.A.row_strictAnti.antitone (Fin.zero_le j.castSucc)
    omega
  have hh : ∀ k < S.M, (scaledPoint S t ht).h k = (t : GenField S) ^ k * (genericPoint S).h k :=
    fun k hk => scaledPoint_low S t ht hk
  rw [letterOf_scale (genericPoint S).h (scaledPoint S t ht).h (t : GenField S) hge hlt hh]
  have e : colPos S.A j + (S.A.row 0 - S.A.col j.castSucc).toNat = S.M := by
    have h1 := colPos_cast S.A j
    have h2 := Coframe.row_zero_eq S.A S.normalized_A
    have h3 := S.normalized_A
    have : (S.M : ℤ) = (span S.A : ℤ) := rfl
    omega
  have e2 : (t : GenField S) ^ S.M = (t : GenField S) ^ colPos S.A j *
      (t : GenField S) ^ (S.A.row 0 - S.A.col j.castSucc).toNat := by
    rw [← pow_add, e]
  rw [e2]
  ring

theorem scaledPoint_letter (t : ℚ) (ht : t ≠ 0) {k : ℕ} (hk : k ≤ S.M) :
    (scaledPoint S t ht).h k = (t : GenField S) ^ k * (genericPoint S).h k := by
  rcases hk.lt_or_eq with hk | rfl
  · exact scaledPoint_low S t ht hk
  · exact scaledPoint_top S t ht

theorem scaledPoint_U (t : ℚ) (ht : t ≠ 0) {D : BetaDiagram (n + 1)} (hD : S.IsMember D) :
    ((scaledPoint S t ht).U D : PowerSeries (GenField S)) =
      PowerSeries.rescale (t : GenField S) ((genericPoint S).U D : PowerSeries (GenField S)) := by
  ext k
  rw [PowerSeries.coeff_rescale, Polynomial.coeff_coe, Polynomial.coeff_coe]
  exact coeff_coframeOf_scale (genericPoint S).h (scaledPoint S t ht).h (t : GenField S) D
    ((genericPoint S).properDet_ne_zero hD) ((scaledPoint S t ht).properDet_ne_zero hD)
    (fun k hk => scaledPoint_letter S t ht (by rw [← hD.span_eq]; omega)) hD.normalized k

theorem scaledPoint_beta (t : ℚ) (ht : t ≠ 0) :
    (scaledPoint S t ht).beta =
      PowerSeries.rescale (t : GenField S) (genericPoint S).beta := by
  have hAm : S.IsMember S.A := Or.inl rfl
  have hBm : S.IsMember S.B := Or.inr rfl
  have hne : PowerSeries.rescale (t : GenField S) ((genericPoint S).U S.A :
      PowerSeries (GenField S)) ≠ 0 := by
    intro h
    have := congrArg PowerSeries.constantCoeff h
    rw [← scaledPoint_U S t ht hAm] at this
    exact (scaledPoint S t ht).constantCoeff_ne_zero_U S.A (by simpa using this)
  apply mul_right_cancel₀ hne
  rw [← scaledPoint_U S t ht hAm, (scaledPoint S t ht).beta_mul_U, scaledPoint_U S t ht hBm,
    scaledPoint_U S t ht hAm, ← map_mul, (genericPoint S).beta_mul_U]

theorem scaleField_beta (t : ℚ) (ht : t ≠ 0) (j : ℕ) :
    scaleField S t ht (PowerSeries.coeff j (genericPoint S).beta) =
      (t : GenField S) ^ j * PowerSeries.coeff j (genericPoint S).beta := by
  have h1 := scaledPoint_beta S t ht
  have h2 := (genericPoint S).beta_map (scaleField S t ht)
  have h3 : (scaledPoint S t ht).beta = PowerSeries.map (scaleField S t ht)
      (genericPoint S).beta := h2
  have := congrArg (PowerSeries.coeff j) (h3.symm.trans h1)
  simpa [PowerSeries.coeff_map, PowerSeries.coeff_rescale] using this

end Scale

end SkewCoframeRigidity.Exchange
