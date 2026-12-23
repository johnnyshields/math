-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/OrdPinCofTransport.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/OrdPinCofTransport.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/OrdPinCofTransport.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.CofacePK
import SkewRibbonRecognition.Completion.OrdPinPsi
import SkewRibbonRecognition.Cofaces.CofaceSpecialize
import SkewRibbonRecognition.Cofaces.CofaceP
import SkewRibbonRecognition.Cofaces.Transpose
import SkewRibbonRecognition.Comparison.OrdPinDualCf
import SkewRibbonRecognition.Completion.DualCfLambda

/-!
# Specializing an involution-twisted coface identity

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:transpose`.  If, over the fraction field
of `Λ`, a right coface of `Q` equals `σ ι(P_a)` for the numerator coefficient `P_a` of `R`
(`ι(h_j) = e_j`), then for every ring map `ψ : Λ → K` with `ψ(det T_R) ≠ 0` and
`ψ(ι det T_Q) ≠ 0`, the coface of `Q` over the letters `ψ(e_m)` equals `σ` times the numerator
coefficient of `R` over the letters `ψ(h_m)`.

* `cofaceGK_cofacePK_of_invol`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Matrix

section Transport

variable {K : Type*} [Field K]

/-- Numerator of the clearing of `cofaceP`. -/
noncomputable def cofacePNum {n : ℕ} (R : Profile n) (a : ℤ) : Lambda :=
  hh a * (SkewGluing.jtMatrix (properRows R) (properCols R)).det -
    ∑ j, hh (a - properCols R j) *
      ((adjugate (SkewGluing.jtMatrix (properRows R) (properCols R))) *ᵥ
        fun i => hh (properRows R i)) j

theorem cofacePK_clear (ψ : Lambda →+* K) {n : ℕ} (R : Profile n) (a : ℤ)
    (hd : ψ (SkewGluing.jtMatrix (properRows R) (properCols R)).det ≠ 0) :
    cofacePK (fun m => ψ (hh m)) R a =
      (ψ (SkewGluing.jtMatrix (properRows R) (properCols R)).det)⁻¹ * ψ (cofacePNum R a) := by
  unfold cofacePK cofacePNum
  have e1 : jtK (fun m => ψ (hh m)) (properRows R) (properCols R) =
      (SkewGluing.jtMatrix (properRows R) (properCols R)).map ψ := by
    ext a b; simp [jtK, SkewGluing.jtMatrix]
  rw [e1]
  have hvec := fun j => inv_mulVec_map ψ (SkewGluing.jtMatrix (properRows R) (properCols R))
    (fun i => hh (properRows R i)) j
  simp only [hvec, det_map_eq]
  simp only [map_sub, map_mul, map_sum]
  field_simp
  rw [mul_sub, Finset.mul_sum, mul_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  field_simp

theorem cofaceGK_clear' (ψ : Lambda →+* K) {n : ℕ} (Q : Profile n) (j : Fin n) :
    cofaceGK (fun m => ψ (hh m)) Q j = -((ψ (SkewGluing.jtMatrix (properRows Q)
      (properCols Q)).det)⁻¹ * ψ ((adjugate (SkewGluing.jtMatrix (properRows Q) (properCols Q)) *ᵥ
        fun i => hh (properRows Q i)) j)) := by
  have := inv_mulVec_map ψ (SkewGluing.jtMatrix (properRows Q) (properCols Q))
    (fun i => hh (properRows Q i)) j
  unfold cofaceGK
  have e1 : jtK (fun m => ψ (hh m)) (properRows Q) (properCols Q) =
      (SkewGluing.jtMatrix (properRows Q) (properCols Q)).map ψ := by
    ext a b; simp [jtK, SkewGluing.jtMatrix]
  rw [e1, this, det_map_eq]

theorem cofaceG_eq_clear {n : ℕ} (Q : Profile n) (j : Fin n) :
    cofaceG Q j = cofaceGK (fun m => algebraMap Lambda (FractionRing Lambda) (hh m)) Q j := by
  unfold cofaceG cofaceGK
  rfl

theorem cofaceP_eq_pk {n : ℕ} (R : Profile n) (a : ℤ) :
    cofaceP R a = cofacePK (fun m => algebraMap Lambda (FractionRing Lambda) (hh m)) R a := by
  unfold cofaceP cofacePK rowVecF dotProduct
  rfl

/-- The clearing of denominators, abstractly. -/
theorem twist_alg (dQ nG dR nP : Lambda) (σ : ℚ) (hdQ : dQ ≠ 0) (hdR : dR ≠ 0)
    (h : -((algebraMap Lambda (FractionRing Lambda) dQ)⁻¹ *
        algebraMap Lambda (FractionRing Lambda) nG) =
      (σ : FractionRing Lambda) * ((algebraMap Lambda (FractionRing Lambda)
        (schurInvolution dR))⁻¹ * algebraMap Lambda (FractionRing Lambda) (schurInvolution nP)))
    (ψ : Lambda →+* K) (hQ : ψ (schurInvolution dQ) ≠ 0) (hR : ψ dR ≠ 0) :
    -((ψ (schurInvolution dQ))⁻¹ * ψ (schurInvolution nG)) =
      (σ : K) * ((ψ dR)⁻¹ * ψ nP) := by
  have inj : Function.Injective (algebraMap Lambda (FractionRing Lambda)) :=
    IsFractionRing.injective Lambda (FractionRing Lambda)
  have hωinj : Function.Injective schurInvolution := schurInvolution_involutive.injective
  have fQ : algebraMap Lambda (FractionRing Lambda) dQ ≠ 0 := (map_ne_zero_iff _ inj).2 hdQ
  have fRω : algebraMap Lambda (FractionRing Lambda) (schurInvolution dR) ≠ 0 :=
    (map_ne_zero_iff _ inj).2 ((map_ne_zero_iff _ hωinj).2 hdR)
  have hσ : algebraMap Lambda (FractionRing Lambda) (algebraMap ℚ Lambda σ) =
      (σ : FractionRing Lambda) :=
    eq_ratCast ((algebraMap Lambda (FractionRing Lambda)).comp (algebraMap ℚ Lambda)) σ
  have h' : algebraMap Lambda (FractionRing Lambda)
      (-(nG * schurInvolution dR)) =
      algebraMap Lambda (FractionRing Lambda) (algebraMap ℚ Lambda σ * schurInvolution nP * dQ) := by
    simp only [map_neg, map_mul, hσ]
    field_simp at h
    linear_combination h
  have h3 := inj h'
  have h4 : -(schurInvolution nG * dR) = algebraMap ℚ Lambda σ * nP * schurInvolution dQ := by
    have := congrArg schurInvolution h3
    rwa [map_neg, map_mul, map_mul, map_mul, schurInvolution_involutive, schurInvolution_involutive,
      AlgHom.commutes] at this
  have h5 := congrArg ψ h4
  have hσψ : ψ (algebraMap ℚ Lambda σ) = (σ : K) := eq_ratCast (ψ.comp (algebraMap ℚ Lambda)) σ
  simp only [map_neg, map_mul, hσψ] at h5
  field_simp
  linear_combination h5

/-- **A coface identity twisted by the involution specializes.** -/
theorem cofaceGK_cofacePK_of_invol {n m : ℕ} (Q : Profile n) (R : Profile m) (j : Fin n) (a : ℤ)
    (σ : ℚ) (dQ : (SkewGluing.jtMatrix (properRows Q) (properCols Q)).det ≠ 0)
    (dR : (SkewGluing.jtMatrix (properRows R) (properCols R)).det ≠ 0)
    (h : cofaceG Q j = (σ : FractionRing Lambda) * lambdaInvol (cofaceP R a))
    (ψ : Lambda →+* K)
    (hQ : ψ (schurInvolution (SkewGluing.jtMatrix (properRows Q) (properCols Q)).det) ≠ 0)
    (hR : ψ (SkewGluing.jtMatrix (properRows R) (properCols R)).det ≠ 0) :
    cofaceGK (fun m => ψ (schurInvolution (hh m))) Q j =
      (σ : K) * cofacePK (fun m => ψ (hh m)) R a := by
  have inj : Function.Injective (algebraMap Lambda (FractionRing Lambda)) :=
    IsFractionRing.injective Lambda (FractionRing Lambda)
  have fR : algebraMap Lambda (FractionRing Lambda)
      (SkewGluing.jtMatrix (properRows R) (properCols R)).det ≠ 0 := (map_ne_zero_iff _ inj).2 dR
  rw [cofaceG_eq_clear, cofaceGK_clear' (algebraMap Lambda (FractionRing Lambda)),
    cofaceP_eq_pk, cofacePK_clear (algebraMap Lambda (FractionRing Lambda)) R a fR] at h
  rw [map_mul, map_inv₀, lambdaInvol_algebraMap, lambdaInvol_algebraMap] at h
  have key := twist_alg _ _ _ _ σ dQ dR h ψ hQ hR
  rw [cofacePK_clear ψ R a hR]
  have e : (fun m => ψ (schurInvolution (hh m))) =
      fun m => (ψ.comp (schurInvolution : Lambda →+* Lambda)) (hh m) := rfl
  rw [e, cofaceGK_clear' (ψ.comp (schurInvolution : Lambda →+* Lambda))]
  simpa using key

theorem cofacePK_of_cofaceP_eq (ψ : Lambda →+* K) {n : ℕ} (R : Profile n) (a : ℤ) (c : ℚ)
    (hdR : (SkewGluing.jtMatrix (properRows R) (properCols R)).det ≠ 0)
    (h : cofaceP R a = (c : FractionRing Lambda))
    (hR : ψ (SkewGluing.jtMatrix (properRows R) (properCols R)).det ≠ 0) :
    cofacePK (fun m => ψ (hh m)) R a = (c : K) := by
  have inj : Function.Injective (algebraMap Lambda (FractionRing Lambda)) :=
    IsFractionRing.injective Lambda (FractionRing Lambda)
  have fR : algebraMap Lambda (FractionRing Lambda)
      (SkewGluing.jtMatrix (properRows R) (properCols R)).det ≠ 0 := (map_ne_zero_iff _ inj).2 hdR
  rw [cofaceP_eq_pk, cofacePK_clear (algebraMap Lambda (FractionRing Lambda)) R a fR] at h
  have hc : algebraMap Lambda (FractionRing Lambda) (algebraMap ℚ Lambda c) =
      (c : FractionRing Lambda) :=
    eq_ratCast ((algebraMap Lambda (FractionRing Lambda)).comp (algebraMap ℚ Lambda)) c
  have h2 : algebraMap Lambda (FractionRing Lambda) (cofacePNum R a) =
      algebraMap Lambda (FractionRing Lambda)
        (algebraMap ℚ Lambda c * (SkewGluing.jtMatrix (properRows R) (properCols R)).det) := by
    rw [map_mul, hc]; field_simp at h; linear_combination h
  have h3 := inj h2
  have hψ : ψ (algebraMap ℚ Lambda c) = (c : K) := eq_ratCast (ψ.comp (algebraMap ℚ Lambda)) c
  rw [cofacePK_clear ψ R a hR, h3, map_mul, hψ]
  field_simp

theorem det_jtMatrix_ne_zero {n : ℕ} (P : Profile n) :
    (SkewGluing.jtMatrix (properRows P) (properCols P)).det ≠ 0 := by
  have h := det_jtF_ne_zero (properRows_strictAnti P) (properCols_strictAnti P)
    (properCols_le_rows P)
  intro h0
  apply h
  change ((SkewGluing.jtMatrix (properRows P) (properCols P)).map
    (algebraMap Lambda (FractionRing Lambda))).det = 0
  rw [det_map_eq, h0, map_zero]

open Endpoints in
/-- **The specialized dual coframe.**  For a connected skew `J` and `0 < x ≤ N`, the left coframe of
the antitranspose over the letters `ψ(e_m)` is `(-1)^{N-x}` times the numerator coefficient of the
rotation over the letters `ψ(h_m)`, when the two proper determinants do not vanish at `ψ`. -/
theorem cfK_dual_spec {J : Diagram} (hJ : IsConnectedSkew J) (x : ℤ) (hx0 : 0 < x)
    (hx : x ≤ (SkewGluing.span J : ℤ)) (ψ : Lambda →+* K)
    (hQ : ψ (schurInvolution (SkewGluing.jtMatrix
      (properRows (cellProfile (antitranspose J)).2.rotate)
      (properCols (cellProfile (antitranspose J)).2.rotate)).det) ≠ 0)
    (hR : ψ (SkewGluing.jtMatrix (properRows (cellProfile (SkewGluing.rotate J)).2)
      (properCols (cellProfile (SkewGluing.rotate J)).2)).det ≠ 0) :
    cfK (fun m => ψ (schurInvolution (hh m))) (cellProfile (antitranspose J)).2 x =
      (-1) ^ ((SkewGluing.span J : ℤ) - x).toNat *
        cofacePK (fun m => ψ (hh m)) (cellProfile (SkewGluing.rotate J)).2
          (((SkewGluing.span J : ℤ) - x).toNat : ℤ) := by
  classical
  have base := cfK_antitranspose_eq hJ x hx
  have hD' := isConnectedSkew_antitranspose hJ
  have hN' : (cellProfile (antitranspose J)).2.xi 0 = (SkewGluing.span J : ℤ) := by
    rw [← span_eq_xi_zero hD', span_antitranspose]
  have hN : (cellProfile (SkewGluing.rotate J)).2.xi 0 = (SkewGluing.span J : ℤ) := by
    rw [← span_eq_xi_zero (isConnectedSkew_rotate hJ)]
    exact congrArg (fun n : ℕ => (n : ℤ)) span_rotate
  set a := ((SkewGluing.span J : ℤ) - x).toNat with ha_def
  have ha : (a : ℤ) = (SkewGluing.span J : ℤ) - x := Int.toNat_of_nonneg (by omega)
  have hcoef : (numeratorOfProfile fracLetters (cellProfile (SkewGluing.rotate J)).2).coeff a =
      cofaceP (cellProfile (SkewGluing.rotate J)).2 (a : ℤ) :=
    coeff_numerator_cofaceP _ _ (by omega)
  have hdR := det_jtMatrix_ne_zero (cellProfile (SkewGluing.rotate J)).2
  have hι : ∀ (y : FractionRing Lambda) (c : ℚ),
      (c : FractionRing Lambda) = (-1) ^ a * lambdaInvol y → y = (((-1) ^ a * c : ℚ) : _) := by
    intro y c h
    have h1 : lambdaInvol y = (-1) ^ a * (c : FractionRing Lambda) := by
      have : ((-1 : FractionRing Lambda) ^ a) * ((-1 : FractionRing Lambda) ^ a) = 1 := by
        rw [← mul_pow]; simp
      calc lambdaInvol y = ((-1) ^ a * (-1) ^ a) * lambdaInvol y := by rw [this, one_mul]
        _ = (-1) ^ a * ((c : FractionRing Lambda)) := by rw [mul_assoc, ← h]
    have h2 : lambdaInvol y = lambdaInvol (((-1) ^ a * c : ℚ) : FractionRing Lambda) := by
      rw [h1]; simp
    have h3 := (lambdaInvol).injective h2
    exact h3
  by_cases h0 : x = (cellProfile (antitranspose J)).2.xi 0
  · have hxN : x = (SkewGluing.span J : ℤ) := by rw [h0, hN']
    have ha0 : a = 0 := by omega
    rw [h0, cfK_xi_zero] at base ⊢
    rw [hcoef, ha0] at base
    have hc := hι (cofaceP (cellProfile (SkewGluing.rotate J)).2 ((0 : ℕ) : ℤ)) 1
      (by simpa [ha0] using base)
    rw [ha0] at hc
    have hp := cofacePK_of_cofaceP_eq ψ (cellProfile (SkewGluing.rotate J)).2 ((0 : ℕ) : ℤ) 1
      hdR (by simpa using hc) hR
    rw [ha0]
    have hp' : cofacePK (fun m => ψ (hh m)) (cellProfile (SkewGluing.rotate J)).2 0 = 1 := by
      simpa using hp
    simp only [pow_zero, one_mul, Nat.cast_zero]
    exact hp'.symm
  · by_cases hxr : ∃ j : Fin (cellProfile (antitranspose J)).1,
        (cellProfile (antitranspose J)).2.xi j.succ = x
    · obtain ⟨j, hj⟩ := hxr
      rw [← hj, cfK_xi_succ] at base ⊢
      rw [hcoef] at base
      have hdQ := det_jtMatrix_ne_zero (cellProfile (antitranspose J)).2.rotate
      have hQ' : cofaceG (cellProfile (antitranspose J)).2.rotate j.rev =
          (((-1) ^ a : ℚ) : FractionRing Lambda) *
            lambdaInvol (cofaceP (cellProfile (SkewGluing.rotate J)).2 (a : ℤ)) := by
        have e : (hΛK : ℤ → FractionRing Lambda) =
            fun m => algebraMap Lambda (FractionRing Lambda) (hh m) := rfl
        rw [e] at base
        rw [cofaceG_eq_clear]
        simpa using base
      have key := cofaceGK_cofacePK_of_invol _ _ j.rev (a : ℤ) ((-1) ^ a) hdQ hdR hQ' ψ hQ hR
      rw [key]
      simp
    · have hz : cfK (fun m => ψ (schurInvolution (hh m))) (cellProfile (antitranspose J)).2 x = 0 := by
        unfold cfK; simp [h0, hxr]
      have hz' : cfK hΛK (cellProfile (antitranspose J)).2 x = 0 := by
        unfold cfK; simp [h0, hxr]
      rw [hz'] at base
      rw [hcoef] at base
      have hc := hι (cofaceP (cellProfile (SkewGluing.rotate J)).2 (a : ℤ)) 0
        (by simpa using base)
      have hp := cofacePK_of_cofaceP_eq ψ (cellProfile (SkewGluing.rotate J)).2 (a : ℤ) 0
        hdR (by simpa using hc) hR
      rw [hz, hp]; simp

/-- **The profile determinant duality** `ω(det T_Q) = ± det T_R`, for `R` the rotation of `J` and
`Q` the rotation of its antitranspose. -/
def OmegaDetDual (J : Diagram) : Prop :=
  ∃ ε : Lambda, (ε = 1 ∨ ε = -1) ∧
    schurInvolution (SkewGluing.jtMatrix (properRows (cellProfile (antitranspose J)).2.rotate)
      (properCols (cellProfile (antitranspose J)).2.rotate)).det =
    ε * (SkewGluing.jtMatrix (properRows (cellProfile (SkewGluing.rotate J)).2)
      (properCols (cellProfile (SkewGluing.rotate J)).2)).det

open Endpoints in
/-- `cfK_dual_spec` with the single nonvanishing hypothesis, given the determinant duality. -/
theorem cfK_dual_spec_of_omega {J : Diagram} (hJ : IsConnectedSkew J) (hω : OmegaDetDual J)
    (x : ℤ) (hx0 : 0 < x) (hx : x ≤ (SkewGluing.span J : ℤ)) (ψ : Lambda →+* K)
    (hR : ψ (SkewGluing.jtMatrix (properRows (cellProfile (SkewGluing.rotate J)).2)
      (properCols (cellProfile (SkewGluing.rotate J)).2)).det ≠ 0) :
    cfK (fun m => ψ (schurInvolution (hh m))) (cellProfile (antitranspose J)).2 x =
      (-1) ^ ((SkewGluing.span J : ℤ) - x).toNat *
        cofacePK (fun m => ψ (hh m)) (cellProfile (SkewGluing.rotate J)).2
          (((SkewGluing.span J : ℤ) - x).toNat : ℤ) := by
  obtain ⟨ε, hε, h⟩ := hω
  refine cfK_dual_spec hJ x hx0 hx ψ ?_ hR
  rw [h, map_mul]
  rcases hε with rfl | rfl <;> simpa using hR

end Transport

end SkewRibbonRecognition
