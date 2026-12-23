-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/StationaryVanishing.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/StationaryVanishing.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/StationaryVanishing.lean (dependency closure of the cell admission)
import SkewCoframeRigidity.Stationary.FieldDescent

/-!
# Vanishing of the mixed second response

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "The remaining mixed stationary response"
(`sec:comparison`, `ph:vanishing`): given the stationary identity `ph:stationary-identity` of
`ph:stationary-packet` for a response `f` rational in the returned clock `ϑ`, of fine weight
`w_f > 2ρ` where `ρ > 0` is the weight of `ϑ`, the response is zero unless the two coarse diagrams
coincide.

* `eq_monomial_of_scaling`: a rational function `P / Q` over `ℚ` with
  `P(c z) Q(z) = d P(z) Q(c z)`, where `c` is not a root of unity, is a monomial: there are
  `α, β` and `e ≠ 0` with `q z^β P = p z^α Q` and `d c^β = c^α`.  This is "a nonzero homogeneous
  rational function of one variable of positive weight is `c ϑ^a`".
* `exponent_of_weight`: at the scaling `ϑ ↦ λ^ρ ϑ`, `λ > 1`, of weight `w > 2ρ`, the exponent
  `a = α - β` satisfies `a ρ = w`, hence `a ≥ 3`.
* `stationary_vanishing`: `ph:vanishing`.  If the stationary identity holds for a response
  `f = P(ϑ) / Q(ϑ)` of weight `w > 2ρ`, and the coarse diagrams `A`, `B` are Schur-equal and
  distinct, then `P = 0`.  The whole moving potential
  `SkewCoframeRigidity.Coframe.stationary_field_descent` is applied with `p = a ≥ 3`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewCoframeRigidity SkewCoframeRigidity.Coframe SkewCofactorIndependence Polynomial

/-! ### Homogeneous rational functions of one variable -/

section Monomial

variable {K : Type*} [Field K]

theorem support_comp_C_mul_X {c : K} (hc : c ≠ 0) (R : K[X]) :
    (R.comp (C c * X)).support = R.support := by
  ext k
  simp [comp_C_mul_X_coeff, hc]

theorem natTrailingDegree_comp_C_mul_X {c : K} (hc : c ≠ 0) (R : K[X]) :
    (R.comp (C c * X)).natTrailingDegree = R.natTrailingDegree := by
  simp only [natTrailingDegree, trailingDegree, support_comp_C_mul_X hc]

theorem trailingCoeff_comp_C_mul_X {c : K} (hc : c ≠ 0) (R : K[X]) :
    (R.comp (C c * X)).trailingCoeff = c ^ R.natTrailingDegree * R.trailingCoeff := by
  rw [trailingCoeff, natTrailingDegree_comp_C_mul_X hc, comp_C_mul_X_coeff, trailingCoeff,
    mul_comm]

theorem trailingCoeff_C_self (a : K) : (C a).trailingCoeff = a := by
  rw [trailingCoeff, natTrailingDegree_C, coeff_C_zero]

/-- **A homogeneous rational function of one variable is a monomial.**  If
`P(c z) Q(z) = d P(z) Q(c z)` with `P, Q ≠ 0` and `c^k ≠ 1` for `k > 0`, then, with `α, β` the
orders of `P, Q` and `p, q` their lowest coefficients, `q z^β P = p z^α Q` and `d c^β = c^α`. -/
theorem eq_monomial_of_scaling {P Q : K[X]} (hP : P ≠ 0) (hQ : Q ≠ 0) {c d : K} (hc0 : c ≠ 0)
    (hc : ∀ k : ℕ, 0 < k → c ^ k ≠ 1)
    (h : P.comp (C c * X) * Q = C d * P * Q.comp (C c * X)) :
    C Q.trailingCoeff * X ^ Q.natTrailingDegree * P =
        C P.trailingCoeff * X ^ P.natTrailingDegree * Q ∧
      d * c ^ Q.natTrailingDegree = c ^ P.natTrailingDegree := by
  set α := P.natTrailingDegree
  set β := Q.natTrailingDegree
  set p := P.trailingCoeff
  set q := Q.trailingCoeff
  have hp : p ≠ 0 := trailingCoeff_nonzero_iff_nonzero.mpr hP
  have hq : q ≠ 0 := trailingCoeff_nonzero_iff_nonzero.mpr hQ
  have hPc : P.comp (C c * X) ≠ 0 := by
    intro h0; apply hP
    have := congrArg Polynomial.support h0
    rw [support_comp_C_mul_X hc0, support_zero] at this
    exact support_eq_empty.mp this
  have hQc : Q.comp (C c * X) ≠ 0 := by
    intro h0; apply hQ
    have := congrArg Polynomial.support h0
    rw [support_comp_C_mul_X hc0, support_zero] at this
    exact support_eq_empty.mp this
  -- the lowest coefficients
  have hd : d * c ^ β = c ^ α := by
    have := congrArg trailingCoeff h
    rw [trailingCoeff_mul, trailingCoeff_mul, trailingCoeff_mul, trailingCoeff_C_self,
      trailingCoeff_comp_C_mul_X hc0, trailingCoeff_comp_C_mul_X hc0] at this
    have hpq : p * q ≠ 0 := mul_ne_zero hp hq
    apply mul_right_cancel₀ hpq
    linear_combination -this
  refine ⟨?_, hd⟩
  -- the difference is invariant and vanishes at its lowest order
  set Rr := C q * X ^ β * P - C p * X ^ α * Q with hRr
  have hinv : Rr.comp (C c * X) * Q = C (c ^ α) * Rr * Q.comp (C c * X) := by
    have e1 : (X ^ β : K[X]).comp (C c * X) = C (c ^ β) * X ^ β := by
      rw [X_pow_comp, mul_pow, C_pow]
    have e2 : (X ^ α : K[X]).comp (C c * X) = C (c ^ α) * X ^ α := by
      rw [X_pow_comp, mul_pow, C_pow]
    rw [hRr, sub_comp, mul_comp, mul_comp, mul_comp, mul_comp, C_comp, C_comp, e1, e2]
    have e3 : C q * (C (c ^ β) * X ^ β) * P.comp (C c * X) * Q =
        C q * (C (c ^ β) * X ^ β) * (C d * P * Q.comp (C c * X)) := by
      rw [mul_assoc _ (P.comp _), h]
    rw [sub_mul, e3, ← hd, C_mul]
    ring
  by_contra hne
  have hR0 : Rr ≠ 0 := sub_ne_zero.mpr hne
  have hcoeff : ∀ m, m ≤ α + β → Rr.coeff m = 0 := by
    intro m hm
    rw [hRr, coeff_sub, mul_assoc, mul_assoc, coeff_C_mul, coeff_C_mul, coeff_X_pow_mul',
      coeff_X_pow_mul']
    by_cases hmα : m < α + β
    · have h1 : (if β ≤ m then P.coeff (m - β) else 0) = 0 := by
        split_ifs with hb
        · exact coeff_eq_zero_of_lt_natTrailingDegree (by omega)
        · rfl
      have h2 : (if α ≤ m then Q.coeff (m - α) else 0) = 0 := by
        split_ifs with ha
        · exact coeff_eq_zero_of_lt_natTrailingDegree (by omega)
        · rfl
      rw [h1, h2]; ring
    · have hm' : m = α + β := by omega
      subst hm'
      rw [ite_eq_left_iff.mpr (fun h => absurd (by omega) h),
        ite_eq_left_iff.mpr (fun h => absurd (by omega) h), show α + β - β = α by omega,
        show α + β - α = β by omega]
      change q * P.trailingCoeff - p * Q.trailingCoeff = 0
      ring
  have hk : α + β < Rr.natTrailingDegree := by
    by_contra hle
    push Not at hle
    exact trailingCoeff_nonzero_iff_nonzero.mpr hR0 (hcoeff _ hle)
  have := congrArg trailingCoeff hinv
  rw [trailingCoeff_mul, trailingCoeff_mul, trailingCoeff_mul, trailingCoeff_C_self,
    trailingCoeff_comp_C_mul_X hc0, trailingCoeff_comp_C_mul_X hc0] at this
  have hrq : Rr.trailingCoeff * q ≠ 0 :=
    mul_ne_zero (trailingCoeff_nonzero_iff_nonzero.mpr hR0) hq
  have hpow : c ^ Rr.natTrailingDegree = c ^ (α + β) := by
    apply mul_right_cancel₀ hrq
    rw [pow_add]
    linear_combination this
  apply hc (Rr.natTrailingDegree - (α + β)) (by omega)
  have hcab : c ^ (α + β) ≠ 0 := pow_ne_zero _ hc0
  apply mul_right_cancel₀ hcab
  rw [← pow_add, Nat.sub_add_cancel hk.le, hpow, one_mul]

end Monomial

/-- **The exponent from the weight.**  At the scaling `ϑ ↦ λ^ρ ϑ`, `λ > 1`, of weight `w`, the
relation `λ^w (λ^ρ)^β = (λ^ρ)^α` of `eq_monomial_of_scaling` gives `ρ (α - β) = w`; with
`w > 2ρ` the exponent is at least three. -/
theorem exponent_of_weight {lam : ℚ} (hlam : 1 < lam) {ρ w α β : ℕ}
    (h : lam ^ w * (lam ^ ρ) ^ β = (lam ^ ρ) ^ α) (hw : 2 * ρ < w) :
    β + 3 ≤ α ∧ ρ * (α - β) = w := by
  rw [← pow_mul, ← pow_mul, ← pow_add] at h
  have he := (pow_right_injective₀ (by linarith) hlam.ne') h
  have hρ : 0 < ρ := by
    rcases Nat.eq_zero_or_pos ρ with h0 | h0
    · subst h0; simp at he; omega
    · exact h0
  have hab : β < α := by
    by_contra hle; push Not at hle
    have : ρ * α ≤ ρ * β := Nat.mul_le_mul_left _ hle
    omega
  have key : ρ * (α - β) = w := by
    have : ρ * α = ρ * β + ρ * (α - β) := by
      rw [← Nat.mul_add, Nat.add_sub_cancel' hab.le]
    omega
  refine ⟨?_, key⟩
  by_contra hlt; push Not at hlt
  have : α - β ≤ 2 := by omega
  have : ρ * (α - β) ≤ ρ * 2 := Nat.mul_le_mul_left _ this
  omega

/-! ### The vanishing -/

section Vanishing

variable {R : Type*} [CommRing R]

theorem clippedOp_C_mul (M : ℕ) (G C' : R[X]) (k : R) (u : PowerSeries R) :
    clippedOp M G C' (PowerSeries.C k * u) = Polynomial.C k * clippedOp M G C' u := by
  unfold clippedOp
  rw [mul_assoc, mul_assoc, PowerSeries.trunc_C_mul, PowerSeries.trunc_C_mul]
  ring

end Vanishing

/-- The returned clock `ϑ` is transcendental over `ℚ`. -/
theorem aeval_cohLetters_zero_ne_zero {Q : ℚ[X]} (hQ : Q ≠ 0) :
    Polynomial.aeval (cohLetters 0) Q ≠ 0 := by
  have ht : Transcendental ℚ (cohLetters 0) := by
    unfold cohLetters
    rw [transcendental_algebraMap_iff (IsFractionRing.injective CohRing CohField)]
    exact MvPolynomial.transcendental_X ℚ 0
  intro h0
  exact ht ⟨Q, hQ, h0⟩

/-- A rational function of the letter series that is a monomial of `ϑ`. -/
theorem ratSeries_eq_monomial {P Q : ℚ[X]} (hQ : Q ≠ 0) {p q : ℚ} (hq : q ≠ 0) {α β : ℕ}
    (hab : β ≤ α) (h : Polynomial.C q * X ^ β * P = Polynomial.C p * X ^ α * Q) :
    ratSeries P Q letterSeries =
      PowerSeries.C ((p / q : ℚ) : CohField) * letterSeries ^ (α - β) := by
  set H := letterSeries
  have hH0 : PowerSeries.constantCoeff H = cohLetters 0 := by
    simp [H, letterSeries, seriesOf]
  have hθ : cohLetters 0 ≠ 0 := by
    have := aeval_cohLetters_zero_ne_zero (Q := X) X_ne_zero
    simpa using this
  have hHne : H ≠ 0 := fun h0 => hθ (by rw [← hH0, h0, map_zero])
  have hQH : PowerSeries.constantCoeff (Polynomial.aeval H Q) ≠ 0 := by
    have : PowerSeries.constantCoeff (Polynomial.aeval H Q) =
        Polynomial.aeval (cohLetters 0) Q := by
      rw [Polynomial.aeval_def, Polynomial.aeval_def,
        ratHom_eval₂ PowerSeries.constantCoeff (algebraMap ℚ _) (algebraMap ℚ CohField), hH0]
    rw [this]; exact aeval_cohLetters_zero_ne_zero hQ
  have hev := congrArg (Polynomial.aeval H) h
  simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X] at hev
  -- cancel `H^β`
  have hev' : algebraMap ℚ (PowerSeries CohField) q * Polynomial.aeval H P =
      algebraMap ℚ (PowerSeries CohField) p * H ^ (α - β) * Polynomial.aeval H Q := by
    have hβ : H ^ β ≠ 0 := pow_ne_zero _ hHne
    apply mul_left_cancel₀ hβ
    have e : H ^ α = H ^ β * H ^ (α - β) := by rw [← pow_add, Nat.add_sub_cancel' hab]
    rw [e] at hev
    linear_combination hev
  have hinv := PowerSeries.mul_inv_cancel _ hQH
  have hqS : algebraMap ℚ (PowerSeries CohField) q ≠ 0 := by
    rw [PowerSeries.algebraMap_apply]
    intro h0
    have := congrArg PowerSeries.constantCoeff h0
    simp [hq] at this
  apply mul_left_cancel₀ hqS
  unfold ratSeries
  rw [← mul_assoc, hev', mul_assoc _ _ (Polynomial.aeval H Q), mul_assoc,
    mul_assoc (H ^ (α - β)), hinv, mul_one, ← mul_assoc]
  congr 1
  have e : ∀ x : ℚ, algebraMap ℚ (PowerSeries CohField) x = PowerSeries.C (x : CohField) :=
    fun x => by rw [PowerSeries.algebraMap_apply]; simp
  rw [e, e, ← map_mul]
  congr 1
  push_cast
  field_simp

variable {E : Type*} [Field E] [Algebra CohField E]

/-- **`ph:vanishing`.**  Let `A`, `B` be Schur-equal distinct coarse diagrams, `F` the neutral
fine field, over which the positive coarse letters are independent, and `𝓡` the whole moving
homomorphism of `ph:stationary-packet`, fixing constants and sending `ϑ` to `H`.  Let the second
response be `f = P(ϑ) / Q(ϑ)`, rational in the returned clock, of fine weight `w` where `ϑ` has
weight `ρ` (the scaling `ϑ ↦ 2^ρ ϑ` multiplies `f` by `2^w`), with `w > 2ρ`.  If the stationary
identity `𝒯_{G,C}(z f(H)) + z D 𝓡(ψ₀) ≡ 0` holds through `z^{2M-1}`, then `f = 0`. -/
theorem stationary_vanishing {n : ℕ} {A B : BetaDiagram (n + 1)} (hA : A.Connected)
    (hAn : A.col (Fin.last n) = 0) (hBn : B.col (Fin.last n) = 0) (h : A.schur = B.schur)
    (hne : A ≠ B)
    (F : Subfield E) (hϑ : algebraMap CohField E (cohLetters 0) ∈ F)
    (hind : AlgebraicIndependent F
      (fun i : Set.Ioo 0 (span A) => algebraMap CohField E (cohLetters i)))
    (𝓡 : F →+* TruncSeries E (2 * span A))
    (hRc : ∀ (a : F) (f : PowerSeries E), 𝓡 a = truncMk E _ f →
      PowerSeries.constantCoeff f = (a : E))
    (hRϑ : 𝓡 ⟨algebraMap CohField E (cohLetters 0), hϑ⟩ =
      truncMk E _ (PowerSeries.map (algebraMap CohField E) letterSeries))
    (P Q : ℚ[X]) (hQ : Q ≠ 0) {ρ w : ℕ} (hw : 2 * ρ < w)
    (hhom : P.comp (Polynomial.C ((2 : ℚ) ^ ρ) * X) * Q =
      Polynomial.C ((2 : ℚ) ^ w) * P * Q.comp (Polynomial.C ((2 : ℚ) ^ ρ) * X))
    (ψ₀ : F)
    (heq : truncMk E _ ((((clippedOp (span A) (coframe A) (coframe B)
          (PowerSeries.X * ratSeries P Q letterSeries)).map (algebraMap CohField E) : E[X]) :
          PowerSeries E)) +
      truncMk E _ (PowerSeries.X * (((defect A B).map (algebraMap CohField E) : E[X]) :
        PowerSeries E)) * 𝓡 ψ₀ = 0) :
    P = 0 := by
  by_contra hP
  -- the weight of the clock is positive
  have hρ : 0 < ρ := by
    rcases Nat.eq_zero_or_pos ρ with h0 | h0
    · exfalso
      subst h0
      simp only [pow_zero, map_one, one_mul, comp_X] at hhom
      have h1 : (1 - Polynomial.C ((2 : ℚ) ^ w)) * (P * Q) = 0 := by linear_combination hhom
      rcases mul_eq_zero.mp h1 with h2 | h2
      · have h3 := congrArg (Polynomial.coeff · 0) h2
        simp only [coeff_sub, coeff_one_zero, coeff_C_zero, coeff_zero] at h3
        have : (2 : ℚ) ^ w = 2 ^ 0 := by rw [pow_zero]; linarith
        have := pow_right_injective₀ (by norm_num : (0 : ℚ) < 2) (by norm_num) this
        omega
      · exact mul_ne_zero hP hQ h2
    · exact h0
  have hc : ∀ k : ℕ, 0 < k → ((2 : ℚ) ^ ρ) ^ k ≠ 1 := by
    intro k hk h1
    rw [← pow_mul] at h1
    have := (pow_eq_one_iff_of_nonneg (by norm_num : (0 : ℚ) ≤ 2) (by positivity)).mp h1
    norm_num at this
  obtain ⟨hmono, hd⟩ := eq_monomial_of_scaling hP hQ (by positivity) hc hhom
  obtain ⟨hab, -⟩ := exponent_of_weight (lam := 2) (by norm_num) hd hw
  set p := P.trailingCoeff
  set q := Q.trailingCoeff
  have hp : p ≠ 0 := trailingCoeff_nonzero_iff_nonzero.mpr hP
  have hq : q ≠ 0 := trailingCoeff_nonzero_iff_nonzero.mpr hQ
  have hrs := ratSeries_eq_monomial hQ hq (by omega) hmono
  have hcq : (p / q : ℚ) ≠ 0 := div_ne_zero hp hq
  refine hne (stationary_field_descent hA hAn hBn h F hϑ hind 𝓡 hRc hRϑ hcq
    (p := P.natTrailingDegree - Q.natTrailingDegree) (by omega) ψ₀ ?_)
  rw [hrs, mul_left_comm, clippedOp_C_mul, Polynomial.map_mul, Polynomial.map_C, coe_mul,
    coe_C, map_ratCast] at heq
  exact heq

end SkewRibbonRecognition
