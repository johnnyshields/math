-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ToepMixedHhom.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ToepMixedHhom.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ToepMixedHhom.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.ToepEulerHom
import SkewRibbonRecognition.Cofaces.ToepMixedClockRat
import Mathlib.RingTheory.Algebraic.MvPolynomial

/-!
# The scaling relation of a clock-rational element

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:vanishing`: a coordinate-field element
`x = P(ϑ)/Q(ϑ)` with the Euler relation `ρ ϑ ∂_ϑ x = w x` has
`P(2^ρ ϑ) Q(ϑ) = 2^w P(ϑ) Q(2^ρ ϑ)` as polynomials in one variable, the form consumed by the
stationary vanishing.

* `eval₂_coordElt_injective`, `partialField_eval₂_clock`.
* `hhom_of_clock_euler`.
* `mixed_F2_hhom`, `mixed_dF1_hhom`: the data for the second response and for the clock
  derivative of the first.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewRibbonRecognition

open Polynomial

attribute [local instance] Classical.propDecidable

noncomputable local instance (priority := 2000) oreAlgTH {ι : Type*} :
    Algebra ℚ (CoordField ι) := OreLocalization.instAlgebra

section Clock

variable {ι : Type*} [DecidableEq ι]

theorem eval₂_coordElt_eq (c₀ : ι) (R : ℚ[X]) :
    algebraMap (MvPolynomial ι ℚ) (CoordField ι)
        (Polynomial.eval₂ (MvPolynomial.C : ℚ →+* MvPolynomial ι ℚ) (MvPolynomial.X c₀) R) =
      R.eval₂ (Rat.castHom (CoordField ι)) (coordElt c₀) := by
  rw [Polynomial.hom_eval₂]
  have : (algebraMap (MvPolynomial ι ℚ) (CoordField ι)).comp
      (MvPolynomial.C : ℚ →+* MvPolynomial ι ℚ) = Rat.castHom (CoordField ι) :=
    RingHom.ext_rat _ _
  rw [this]; rfl

theorem eval₂_coordElt_injective (c₀ : ι) :
    Function.Injective (fun R : ℚ[X] => R.eval₂ (Rat.castHom (CoordField ι)) (coordElt c₀)) := by
  intro R S h
  simp only at h
  rw [← eval₂_coordElt_eq, ← eval₂_coordElt_eq] at h
  have h2 := IsFractionRing.injective (MvPolynomial ι ℚ) (CoordField ι) h
  have hinj : Function.Injective (Polynomial.aeval (MvPolynomial.X c₀ : MvPolynomial ι ℚ) :
      ℚ[X] →ₐ[ℚ] MvPolynomial ι ℚ) :=
    transcendental_iff_injective.mp (MvPolynomial.transcendental_X ℚ c₀)
  apply hinj
  simpa [Polynomial.aeval_def] using h2

theorem partialField_eval₂_clock (c₀ : ι) (R : ℚ[X]) :
    partialField c₀ (R.eval₂ (Rat.castHom (CoordField ι)) (coordElt c₀)) =
      (derivative R).eval₂ (Rat.castHom (CoordField ι)) (coordElt c₀) := by
  rw [← eval₂_coordElt_eq, ← eval₂_coordElt_eq, partialField_algebraMap]
  congr 1
  induction R using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval₂_add, map_add, derivative_add, hp, hq]
  | monomial n a =>
    rw [derivative_monomial, Polynomial.eval₂_monomial, Polynomial.eval₂_monomial]
    rw [Derivation.leibniz, Derivation.leibniz_pow]
    simp [MvPolynomial.pderiv_X, MvPolynomial.pderiv_C, smul_eq_mul]
    ring

/-- **The Euler relation of a clock-rational element, as a polynomial identity.** -/
theorem euler_poly_of_clock (c₀ : ι) (x : CoordField ι) (P Q : ℚ[X])
    (hQe : Q.eval₂ (Rat.castHom (CoordField ι)) (coordElt c₀) ≠ 0)
    (hPQ : x * Q.eval₂ (Rat.castHom (CoordField ι)) (coordElt c₀) =
      P.eval₂ (Rat.castHom (CoordField ι)) (coordElt c₀))
    {ρ w : ℕ}
    (hE : (ρ : CoordField ι) * (coordElt c₀ * partialField c₀ x) = (w : CoordField ι) * x) :
    C (ρ : ℚ) * (theta P * Q - P * theta Q) = C (w : ℚ) * (P * Q) := by
  classical
  set Qe := Q.eval₂ (Rat.castHom (CoordField ι)) (coordElt c₀) with hQedef
  set Pe := P.eval₂ (Rat.castHom (CoordField ι)) (coordElt c₀) with hPedef
  have hQ' := partialField_eval₂_clock c₀ Q
  have hP' := partialField_eval₂_clock c₀ P
  have h1 := congrArg (partialField c₀) hPQ
  rw [Derivation.leibniz, hQ', hP'] at h1
  simp only [smul_eq_mul] at h1
  apply eval₂_coordElt_injective c₀
  show Polynomial.eval₂ _ _ _ = Polynomial.eval₂ _ _ _
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_sub, Polynomial.eval₂_C, theta,
    Polynomial.eval₂_X]
  rw [← hQedef, ← hPedef]
  have e2 : Polynomial.eval₂ (Rat.castHom (CoordField ι)) (coordElt c₀) (derivative P) =
      partialField c₀ x * Qe + x * Polynomial.eval₂ (Rat.castHom (CoordField ι)) (coordElt c₀)
        (derivative Q) := by
    rw [← h1]; ring
  rw [e2, ← hPQ]
  simp only [eq_ratCast (Rat.castHom (CoordField ι)), Rat.cast_natCast, RingHom.coe_comp]
  linear_combination Qe ^ 2 * hE

/-- **The Euler relation of a clock-rational element gives the scaling relation.** -/
theorem hhom_of_clock_euler (c₀ : ι) (x : CoordField ι) (P Q : ℚ[X]) (hQ : Q ≠ 0)
    (hQe : Q.eval₂ (Rat.castHom (CoordField ι)) (coordElt c₀) ≠ 0)
    (hPQ : x * Q.eval₂ (Rat.castHom (CoordField ι)) (coordElt c₀) =
      P.eval₂ (Rat.castHom (CoordField ι)) (coordElt c₀))
    {ρ w : ℕ} (hρ : 0 < ρ)
    (hE : (ρ : CoordField ι) * (coordElt c₀ * partialField c₀ x) = (w : CoordField ι) * x) :
    P.comp (C ((2 : ℚ) ^ ρ) * X) * Q = C ((2 : ℚ) ^ w) * P * Q.comp (C ((2 : ℚ) ^ ρ) * X) := by
  by_cases hP : P = 0
  · subst hP; simp
  · exact hhom_of_euler hP hQ hρ (euler_poly_of_clock c₀ x P Q hQe hPQ hE)

/-- **A clock-rational element of positive weight is a monomial in the clock.** -/
theorem monomial_of_clock_euler (c₀ : ι) (x : CoordField ι) (P Q : ℚ[X]) (hQ : Q ≠ 0)
    (hQe : Q.eval₂ (Rat.castHom (CoordField ι)) (coordElt c₀) ≠ 0)
    (hPQ : x * Q.eval₂ (Rat.castHom (CoordField ι)) (coordElt c₀) =
      P.eval₂ (Rat.castHom (CoordField ι)) (coordElt c₀))
    {ρ w : ℕ} (hρ : 0 < ρ) (hw : 0 < w)
    (hE : (ρ : CoordField ι) * (coordElt c₀ * partialField c₀ x) = (w : CoordField ι) * x) :
    ∃ (c : ℚ) (m : ℕ), 0 < m ∧ x = (c : CoordField ι) * coordElt c₀ ^ m := by
  by_cases hP : P = 0
  · subst hP
    refine ⟨0, 1, Nat.one_pos, ?_⟩
    have : x * Q.eval₂ (Rat.castHom (CoordField ι)) (coordElt c₀) = 0 := by simpa using hPQ
    simpa [hQe] using this
  · obtain ⟨c, m, hm, hPeq⟩ := monomial_of_euler hP hQ hρ hw (euler_poly_of_clock c₀ x P Q hQe hPQ hE)
    refine ⟨c, m, hm, ?_⟩
    apply mul_right_cancel₀ hQe
    rw [hPQ, hPeq]
    simp [Polynomial.eval₂_mul]

end Clock

variable {L : LandingData} {t : ℕ} {k : ℕ} {δ : ℤ} {B₀ C₀ : Fin k → ℤ} {s : ℕ}

/-- **The scaling data of the second response `F₂` and of the clock derivative `∂_ϑ F₁`.**  Both
are quotients `P(ϑ)/Q(ϑ)` of polynomials in the clock with
`P(2^ρ ϑ) Q(ϑ) = 2^w P(ϑ) Q(2^ρ ϑ)`, where `ρ = s - t` and `w` is the fine weight (for `F₂`,
`w = s - (i - δ) + 2r`, which is `r + k - t` on the active line `i + k = r + s + t + δ`; for
`∂_ϑ F₁`, `w = r + t - i + δ`).

Reading of `f` for the stationary vanishing: the supplied second response `f` of `ph:vanishing`
is the fine `F₂` (weight `nr + s + δ - j` at `n = 2`).  In
`mixed_wave_second_response_private` the second response of the chart with waves is
`F₂ + ∑_j A_{o j} · wave_j - (∂_ϑ F₁) · coeff₁(returnedTail)`: the last summand is the first-order
Taylor piece of the returned-clock substitution `ϑ ↦ ϑ - ∑ R_ℓ u^ℓ` applied to the first response,
so it is carried by the moving homomorphism, while `F₂` is the `ϑ`-rational response.
`∂_ϑ F₁` has the same data, for the Taylor structure. -/
theorem mixed_b2_hhom (hl : MixedWholeLists L B₀ C₀)
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat B₀ C₀).det)
    (hin : ∀ o, inKind L o = false → 0 ≤ (inPos L o : ℤ) - δ)
    (hmateP : ∀ k ∈ lowPPositions L, ∃ p : OutsideP L.μ.E L.μ.width,
      p.val.toNat = L.μ.period.toNat + k)
    (hmateG : ∀ k ∈ lowGPositions L t, k ≠ s → ∃ g : OutsideG L.μ.E L.μ.width,
      g.val.toNat = L.μ.period.toNat + k)
    (σ : Fin k) (hσ : C₀ σ = s) (hs : s ∈ lowGPositions L t) (hst : t < s)
    (hF2 : ∀ o j, partialField (inFine L j)
      (fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ 2 o) = 0)
    (hF3 : ∀ o j, partialField (inFine L j)
      (fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ 3 o) = 0)
    (o : OutIn L)
    (hAconst : ∀ j, partialField (clockG L s) (partialField (inFine L j)
      (fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ 1 o)) = 0)
    (ρ w₂ w₁ : ℕ) (hρ : (ρ : ℤ) = (s : ℤ) - t)
    (hw₂ : (w₂ : ℤ) = s - ((inPos L o : ℤ) - δ) + L.μ.period.toNat * 2)
    (hw₁ : (w₁ : ℤ) = (L.μ.period.toNat : ℤ) + t - (inPos L o : ℤ) + δ) :
    (∃ P Q : Polynomial ℚ, Q ≠ 0 ∧
      Q.eval₂ (Rat.castHom (CoordField (FineCoords L))) (coordElt (clockG L s)) ≠ 0 ∧
      fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ 2 o *
          Q.eval₂ (Rat.castHom (CoordField (FineCoords L))) (coordElt (clockG L s)) =
        P.eval₂ (Rat.castHom (CoordField (FineCoords L))) (coordElt (clockG L s)) ∧
      P.comp (C ((2 : ℚ) ^ ρ) * X) * Q =
        C ((2 : ℚ) ^ w₂) * P * Q.comp (C ((2 : ℚ) ^ ρ) * X)) ∧
    (∃ P Q : Polynomial ℚ, Q ≠ 0 ∧
      Q.eval₂ (Rat.castHom (CoordField (FineCoords L))) (coordElt (clockG L s)) ≠ 0 ∧
      partialField (clockG L s) (fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ 1 o) *
          Q.eval₂ (Rat.castHom (CoordField (FineCoords L))) (coordElt (clockG L s)) =
        P.eval₂ (Rat.castHom (CoordField (FineCoords L))) (coordElt (clockG L s)) ∧
      P.comp (C ((2 : ℚ) ^ ρ) * X) * Q =
        C ((2 : ℚ) ^ w₁) * P * Q.comp (C ((2 : ℚ) ^ ρ) * X)) := by
  obtain ⟨⟨P, Q, hQ, hQe, hPQ, hE⟩, ⟨P', Q', hQ', hQe', hPQ', hE'⟩⟩ :=
    mixed_b2_clock_data hl hD hin hmateP hmateG σ hσ hs hF2 hF3 o hAconst
  have hρK : ((((s : ℤ) - t : ℤ)) : CoordField (FineCoords L)) = (ρ : CoordField (FineCoords L)) := by
    rw [← hρ]; simp
  have hρ0 : 0 < ρ := by omega
  refine ⟨⟨P, Q, hQ, hQe, hPQ, ?_⟩, ⟨P', Q', hQ', hQe', hPQ', ?_⟩⟩
  · refine hhom_of_clock_euler (clockG L s) _ P Q hQ hQe hPQ hρ0 ?_
    rw [← hρK, hE, ← hw₂]; simp
  · refine hhom_of_clock_euler (clockG L s) _ P' Q' hQ' hQe' hPQ' hρ0 ?_
    rw [← hρK, hE', ← hw₁]; simp


/-- **`F₂` and `∂_ϑ F₁` are monomials in the clock** when their weights are positive. -/
theorem mixed_b2_monomial (hl : MixedWholeLists L B₀ C₀)
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat B₀ C₀).det)
    (hin : ∀ o, inKind L o = false → 0 ≤ (inPos L o : ℤ) - δ)
    (hmateP : ∀ k ∈ lowPPositions L, ∃ p : OutsideP L.μ.E L.μ.width,
      p.val.toNat = L.μ.period.toNat + k)
    (hmateG : ∀ k ∈ lowGPositions L t, k ≠ s → ∃ g : OutsideG L.μ.E L.μ.width,
      g.val.toNat = L.μ.period.toNat + k)
    (σ : Fin k) (hσ : C₀ σ = s) (hs : s ∈ lowGPositions L t) (hst : t < s)
    (hF2 : ∀ o j, partialField (inFine L j)
      (fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ 2 o) = 0)
    (hF3 : ∀ o j, partialField (inFine L j)
      (fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ 3 o) = 0)
    (o : OutIn L)
    (hAconst : ∀ j, partialField (clockG L s) (partialField (inFine L j)
      (fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ 1 o)) = 0)
    (ρ w₂ w₁ : ℕ) (hρ : (ρ : ℤ) = (s : ℤ) - t) (hw₂pos : 0 < w₂) (hw₁pos : 0 < w₁)
    (hw₂ : (w₂ : ℤ) = s - ((inPos L o : ℤ) - δ) + L.μ.period.toNat * 2)
    (hw₁ : (w₁ : ℤ) = (L.μ.period.toNat : ℤ) + t - (inPos L o : ℤ) + δ) :
    (∃ (c : ℚ) (m : ℕ), 0 < m ∧ fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ 2 o =
        (c : CoordField (FineCoords L)) * coordElt (clockG L s) ^ m) ∧
    (∃ (c : ℚ) (m : ℕ), 0 < m ∧
      partialField (clockG L s) (fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ 1 o) =
        (c : CoordField (FineCoords L)) * coordElt (clockG L s) ^ m) := by
  obtain ⟨⟨P, Q, hQ, hQe, hPQ, hE⟩, ⟨P', Q', hQ', hQe', hPQ', hE'⟩⟩ :=
    mixed_b2_clock_data hl hD hin hmateP hmateG σ hσ hs hF2 hF3 o hAconst
  have hρK : ((((s : ℤ) - t : ℤ)) : CoordField (FineCoords L)) = (ρ : CoordField (FineCoords L)) := by
    rw [← hρ]; simp
  have hρ0 : 0 < ρ := by omega
  refine ⟨?_, ?_⟩
  · refine monomial_of_clock_euler (clockG L s) _ P Q hQ hQe hPQ hρ0 hw₂pos ?_
    rw [← hρK, hE, ← hw₂]; simp
  · refine monomial_of_clock_euler (clockG L s) _ P' Q' hQ' hQe' hPQ' hρ0 hw₁pos ?_
    rw [← hρK, hE', ← hw₁]; simp

end SkewRibbonRecognition.Comparison
