/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Shields
-/
import NewtonBoundary.HankelForm
import NewtonBoundary.Hankel
import NewtonBoundary.ResidueMoment

/-!
# The forward implication of `lem:appNF-effective-rank`, from the polynomials

Formalizes `shields-2026-toeplitz-newton-boundary.tex`, appendix A (`app:Newton-proof`):

> Since `qe^zH_1` is entire, `L(P_1q) = \frac1{2\pi i}\int_\Gamma qe^zH_1\,dz = 0` for every
> polynomial `q`, so `L` annihilates the ideal `(P_1)` and factors through `\C[z]/(P_1)`.  That
> quotient has dimension `r_{\mathrm{eff}}`, so the moment matrix has rank at most
> `r_{\mathrm{eff}}` and every minor of size `k > r_{\mathrm{eff}}` vanishes.

`Hankel.hankel_det_eq_zero` carries the linear-algebra half — moments obeying a linear
recurrence of order `d` have every Hankel determinant of size `k > d` equal to zero.  What is
added here is the analytic half, which supplies the recurrence from a factorization
`P = gP_1`, `H = gH_1`: `L` annihilating `(P_1)` says exactly that

> `\sum_{l\le\deg P_1}(P_1)_l\,\varpi_{s+l} = 0`  for every `s`,

`profileMoment_recurrence`, and dividing by the leading coefficient of `P_1` puts it in the
form `Hankel.hankel_det_eq_zero` consumes.  The contour integral vanishes because
`z^se^zH_1(z)` is entire — `Profile.circleIntegral_exp_mul_poly_eq_zero` — and no property of
the multiplicities of `P` enters anywhere.

The hypothesis is a *factorization*, not a gcd: any common factor `g` will do, and taking the
one of largest degree is what makes `\deg P_1 = r_{\mathrm{eff}}` and the conclusion sharp.

Sorry-free.
-/

open Complex Finset Polynomial

open scoped Real

namespace NewtonBoundary

/-- A contour admitting `P` forces `P ≠ 0`: otherwise every point is a root. -/
theorem ne_zero_of_rootsInside {P : ℂ[X]} {ρ : ℝ} (hρ : 0 < ρ) (h : RootsInside P ρ) :
    P ≠ 0 := by
  intro hP
  have hz := h (ρ : ℂ) (by rw [hP]; simp)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ] at hz
  exact lt_irrefl ρ hz

/-- **`L` annihilates the ideal `(P_1)`.**  With `P = gP_1` and `H = gH_1`, the moments of
`e^zH/P` obey the linear relation carried by the coefficients of `P_1`: the integrand of
`\sum_l(P_1)_l\varpi_{s+l}` is `z^se^zH_1(z)`, which is entire. -/
theorem profileMoment_recurrence {H P g P₁ H₁ : ℂ[X]} {ρ : ℝ} (hρ : 0 < ρ)
    (hP : RootsInside P ρ) (hPg : P = g * P₁) (hHg : H = g * H₁) (s : ℕ) :
    ∑ l ∈ Finset.range (P₁.natDegree + 1), P₁.coeff l * profileMoment H P ρ (s + l) = 0 := by
  have hcont : ∀ l : ℕ, ContinuousOn
      (fun z => Complex.exp z * (H.eval z / P.eval z) * z ^ (s + l)) (Metric.sphere (0 : ℂ) ρ) := by
    intro l
    have := continuousOn_expWeight (H := H) (P := P) hP 1
    simp only [one_mul] at this
    exact this.mul ((continuous_pow (s + l)).continuousOn)
  have hint : ∀ l ∈ Finset.range (P₁.natDegree + 1), CircleIntegrable
      (fun z => P₁.coeff l * (Complex.exp z * (H.eval z / P.eval z) * z ^ (s + l)))
      0 ρ := by
    intro l _
    exact ((continuousOn_const.mul (hcont l)).circleIntegrable hρ.le)
  -- pull the normalization out and turn the sum of integrals into one integral
  have hstep : ∑ l ∈ Finset.range (P₁.natDegree + 1), P₁.coeff l * profileMoment H P ρ (s + l)
      = (2 * (Real.pi : ℂ) * I)⁻¹ *
        ∮ z in C((0 : ℂ), ρ),
          ∑ l ∈ Finset.range (P₁.natDegree + 1),
            P₁.coeff l * (Complex.exp z * (H.eval z / P.eval z) * z ^ (s + l)) := by
    rw [circleIntegral_finset_sum _ _ _ _ hint, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [circleIntegral.integral_const_mul, profileMoment, weightMoment]
    ring
  rw [hstep]
  -- pointwise, the sum collapses to the entire function `z^s e^z H₁(z)`
  have hpt : ∀ z ∈ Metric.sphere (0 : ℂ) ρ,
      ∑ l ∈ Finset.range (P₁.natDegree + 1),
          P₁.coeff l * (Complex.exp z * (H.eval z / P.eval z) * z ^ (s + l))
        = Complex.exp z * ((X ^ s * H₁ : ℂ[X]).eval z) := by
    intro z hz
    rw [Metric.mem_sphere, dist_zero_right] at hz
    have hPz : P.eval z ≠ 0 := eval_ne_zero_of_rootsInside hP hz
    have hgz : g.eval z ≠ 0 := by
      intro h
      exact hPz (by rw [hPg, Polynomial.eval_mul, h, zero_mul])
    have hP₁z : P₁.eval z ≠ 0 := by
      intro h
      exact hPz (by rw [hPg, Polynomial.eval_mul, h, mul_zero])
    have hcollapse : ∑ l ∈ Finset.range (P₁.natDegree + 1),
        P₁.coeff l * (Complex.exp z * (H.eval z / P.eval z) * z ^ (s + l))
          = Complex.exp z * (H.eval z / P.eval z) * z ^ s * P₁.eval z := by
      conv_rhs => rw [Polynomial.eval_eq_sum_range (p := P₁)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [pow_add]
      ring
    rw [hcollapse, hPg, hHg]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
    field_simp
  rw [circleIntegral.integral_congr hρ.le hpt, circleIntegral_exp_mul_poly_eq_zero _ hρ.le,
    mul_zero]

/-- **The forward implication of `lem:appNF-effective-rank`.**  If `P` and `H` share a factor
`g` with `\deg(P/g) < k`, then `𝒥_k = 0`.  Taking `g` of largest degree makes `\deg(P/g)` the
paper's `r_{\mathrm{eff}}`, so this is "`r_{\mathrm{eff}} < k` forces `𝒥_k ≡ 0`".  No
hypothesis on the multiplicities of `P` enters. -/
theorem Jk_eq_zero_of_commonFactor {H P g P₁ H₁ : ℂ[X]} {k : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (hP : RootsInside P ρ) (hPg : P = g * P₁) (hHg : H = g * H₁)
    (hk : P₁.natDegree < k) : Jk H P k ρ = 0 := by
  have hP0 : P ≠ 0 := ne_zero_of_rootsInside hρ hP
  have hP₁0 : P₁ ≠ 0 := by
    intro h
    exact hP0 (by rw [hPg, h, mul_zero])
  set D := P₁.natDegree with hD
  have hlc : P₁.coeff D ≠ 0 := by
    rw [hD, Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr hP₁0
  have hrec : ∀ s, profileMoment H P ρ (s + D)
      = ∑ l ∈ Finset.range D, (-(P₁.coeff l) / P₁.coeff D) * profileMoment H P ρ (s + l) := by
    intro s
    have h := profileMoment_recurrence hρ hP hPg hHg s
    rw [Finset.sum_range_succ] at h
    have hsum : ∑ l ∈ Finset.range D, P₁.coeff l * profileMoment H P ρ (s + l)
        = -(P₁.coeff D * profileMoment H P ρ (s + D)) := eq_neg_of_add_eq_zero_left h
    have hexp : ∑ l ∈ Finset.range D, (-(P₁.coeff l) / P₁.coeff D) * profileMoment H P ρ (s + l)
        = (-∑ l ∈ Finset.range D, P₁.coeff l * profileMoment H P ρ (s + l)) / P₁.coeff D := by
      rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [hexp, hsum, neg_neg]
    field_simp
  rw [Jk_eq_hankel_det hρ hP]
  exact hankel_det_eq_zero hrec hk

end NewtonBoundary
