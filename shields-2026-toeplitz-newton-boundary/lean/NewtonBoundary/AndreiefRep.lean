import Mathlib
import Shields.Analysis.Calculus.TaylorCoeff
import Shields.MeasureTheory.Integral.CircleAndreief

/-!
# The exact Andréief representation of the staircase minor

Formalizes `shields-2026-toeplitz-newton-boundary.tex`, appendix A «Finite Newton-face
classification» (`app:Newton-proof`), `lem:appNF-Andreief` (`eq:appNF-Dnk`,
`eq:appNF-Andreief`).

With `c_m(u)` the Taylor coefficients of the local family `F(·,u)` and

    𝒟_{n,k}(u) = det[c_{n-i+j}(u)]_{i,j=1}^k

the staircase determinant `eq:appNF-Dnk`, what is proved is

    𝒟_{n,k}(u) = (σ_k / (k!(2πi)^k)) ∫_{Γ₀^k} Δ(t)² ∏_a F(t_a,u) t_a^{-n-k} dt_a,
    σ_k = (-1)^{k(k-1)/2},

which is `eq:appNF-Andreief`, together with the discharge of its coefficient
hypothesis: for `F(·,u)` holomorphic on the closed disc bounded by `Γ₀`, the Taylor
coefficients at the origin really are the Cauchy coefficients
`(2πi)^{-1} ∮_{Γ₀} F(t,u) t^{-m-1} dt`, and those vanish for `m < 0`.  A rank-one
corollary `𝒟_{n,1} = c_n` is derived through the general identity, so it tests the
constant `σ_k/(k!(2πi)^k)` rather than restating the hypothesis.

The contour machinery — the polycircle, its `k`-fold integral, Fubini, permutation
invariance, the two Vandermonde sums and the integral Andréief identity itself — lives in
`Shields.MeasureTheory.Integral.CircleAndreief`, shared across the papers in this
repository and written in the form a Mathlib pull request would take.  It is re-exported
below, so every reference here resolves unqualified.

Scope.  `F` enters the contour identity only through continuity on the circle `|t| = ρ`;
no analyticity is used there, and the order `n` is an arbitrary integer, so nothing forces
`c_m` to vanish for negative `m`.  Analyticity is used only to discharge the coefficient
hypothesis, where `F` is asked to be complex differentiable on the closed disc `|t| ≤ ρ`.
The `u`-dependence of the paper's `F(·,u)` is inert throughout: every statement below is
for one fixed parameter value, and the paper's `u` is carried by instantiating `F`.

Sorry-free.
-/

open scoped Real BigOperators
open MeasureTheory Complex Set

namespace NewtonBoundary

/-! ## The contour machinery

The polycircle, its `k`-fold integral, Fubini, permutation invariance, the two Vandermonde
sums and the integral Andréief identity itself live in
`Shields.MeasureTheory.Integral.CircleAndreief`, shared across the papers in this repository
and written in the form a Mathlib pull request would take.  They are re-exported here so that
every reference below resolves unqualified. -/

export Shields (polyCircle mem_polyCircle circleMap_mem_polyCircle ne_zero_of_mem_polyCircle
  angleMeasure circleIntegralPow CircleIntegrablePow angleMeasure_eq_box
  circleIntegralPow_eq_torusIntegral circleIntegralPow_congr circleIntegralPow_const_mul
  circleIntegralPow_finset_sum circleIntegralPow_prod circleIntegralPow_comp_perm
  circleIntegralPow_sub norm_circleIntegralPow_le
  CircleIntegrablePow.comp_perm CircleIntegrablePow.of_continuousOn CircleIntegrablePow.const_mul
  vandermondeProd vandermondeProd_eq_det vandermondeProd_comp_perm sum_sign_prod_pow
  sum_card_Ioi sign_finRevPerm sum_sign_prod_zpow_neg continuousOn_polyCircle_prod
  continuous_vandermondeProd det_staircase_eq_circleIntegralPow)

/-! ## The paper's statement

`eq:appNF-Dnk` and `eq:appNF-Andreief` in the notation of appendix A. -/

/-- The staircase determinant `𝒟_{n,k}` of `eq:appNF-Dnk`, formed from the pencil
coefficients `c`.  Indices are zero-based, so the entry in row `i` and column `j` is
`c (n - i + j)`; the paper's one-based `\det[c_{n-i+j}]_{i,j=1}^k` is the same matrix. -/
noncomputable def Dnk (c : ℤ → ℂ) (n : ℤ) (k : ℕ) : ℂ :=
  (Matrix.of fun i j : Fin k => c (n - (i.val : ℤ) + (j.val : ℤ))).det

/-- The Andréief subset sign `σ_k = (-1)^{k(k-1)/2}` of `eq:appNF-Andreief`. -/
noncomputable def sigmaSign (k : ℕ) : ℂ := (-1) ^ (k * (k - 1) / 2)

/-- **The exact Andréief representation**, `lem:appNF-Andreief`, `eq:appNF-Andreief`.
`Γ₀` is the circle `|t| = ρ` about the origin, `F` stands for the paper's `F(·,u)` at a
fixed parameter value, and `hc` is the paper's identification of the pencil coefficients
`c_m(u) = (2πi)^{-1} ∮_{Γ₀} F(t,u) t^{-m-1} dt`.  Then

    𝒟_{n,k} = (σ_k / (k!(2πi)^k)) ∫_{Γ₀^k} Δ(t)² ∏_a F(t_a) t_a^{-n-k} dt_a . -/
theorem appNF_andreief {k : ℕ} {ρ : ℝ} {F : ℂ → ℂ} (n : ℤ) (hρ : 0 < ρ)
    (hF : ContinuousOn F (Metric.sphere 0 ρ)) {c : ℤ → ℂ}
    (hc : ∀ m : ℤ, c m = (2 * π * I)⁻¹ * ∮ t in C(0, ρ), F t * t ^ (-m - 1)) :
    Dnk c n k
      = sigmaSign k / ((Nat.factorial k : ℂ) * (2 * π * I) ^ k)
        * circleIntegralPow k ρ
            (fun t => vandermondeProd t ^ 2 * ∏ a, F (t a) * t a ^ (-n - (k : ℤ))) :=
  det_staircase_eq_circleIntegralPow n hρ hF hc

/-! ## The coefficient hypothesis, discharged

The paper's `c_m(u)` are the Taylor coefficients of `F(·,u)` at the origin.  For `F`
complex differentiable on the closed disc `|t| ≤ ρ` bounded by `Γ₀`, those coefficients do
satisfy the hypothesis `hc` of `appNF_andreief`: at index `m ≥ 0` this is Cauchy's
integral formula for derivatives, and at `m < 0` the integrand is holomorphic on the disc,
so the integral vanishes. -/

/-! The Taylor coefficient, and Cauchy's formula for it, are
`Shields.Analysis.Calculus.TaylorCoeff`. -/

export Shields (taylorCoeff taylorCoeff_eq_circleIntegral)

variable {ρ : ℝ} {F : ℂ → ℂ}

/-- At a negative index the integrand `F(z) z^{-m-1}` is holomorphic on the closed disc,
so the coefficient integral vanishes. -/
theorem circleIntegral_coeff_eq_zero_of_neg (hρ : 0 < ρ)
    (hF : DifferentiableOn ℂ F (Metric.closedBall 0 ρ)) {m : ℤ} (hm : m < 0) :
    (∮ z in C(0, ρ), F z * z ^ (-m - 1)) = 0 := by
  obtain ⟨j, hj⟩ : ∃ j : ℕ, -m - 1 = (j : ℤ) :=
    ⟨(-m - 1).toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
  have hcirc : (∮ z in C(0, ρ), F z * z ^ (-m - 1)) = ∮ z in C(0, ρ), F z * z ^ j := by
    refine circleIntegral.integral_congr hρ.le fun z _ => ?_
    rw [hj, zpow_natCast]
  rw [hcirc]
  refine Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hρ.le
    Set.countable_empty (hF.continuousOn.mul (continuous_pow j).continuousOn) ?_
  intro z hz
  have hnhds : Metric.closedBall (0 : ℂ) ρ ∈ nhds z :=
    mem_nhds_iff.mpr ⟨Metric.ball 0 ρ, Metric.ball_subset_closedBall, Metric.isOpen_ball, hz.1⟩
  exact (hF.differentiableAt hnhds).mul (differentiableAt_pow j)

/-- **The coefficient hypothesis of `appNF_andreief`, discharged.**  For `F` complex
differentiable on the closed disc `|t| ≤ ρ`, the sequence carrying the Taylor coefficients
at nonnegative index and `0` at negative index satisfies
`c_m = (2πi)^{-1} ∮_{Γ₀} F(t) t^{-m-1} dt` for every `m : ℤ`. -/
theorem taylorCoeff_satisfies_hc (hρ : 0 < ρ)
    (hF : DifferentiableOn ℂ F (Metric.closedBall 0 ρ)) (m : ℤ) :
    (if 0 ≤ m then taylorCoeff F m.toNat else 0)
      = (2 * π * I)⁻¹ * ∮ z in C(0, ρ), F z * z ^ (-m - 1) := by
  by_cases hm : 0 ≤ m
  · rw [ite_eq_left hm, ← taylorCoeff_eq_circleIntegral hρ hF m.toNat, Int.toNat_of_nonneg hm]
  · rw [ite_eq_right hm, circleIntegral_coeff_eq_zero_of_neg hρ hF (by omega), mul_zero]

/-- `eq:appNF-Andreief` with the coefficient hypothesis discharged: for `F` complex
differentiable on the closed disc bounded by `Γ₀`, the staircase determinant of its Taylor
coefficients is the `k`-fold contour integral. -/
theorem appNF_andreief_of_differentiableOn {k : ℕ} (n : ℤ) (hρ : 0 < ρ)
    (hF : DifferentiableOn ℂ F (Metric.closedBall 0 ρ)) :
    Dnk (fun m => if 0 ≤ m then taylorCoeff F m.toNat else 0) n k
      = sigmaSign k / ((Nat.factorial k : ℂ) * (2 * π * I) ^ k)
        * circleIntegralPow k ρ
            (fun t => vandermondeProd t ^ 2 * ∏ a, F (t a) * t a ^ (-n - (k : ℤ))) :=
  appNF_andreief n hρ (hF.continuousOn.mono Metric.sphere_subset_closedBall)
    (taylorCoeff_satisfies_hc hρ hF)

/-! ## Rank-one and sign checks

`σ_k` at the first four ranks, and the collapse of `eq:appNF-Andreief` at `k = 1`. -/

theorem sigmaSign_one : sigmaSign 1 = 1 := by norm_num [sigmaSign]

theorem sigmaSign_two : sigmaSign 2 = -1 := by norm_num [sigmaSign]

theorem sigmaSign_three : sigmaSign 3 = -1 := by norm_num [sigmaSign]

theorem sigmaSign_four : sigmaSign 4 = 1 := by norm_num [sigmaSign]

/-- The `1 × 1` staircase determinant is the coefficient itself. -/
theorem Dnk_one (c : ℤ → ℂ) (n : ℤ) : Dnk c n 1 = c n := by
  simp [Dnk]

/-- **Rank-one check on the constant of `eq:appNF-Andreief`.**  At `k = 1` the right-hand
side collapses to `(2πi)^{-1} ∮_{Γ₀} F(t) t^{-n-1} dt`, which is `c_n`.  The proof runs
through `appNF_andreief`, so it tests `σ_k/(k!(2πi)^k)` and the `Δ(t)²` factor rather than
restating `hc`. -/
theorem Dnk_one_of_andreief (n : ℤ) (hρ : 0 < ρ)
    (hF : ContinuousOn F (Metric.sphere 0 ρ)) {c : ℤ → ℂ}
    (hc : ∀ m : ℤ, c m = (2 * π * I)⁻¹ * ∮ t in C(0, ρ), F t * t ^ (-m - 1)) :
    Dnk c n 1 = c n := by
  have hv : ∀ t : Fin 1 → ℂ, vandermondeProd t = 1 := fun t => by simp [vandermondeProd]
  have hrw : (fun t : Fin 1 → ℂ =>
        vandermondeProd t ^ 2 * ∏ a, F (t a) * t a ^ (-n - ((1 : ℕ) : ℤ)))
      = fun t : Fin 1 → ℂ => ∏ a, (fun (_ : Fin 1) (z : ℂ) => F z * z ^ (-n - 1)) a (t a) := by
    funext t
    rw [hv t]
    push_cast
    ring
  have hprod : circleIntegralPow 1 ρ
        (fun t => vandermondeProd t ^ 2 * ∏ a, F (t a) * t a ^ (-n - ((1 : ℕ) : ℤ)))
      = ∮ z in C(0, ρ), F z * z ^ (-n - 1) := by
    rw [hrw, circleIntegralPow_prod ρ (fun _ z => F z * z ^ (-n - 1))]
    simp
  rw [appNF_andreief (k := 1) n hρ hF hc, hprod, hc n, sigmaSign_one]
  norm_num

end NewtonBoundary
