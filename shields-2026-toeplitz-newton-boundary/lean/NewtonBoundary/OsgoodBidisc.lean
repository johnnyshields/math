/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Shields
-/
import Shields.Analysis.Complex.WeierstrassPreparation
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The monomial expansion in two variables

Formalizes the `d = 2` case of `shields-2026-toeplitz-newton-boundary.tex`, appendix A
(`app:Newton-proof`), `eq:appNF-W`:

> `W(x, \mathbf u) = x^r + \sum_{j<r}\sum_{\boldsymbol\kappa\ne 0}
>   a_{j,\boldsymbol\kappa}\,x^j\mathbf u^{\boldsymbol\kappa}`

`WeierstrassExpansion` forms this at one parameter; the Newton polyhedron of `thm:Newton-face`
needs it in several.  The obstruction recorded against `8e45b05` was Osgood's lemma — separate
holomorphy plus continuity giving joint analyticity — with no Osgood, no Hartogs and no polydisc
upstream.

What the expansion actually consumes is weaker than joint analyticity, and is built here:

* `cauchyCoeff` is the Cauchy coefficient as a contour integral rather than as a derivative.  That
  is the whole point — a derivative in `z` says nothing about the parameter, while a contour
  integral in `z` is holomorphic in the parameter by
  `Shields.differentiableOn_circleIntegral_param`, which is `differentiableOn_cauchyCoeff_param`.
* `norm_cauchyCoeff_le` is Cauchy's estimate `‖a_n‖ ≤ M/R^n`, and it is what makes the *double*
  family summable: expanding `c_j` in the second variable inherits `M/R^j` as its own bound, so
  the coefficients obey `‖a_{j,k}‖ ≤ M/(R^jS^k)` and the family is dominated by a product of two
  geometric series.
* `exists_biPowerSeries` assembles them.

So no Osgood is needed for two variables: iterating the one-variable expansion works, provided
the coefficients are kept in contour form.  The same induction gives `d` variables, carrying the
Cauchy estimate as part of the statement; what is built here is the first step past one.

Three hypotheses: holomorphy in each variable separately, joint continuity along the contour, and
a bound on the torus.  The continuity is global in the parameter, which is a genuine assumption
and not a consequence of separate holomorphy — that is Hartogs — but it is the same assumption
`PacketConstruction.PacketFamily` already carries in its `hlog` field at one parameter, and the
Weierstrass coefficients have it because they are contour integrals of a continuous integrand.

`OsgoodPolydisc` does `d` variables by the same induction.  Neither statement subsumes the other:
the `d`-variable one asks for joint continuity in *all* the variables, while this one asks nothing
global of the first variable, only `DifferentiableOn` on the closed disc.

Sorry-free.
-/

open Complex Metric Filter Topology Set

namespace NewtonBoundary

/-! ### The Cauchy coefficient in contour form -/

/-- The `n`-th Taylor coefficient of `f` at the origin, as a contour integral over the circle of
radius `R`.  Contour form rather than `iteratedDeriv` because that is the form whose dependence on
a parameter is visibly holomorphic. -/
noncomputable def cauchyCoeff (f : ℂ → ℂ) (R : ℝ) (n : ℕ) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • ∮ z in C((0 : ℂ), R), z⁻¹ ^ n * z⁻¹ * f z

/-- The coefficient is Mathlib's `cauchyPowerSeries` evaluated on the diagonal. -/
theorem cauchyPowerSeries_apply_eq (f : ℂ → ℂ) (R : ℝ) (n : ℕ) (w : ℂ) :
    (cauchyPowerSeries f 0 R n fun _ => w) = cauchyCoeff f R n * w ^ n := by
  simp only [cauchyPowerSeries, cauchyCoeff, ContinuousMultilinearMap.mkPiRing_apply,
    Fin.prod_const, sub_zero, smul_eq_mul]
  ring_nf

/-- **Cauchy's estimate.**  A bound `M` on the circle of radius `R` gives `‖a_n‖ ≤ M/R^n`. -/
theorem norm_cauchyCoeff_le {f : ℂ → ℂ} {R M : ℝ} (hR : 0 < R) (n : ℕ)
    (hf : ∀ z : ℂ, ‖z‖ = R → ‖f z‖ ≤ M) : ‖cauchyCoeff f R n‖ ≤ M / R ^ n := by
  have hbd : ∀ z ∈ sphere (0 : ℂ) R, ‖z⁻¹ ^ n * z⁻¹ * f z‖ ≤ R⁻¹ ^ n * R⁻¹ * M := by
    intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    have heq : ‖z⁻¹ ^ n * z⁻¹ * f z‖ = R⁻¹ ^ n * R⁻¹ * ‖f z‖ := by
      simp only [norm_mul, norm_pow, norm_inv, hz]
    rw [heq]
    exact mul_le_mul_of_nonneg_left (hf z hz) (by positivity)
  have hint := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hR.le hbd
  have hkey : R * (R⁻¹ ^ n * R⁻¹ * M) = M / R ^ n := by
    have h1 : R * (R⁻¹ ^ n * R⁻¹ * M) = R * R⁻¹ * (R⁻¹ ^ n * M) := by ring
    rw [h1, mul_inv_cancel₀ hR.ne', one_mul, inv_pow, inv_mul_eq_div]
  calc ‖cauchyCoeff f R n‖ ≤ R * (R⁻¹ ^ n * R⁻¹ * M) := hint
    _ = M / R ^ n := hkey

/-- **The one-variable expansion, in contour coefficients.** -/
theorem hasSum_cauchyCoeff {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hd : DifferentiableOn ℂ f (closedBall 0 R)) {z : ℂ} (hz : ‖z‖ < R) :
    HasSum (fun n => cauchyCoeff f R n * z ^ n) (f z) := by
  have hcont : ContinuousOn f (closedBall (0 : ℂ) R) := hd.continuousOn
  have hci : CircleIntegrable f 0 R :=
    (hcont.mono sphere_subset_closedBall).circleIntegrable hR.le
  have hsum := hasSum_cauchyPowerSeries_integral hci hz
  have hzb : z ∈ ball (0 : ℂ) R := by rwa [mem_ball_zero_iff]
  have hcauchy :
      ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ • ∮ ζ in C((0 : ℂ), R), (ζ - (0 + z))⁻¹ • f ζ) = f z := by
    rw [zero_add]
    exact Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
      countable_empty hzb hcont fun x hx => hd.differentiableAt
        (Filter.mem_of_superset (isOpen_ball.mem_nhds hx.1) ball_subset_closedBall)
  rw [hcauchy] at hsum
  refine hsum.congr_fun fun n => ?_
  rw [cauchyPowerSeries_apply_eq]

/-! ### Holomorphy of the coefficient in a parameter -/

/-- **The coefficient is holomorphic in the parameter.**  This is the step the derivative form of
the Taylor coefficient cannot supply: the contour integral's dependence on `w` is holomorphic by
`Shields.differentiableOn_circleIntegral_param`, whose hypotheses are exactly separate holomorphy
in `w` and joint continuity along the contour. -/
theorem differentiableOn_cauchyCoeff_param {f : ℂ → ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) {R : ℝ}
    (hR : 0 < R) (hjoint : Continuous fun p : ℂ × ℝ => f (circleMap (0 : ℂ) R p.2) p.1)
    (hwhol : ∀ ζ : ℂ, DifferentiableOn ℂ (fun w => f ζ w) U) (n : ℕ) :
    DifferentiableOn ℂ (fun w => cauchyCoeff (fun z => f z w) R n) U := by
  have hker : ∀ θ : ℝ, circleMap (0 : ℂ) R θ ≠ 0 := fun θ =>
    circleMap_ne_center (c := (0 : ℂ)) (R := R) hR.ne' (θ := θ)
  have hcirc : Continuous fun p : ℂ × ℝ => circleMap (0 : ℂ) R p.2 :=
    (continuous_circleMap 0 R).comp continuous_snd
  have hF : Continuous fun p : ℂ × ℝ =>
      (circleMap (0 : ℂ) R p.2)⁻¹ ^ n * (circleMap (0 : ℂ) R p.2)⁻¹ *
        f (circleMap (0 : ℂ) R p.2) p.1 := by
    have hinv : Continuous fun p : ℂ × ℝ => (circleMap (0 : ℂ) R p.2)⁻¹ :=
      hcirc.inv₀ fun p => hker p.2
    exact ((hinv.pow n).mul hinv).mul hjoint
  have hhol : ∀ θ : ℝ, DifferentiableOn ℂ
      (fun w => (circleMap (0 : ℂ) R θ)⁻¹ ^ n * (circleMap (0 : ℂ) R θ)⁻¹ *
        f (circleMap (0 : ℂ) R θ) w) U :=
    fun θ => (hwhol _).const_mul _
  have hpar := Shields.differentiableOn_circleIntegral_param hU
    (fun w z => z⁻¹ ^ n * z⁻¹ * f z w) hF hhol
  have : (fun w => cauchyCoeff (fun z => f z w) R n)
      = fun w => (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          ∮ z in C((0 : ℂ), R), z⁻¹ ^ n * z⁻¹ * f z w := by
    funext w
    rw [cauchyCoeff, smul_eq_mul]
  rw [this]
  exact hpar.const_mul _

/-! ### The two-variable expansion -/

/-- **`eq:appNF-W` in two parameters.**  A function holomorphic in each variable separately, jointly
continuous along the first circle, and bounded on the torus has an absolutely summable monomial
expansion `\sum a_{j,k}z^jw^k` on the open bidisc, with `‖a_{j,k}‖ ≤ M/(R^jS^k)`.

No Osgood and no polydisc theory enter: the coefficients of the expansion in `z` are contour
integrals, hence holomorphic in `w`, and expanding *those* gives the double family.  Cauchy's
estimate at each stage is what makes it summable — the first stage's bound `M/R^j` becomes the
second stage's `M`. -/
theorem exists_biPowerSeries {f : ℂ → ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    {R S M : ℝ} (hR : 0 < R) (hS : 0 < S) (hSU : closedBall (0 : ℂ) S ⊆ U)
    (hzhol : ∀ w ∈ U, DifferentiableOn ℂ (fun z => f z w) (closedBall 0 R))
    (hwhol : ∀ ζ : ℂ, DifferentiableOn ℂ (fun w => f ζ w) U)
    (hjoint : Continuous fun p : ℂ × ℝ => f (circleMap (0 : ℂ) R p.2) p.1)
    (hbd : ∀ z w : ℂ, ‖z‖ = R → ‖w‖ ≤ S → ‖f z w‖ ≤ M) :
    ∃ a : ℕ × ℕ → ℂ,
      (∀ jk : ℕ × ℕ, ‖a jk‖ ≤ M / (R ^ jk.1 * S ^ jk.2)) ∧
        ∀ z w : ℂ, ‖z‖ < R → ‖w‖ < S →
          HasSum (fun jk : ℕ × ℕ => a jk * (z ^ jk.1 * w ^ jk.2)) (f z w) := by
  classical
  set c : ℕ → ℂ → ℂ := fun j w => cauchyCoeff (fun z => f z w) R j with hcdef
  have hcbd : ∀ (j : ℕ) (w : ℂ), ‖w‖ ≤ S → ‖c j w‖ ≤ M / R ^ j := fun j w hw =>
    norm_cauchyCoeff_le hR j fun z hz => hbd z w hz hw
  have hchol : ∀ j, DifferentiableOn ℂ (c j) U := fun j =>
    differentiableOn_cauchyCoeff_param hU hR hjoint hwhol j
  have habd : ∀ jk : ℕ × ℕ, ‖cauchyCoeff (c jk.1) S jk.2‖ ≤ M / (R ^ jk.1 * S ^ jk.2) := by
    rintro ⟨j, k⟩
    have h := norm_cauchyCoeff_le (f := c j) hS k fun w hw => hcbd j w (le_of_eq hw)
    calc ‖cauchyCoeff (c j) S k‖ ≤ M / R ^ j / S ^ k := h
      _ = M / (R ^ j * S ^ k) := by rw [div_div]
  refine ⟨fun jk => cauchyCoeff (c jk.1) S jk.2, habd, ?_⟩
  intro z w hz hw
  have hwU : w ∈ U := hSU (by rw [mem_closedBall_zero_iff]; exact hw.le)
  have hrow : ∀ j, HasSum (fun k => cauchyCoeff (c j) S k * w ^ k) (c j w) := fun j =>
    hasSum_cauchyCoeff hS ((hchol j).mono hSU) hw
  have hcol : HasSum (fun j => c j w * z ^ j) (f z w) :=
    hasSum_cauchyCoeff hR (hzhol w hwU) hz
  -- the double family is dominated by a product of geometric series
  have hM0 : 0 ≤ M := by
    have := hbd R w (by simp [abs_of_pos hR]) hw.le
    exact le_trans (norm_nonneg _) this
  have hgz : Summable fun j : ℕ => M * (‖z‖ / R) ^ j := by
    refine Summable.mul_left _ (summable_geometric_of_lt_one (by positivity) ?_)
    rw [div_lt_one hR]; exact hz
  have hgw : Summable fun k : ℕ => (‖w‖ / S) ^ k :=
    summable_geometric_of_lt_one (by positivity) (by rw [div_lt_one hS]; exact hw)
  have hprod : Summable fun jk : ℕ × ℕ => (M * (‖z‖ / R) ^ jk.1) * (‖w‖ / S) ^ jk.2 :=
    hgz.mul_of_nonneg hgw (fun j => by positivity) fun k => by positivity
  have hsummable : Summable fun jk : ℕ × ℕ =>
      cauchyCoeff (c jk.1) S jk.2 * (z ^ jk.1 * w ^ jk.2) := by
    refine Summable.of_norm_bounded hprod fun jk => ?_
    have hnum : ‖cauchyCoeff (c jk.1) S jk.2 * (z ^ jk.1 * w ^ jk.2)‖
        ≤ (M / (R ^ jk.1 * S ^ jk.2)) * (‖z‖ ^ jk.1 * ‖w‖ ^ jk.2) := by
      rw [norm_mul, norm_mul, norm_pow, norm_pow]
      exact mul_le_mul_of_nonneg_right (habd jk) (by positivity)
    refine hnum.trans (le_of_eq ?_)
    have hRne : (R : ℝ) ≠ 0 := hR.ne'
    have hSne : (S : ℝ) ≠ 0 := hS.ne'
    rw [div_pow, div_pow]
    field_simp
  -- and its sum is `f z w`
  have hinner : ∀ j : ℕ, ∑' k : ℕ, cauchyCoeff (c j) S k * (z ^ j * w ^ k) = c j w * z ^ j := by
    intro j
    have hrw : ∀ k : ℕ, cauchyCoeff (c j) S k * (z ^ j * w ^ k)
        = z ^ j * (cauchyCoeff (c j) S k * w ^ k) := fun k => by ring
    rw [tsum_congr hrw, tsum_mul_left, (hrow j).tsum_eq]
    ring
  have hval : ∑' jk : ℕ × ℕ, cauchyCoeff (c jk.1) S jk.2 * (z ^ jk.1 * w ^ jk.2) = f z w := by
    rw [hsummable.tsum_prod' (fun b => hsummable.prod_factor b), tsum_congr hinner,
      hcol.tsum_eq]
  exact hval ▸ hsummable.hasSum

end NewtonBoundary
