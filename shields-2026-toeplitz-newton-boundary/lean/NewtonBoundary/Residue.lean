import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Lagrange
import NewtonBoundary.Coalescence

/-!
# The coalescence profile as a contour integral

Formalizes `shields-2026-toeplitz-newton-boundary.tex`, §3 «Finite Newton-face classification of
local profiles» (`sec:profiles`), `def:coalescence-profile` (`eq:Es`) and
`cor:two-factor-crossover` (`eq:two-factor-profile`), with the rank-one case of
`lem:appNF-collision` (`eq:appNF-residue-sum`).

`Coalescence.twoFactorProfile` is a closed formula.  Here it is *derived* from the paper's
definition instead of posited: `Ecal2` is `eq:Es` for the centered two-factor configuration
`s = (-σ, σ)`, written as the contour integral it is, and `twoFactorProfile_eq_contour` proves
that the normalized integral `ℰ_σ(u)/ℰ_σ(0)` equals `twoFactorProfile σ u`.  So
`Coalescence.twoFactor_zero_iff` computes the zero set of `eq:Es`, not of an independent
formula.

The evaluation runs through a free variable `w` constrained only by `w² = σ² − u`, never through
a complex square root, so no branch cut enters: the same identity covers `u < σ²` (real `w`),
`u = σ²` (`w = 0`, where the integrand has a double pole and Cauchy's formula for the first
derivative gives the value `1` of `eq:two-factor-profile`'s removable singularity) and `u > σ²`
(imaginary `w`, where `sinh(iθ)/(iθ) = sinc θ`).

`Ecal2_indep_of_radius` is `lem:appNF-collision`'s "independent of the admissible contour" at
`m = 2`: `denom_eq_zero_iff` identifies the zeros of `P_s + u` as `±w`, so "Γ encloses all zeros"
is `‖w‖ < R`, and every admissible radius gives the same value.

`residue_sum_of_distinct_roots` is `eq:appNF-residue-sum` at `k = 1`, i.e. the scalar profile
`eq:J1-Newton`: for a monic polynomial with distinct roots the contour integral is the sum of the
residues `e^{ζ_i} H(ζ_i)/P'(ζ_i)`.

Mathlib carries no residue theorem and no complex-analytic `residue` at revision
`8e45b0548034eeda677a64e1e0b07837390835b6`; every `residue` there is `IsLocalRing.residue`, the
residue field of a local ring.  The simple poles are therefore assembled here from Cauchy's integral
formula and the partial fraction, and the double pole at `u = σ²` from Cauchy's formula for the
first derivative.

## Scope

Only the `m = 2` configuration of `eq:Es` is evaluated in closed form; `m ≥ 3` is not here.  The
residue sum is proved at `k = 1` only — the `k ≥ 2` sum of `eq:appNF-residue-sum`, with its
Vandermonde factor `Δ(ζ_I)²` and its `k`-fold contour, is not.  Holomorphy of `𝒥_k` in `λ` and
the removability of the apparent singularities at the discriminant are likewise out of scope.

Sorry-free.
-/

namespace NewtonBoundary

open scoped Real
open Complex Metric

/-! ### Cauchy's integral formula in quotient form -/

/-- **Cauchy's integral formula**, in the shape `eq:Es` is evaluated in: for `f` differentiable on
the closed disc of radius `R` about the origin and `a` in its interior,
`(2πi)⁻¹ ∮_{|z|=R} f(z)/(z−a) dz = f(a)`. -/
theorem two_pi_I_inv_circleIntegral_div_sub {R : ℝ} {a : ℂ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (closedBall (0 : ℂ) R)) (ha : a ∈ ball (0 : ℂ) R) :
    (2 * π * I : ℂ)⁻¹ * (∮ z in C(0, R), f z / (z - a)) = f a := by
  have h := hf.circleIntegral_sub_inv_smul ha
  simp only [smul_eq_mul] at h
  have hc : (∮ z in C(0, R), f z / (z - a)) = ∮ z in C(0, R), (z - a)⁻¹ * f z := by
    simp only [div_eq_inv_mul]
  rw [hc, h, inv_mul_cancel_left₀ two_pi_I_ne_zero]

/-- Cauchy's integral formula with the factor `2πi` on the other side. -/
theorem circleIntegral_div_sub {R : ℝ} {a : ℂ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (closedBall (0 : ℂ) R)) (ha : a ∈ ball (0 : ℂ) R) :
    (∮ z in C(0, R), f z / (z - a)) = 2 * π * I * f a := by
  rw [← two_pi_I_inv_circleIntegral_div_sub hf ha, mul_inv_cancel_left₀ two_pi_I_ne_zero]

/-! ### The two-pole partial fraction and the contour evaluation -/

/-- The partial fraction behind the two-factor evaluation of `eq:Es`. -/
theorem two_pole_partial_fraction {w z : ℂ} (hw : w ≠ 0) (h1 : z ≠ w) (h2 : z ≠ -w) :
    1 / (z ^ 2 - w ^ 2) = 1 / (2 * w) * (1 / (z - w) - 1 / (z + w)) := by
  have hzw : z - w ≠ 0 := sub_ne_zero.mpr h1
  have hzw' : z + w ≠ 0 := by
    intro h
    exact h2 (by linear_combination h)
  have hsq : z ^ 2 - w ^ 2 = (z - w) * (z + w) := by ring
  rw [hsq]
  field_simp
  ring

/-- The contour evaluation the two-factor profile rests on: for `w ≠ 0` and a circle of radius
`R > ‖w‖`, `(2πi)⁻¹ ∮ e^z/(z²−w²) dz = sinh w / w`.  The variable `w` is free — it is never
produced by a complex square root — so the identity carries no branch cut. -/
theorem two_pi_I_inv_circleIntegral_exp_div_sq_sub_sq {w : ℂ} (hw : w ≠ 0) {R : ℝ}
    (hR : ‖w‖ < R) :
    (2 * π * I : ℂ)⁻¹ * (∮ z in C(0, R), Complex.exp z / (z ^ 2 - w ^ 2))
      = Complex.sinh w / w := by
  have hR0 : (0 : ℝ) < R := (norm_nonneg w).trans_lt hR
  have hwb : w ∈ ball (0 : ℂ) R := by simpa [mem_ball, dist_zero_right] using hR
  have hwb' : -w ∈ ball (0 : ℂ) R := by simpa [mem_ball, dist_zero_right] using hR
  have hpole : ∀ z ∈ sphere (0 : ℂ) R, z - w ≠ 0 ∧ z - -w ≠ 0 := by
    intro z hz
    rw [mem_sphere, dist_zero_right] at hz
    constructor
    · intro h
      rw [sub_eq_zero] at h
      have hnw : ‖w‖ = R := by rw [← h]; exact hz
      rw [hnw] at hR
      exact lt_irrefl R hR
    · intro h
      rw [sub_eq_zero] at h
      have hnw : ‖w‖ = R := by rw [← norm_neg w, ← h]; exact hz
      rw [hnw] at hR
      exact lt_irrefl R hR
  have hEq : Set.EqOn (fun z : ℂ => Complex.exp z / (z ^ 2 - w ^ 2))
      (fun z : ℂ => (2 * w)⁻¹ * (Complex.exp z / (z - w))
        - (2 * w)⁻¹ * (Complex.exp z / (z - -w))) (sphere (0 : ℂ) R) := by
    intro z hz
    obtain ⟨h1, h2⟩ := hpole z hz
    change Complex.exp z / (z ^ 2 - w ^ 2)
        = (2 * w)⁻¹ * (Complex.exp z / (z - w)) - (2 * w)⁻¹ * (Complex.exp z / (z - -w))
    have hsq : z ^ 2 - w ^ 2 = (z - w) * (z - -w) := by ring
    rw [hsq]
    field_simp
    ring
  have hcont : ∀ a : ℂ, (∀ z ∈ sphere (0 : ℂ) R, z - a ≠ 0) →
      CircleIntegrable (fun z : ℂ => (2 * w)⁻¹ * (Complex.exp z / (z - a))) 0 R := by
    intro a ha
    refine ContinuousOn.circleIntegrable hR0.le (continuousOn_const.mul ?_)
    refine ContinuousOn.div Complex.continuous_exp.continuousOn ?_ ha
    fun_prop
  have hint1 := hcont w fun z hz => (hpole z hz).1
  have hint2 := hcont (-w) fun z hz => (hpole z hz).2
  have hexp : ∀ S : Set ℂ, DifferentiableOn ℂ Complex.exp S := fun _ =>
    Complex.differentiable_exp.differentiableOn
  rw [circleIntegral.integral_congr hR0.le hEq, circleIntegral.integral_sub hint1 hint2,
    circleIntegral.integral_const_mul, circleIntegral.integral_const_mul,
    circleIntegral_div_sub (hexp _) hwb, circleIntegral_div_sub (hexp _) hwb']
  have hsinh : Complex.sinh w = (Complex.exp w - Complex.exp (-w)) / 2 := rfl
  have h2pi : (2 * π * I : ℂ) ≠ 0 := two_pi_I_ne_zero
  rw [hsinh]
  field_simp

/-! ### `eq:Es` for the centered two-factor configuration -/

/-- `eq:Es` for the centered configuration `s = (−σ, σ)`, so that `P_s(z) = (z+σ)(z−σ)`, over a
circle of radius `R` about the origin. -/
noncomputable def Ecal2 (σ u : ℂ) (R : ℝ) : ℂ :=
  (2 * π * I : ℂ)⁻¹ * ∮ z in C(0, R), Complex.exp z / ((z + σ) * (z - σ) + u)

/-- The zeros of `P_s + u` for the centered two-factor configuration are exactly `±w`, for any `w`
with `w² = σ² − u`.  So "`Γ` encloses all zeros of `P_s + u`" is the hypothesis `‖w‖ < R`. -/
theorem denom_eq_zero_iff {σ u w z : ℂ} (hw2 : w ^ 2 = σ ^ 2 - u) :
    (z + σ) * (z - σ) + u = 0 ↔ z = w ∨ z = -w := by
  have h : (z + σ) * (z - σ) + u = (z - w) * (z + w) := by
    rw [show (z + σ) * (z - σ) + u = z ^ 2 - (σ ^ 2 - u) by ring, ← hw2]; ring
  rw [h, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]

/-- Every zero of `P_s + u` has modulus `‖w‖`, so a circle of radius `R > ‖w‖` encloses them all. -/
theorem norm_eq_of_denom_eq_zero {σ u w z : ℂ} (hw2 : w ^ 2 = σ ^ 2 - u)
    (hz : (z + σ) * (z - σ) + u = 0) : ‖z‖ = ‖w‖ := by
  rcases (denom_eq_zero_iff hw2).mp hz with rfl | rfl
  · rfl
  · exact norm_neg w

/-- The value of `eq:Es` at `m = 2`: for any `w` with `w² = σ² − u` and `w ≠ 0`, over any
admissible contour, `ℰ_σ(u) = sinh w / w`. -/
theorem Ecal2_eq_sinh_div {σ u w : ℂ} (hw : w ≠ 0) (hw2 : w ^ 2 = σ ^ 2 - u) {R : ℝ}
    (hR : ‖w‖ < R) : Ecal2 σ u R = Complex.sinh w / w := by
  have hden : ∀ z : ℂ, (z + σ) * (z - σ) + u = z ^ 2 - w ^ 2 := by
    intro z; rw [hw2]; ring
  simp only [Ecal2, hden]
  exact two_pi_I_inv_circleIntegral_exp_div_sq_sub_sq hw hR

/-- The normalizing value `ℰ_σ(0)` of `eq:Es`. -/
theorem Ecal2_zero {σ : ℂ} (hσ : σ ≠ 0) {R : ℝ} (hR : ‖σ‖ < R) :
    Ecal2 σ 0 R = Complex.sinh σ / σ :=
  Ecal2_eq_sinh_div hσ (by ring) hR

/-- At `u = σ²` the two poles collide into a double pole at the origin and Cauchy's formula for
the first derivative gives `ℰ_σ(σ²) = 1`.  This is the removable singularity of value `1` in
`eq:two-factor-profile`, and it is why `j = 0` is excluded from `eq:two-factor-roots`. -/
theorem Ecal2_at_center {σ : ℂ} {R : ℝ} (hR : 0 < R) : Ecal2 σ (σ ^ 2) R = 1 := by
  have hden : ∀ z : ℂ, (z + σ) * (z - σ) + σ ^ 2 = z ^ 2 := by intro z; ring
  simp only [Ecal2, hden]
  have h := DifferentiableOn.deriv_eq_smul_circleIntegral (c := (0 : ℂ)) hR
    Complex.differentiable_exp.differentiableOn
  have hrw : (∮ z in C(0, R), Complex.exp z / z ^ 2)
      = ∮ z in C(0, R), (1 / (z - 0) ^ 2) • Complex.exp z := by
    simp [div_eq_inv_mul]
  rw [hrw, h, Complex.deriv_exp, smul_eq_mul, Complex.exp_zero, mul_one,
    inv_mul_cancel₀ two_pi_I_ne_zero]

/-- `lem:appNF-collision` at `m = 2`: `eq:Es` is independent of the admissible contour.  Any two
radii exceeding `‖w‖` — that is, any two circles enclosing both zeros of `P_s + u` — give the same
value, including at the collision `u = σ²`. -/
theorem Ecal2_indep_of_radius {σ u w : ℂ} (hw2 : w ^ 2 = σ ^ 2 - u) {R₁ R₂ : ℝ}
    (h₁ : ‖w‖ < R₁) (h₂ : ‖w‖ < R₂) : Ecal2 σ u R₁ = Ecal2 σ u R₂ := by
  rcases eq_or_ne w 0 with rfl | hw
  · have hu : u = σ ^ 2 := by linear_combination hw2
    subst hu
    rw [Ecal2_at_center (by simpa using h₁), Ecal2_at_center (by simpa using h₂)]
  · rw [Ecal2_eq_sinh_div hw hw2 h₁, Ecal2_eq_sinh_div hw hw2 h₂]

/-! ### The real profile `eq:two-factor-profile` -/

/-- On the band `σ² ≤ u` the substitution `w = iθ`, `θ = √(u − σ²)`, turns `eq:Es` into
`sinc θ`: `sinh(iθ)/(iθ) = sin θ / θ`, with the value `1` at `θ = 0` supplied by
`Ecal2_at_center`. -/
theorem Ecal2_ofReal_of_le {σ u : ℝ} (hu : σ ^ 2 ≤ u) {R : ℝ}
    (hR : Real.sqrt (u - σ ^ 2) < R) :
    Ecal2 (σ : ℂ) (u : ℂ) R = (Real.sinc (Real.sqrt (u - σ ^ 2)) : ℂ) := by
  set θ : ℝ := Real.sqrt (u - σ ^ 2) with hθdef
  have hθ0 : 0 ≤ θ := Real.sqrt_nonneg _
  have hθsq : θ ^ 2 = u - σ ^ 2 := Real.sq_sqrt (by linarith)
  rcases hθ0.eq_or_lt with h0 | hpos
  · have hu' : (u : ℂ) = (σ : ℂ) ^ 2 := by
      have : u - σ ^ 2 = 0 := by rw [← hθsq, ← h0]; ring
      have hu'' : u = σ ^ 2 := by linarith
      rw [hu'']; push_cast; ring
    rw [hu', Ecal2_at_center (by rw [← h0] at hR; exact hR), ← h0]
    simp
  · have hθc : (θ : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    have hw : (θ : ℂ) * I ≠ 0 := mul_ne_zero hθc I_ne_zero
    have hw2 : ((θ : ℂ) * I) ^ 2 = (σ : ℂ) ^ 2 - (u : ℂ) := by
      have hc : ((θ : ℂ)) ^ 2 = (u : ℂ) - (σ : ℂ) ^ 2 := by
        exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) hθsq
      rw [mul_pow, Complex.I_sq, hc]; ring
    have hnorm : ‖(θ : ℂ) * I‖ = θ := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_of_nonneg hθ0]
    rw [Ecal2_eq_sinh_div hw hw2 (by rw [hnorm]; exact hR), Complex.sinh_mul_I,
      Real.sinc_of_ne_zero hpos.ne']
    push_cast
    field_simp

/-- Below the band, `u < σ²`, the square root is real and `eq:Es` is
`sinh √(σ²−u) / √(σ²−u)` — `eq:two-factor-profile` before normalization. -/
theorem Ecal2_ofReal_of_lt {σ u : ℝ} (hu : u < σ ^ 2) {R : ℝ}
    (hR : Real.sqrt (σ ^ 2 - u) < R) :
    Ecal2 (σ : ℂ) (u : ℂ) R
      = ((Real.sinh (Real.sqrt (σ ^ 2 - u)) / Real.sqrt (σ ^ 2 - u) : ℝ) : ℂ) := by
  set θ : ℝ := Real.sqrt (σ ^ 2 - u) with hθdef
  have hpos : 0 < θ := Real.sqrt_pos.mpr (by linarith)
  have hθsq : θ ^ 2 = σ ^ 2 - u := Real.sq_sqrt (by linarith)
  have hθc : (θ : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hw2 : ((θ : ℂ)) ^ 2 = (σ : ℂ) ^ 2 - (u : ℂ) := by
    exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) hθsq
  have hnorm : ‖(θ : ℂ)‖ = θ := Complex.norm_of_nonneg hpos.le
  rw [Ecal2_eq_sinh_div hθc hw2 (by rw [hnorm]; exact hR)]
  push_cast
  rfl

/-- **`eq:two-factor-profile`, derived.**  On the band `σ² ≤ u` the normalized contour integral
`ℰ_σ(u)/ℰ_σ(0)` of `eq:Es` equals `Coalescence.twoFactorProfile σ u`.  The Lean formula is
therefore the paper's profile, so `Coalescence.twoFactor_zero_iff` locates the zeros of `eq:Es`
itself. -/
theorem twoFactorProfile_eq_contour {σ u : ℝ} (hσ : 0 < σ) (hu : σ ^ 2 ≤ u) {R : ℝ}
    (hRσ : σ < R) (hRθ : Real.sqrt (u - σ ^ 2) < R) :
    Ecal2 (σ : ℂ) (u : ℂ) R / Ecal2 (σ : ℂ) 0 R = (twoFactorProfile σ u : ℂ) := by
  have hσc : (σ : ℂ) ≠ 0 := by exact_mod_cast hσ.ne'
  have hnorm : ‖(σ : ℂ)‖ = σ := Complex.norm_of_nonneg hσ.le
  have hs : (Real.sinh σ : ℂ) ≠ 0 := by
    exact_mod_cast Real.sinh_ne_zero.mpr hσ.ne'
  rw [Ecal2_ofReal_of_le hu hRθ, Ecal2_zero hσc (by rw [hnorm]; exact hRσ),
    ← Complex.ofReal_sinh, twoFactorProfile]
  push_cast
  field_simp

/-- `eq:two-factor-profile` below the band, in the form the paper writes it.  Together with
`twoFactorProfile_eq_contour` this covers every real `u`. -/
theorem twoFactor_contour_profile_of_lt {σ u : ℝ} (hσ : 0 < σ) (hu : u < σ ^ 2) {R : ℝ}
    (hRσ : σ < R) (hRθ : Real.sqrt (σ ^ 2 - u) < R) :
    Ecal2 (σ : ℂ) (u : ℂ) R / Ecal2 (σ : ℂ) 0 R
      = ((σ / Real.sinh σ
          * (Real.sinh (Real.sqrt (σ ^ 2 - u)) / Real.sqrt (σ ^ 2 - u)) : ℝ) : ℂ) := by
  have hσc : (σ : ℂ) ≠ 0 := by exact_mod_cast hσ.ne'
  have hnorm : ‖(σ : ℂ)‖ = σ := Complex.norm_of_nonneg hσ.le
  have hs : (Real.sinh σ : ℂ) ≠ 0 := by
    exact_mod_cast Real.sinh_ne_zero.mpr hσ.ne'
  rw [Ecal2_ofReal_of_lt hu hRθ, Ecal2_zero hσc (by rw [hnorm]; exact hRσ),
    ← Complex.ofReal_sinh]
  push_cast
  field_simp

/-! ### The residue sum `eq:appNF-residue-sum` at rank one -/

open Polynomial in
/-- **`eq:appNF-residue-sum` at `k = 1`**, i.e. the scalar profile `eq:J1-Newton`.  For the monic
polynomial `P = ∏_{i ∈ s}(X − ζ_i)` with distinct roots and `deg H < deg P`, a circle enclosing
every root evaluates the profile as the sum of residues `e^{ζ_i} H(ζ_i) / P'(ζ_i)`. -/
theorem residue_sum_of_distinct_roots {ι : Type*} {s : Finset ι} {v : ι → ℂ}
    (hv : Set.InjOn v s) {H : ℂ[X]} (hH : H.degree < s.card) {R : ℝ} (hR0 : 0 < R)
    (hR : ∀ i ∈ s, ‖v i‖ < R) :
    (2 * π * I : ℂ)⁻¹ *
        (∮ z in C(0, R), Complex.exp z * H.eval z / (Lagrange.nodal s v).eval z)
      = ∑ i ∈ s, Complex.exp (v i) * H.eval (v i)
          / (derivative (Lagrange.nodal s v)).eval (v i) := by
  classical
  -- `P'(ζ_i) ≠ 0` because the roots are distinct
  have hderiv_ne : ∀ i ∈ s, (derivative (Lagrange.nodal s v)).eval (v i) ≠ 0 := by
    intro i hi h
    have hnw := Lagrange.nodalWeight_ne_zero hv hi
    rw [Lagrange.nodalWeight_eq_eval_derivative_nodal hi, h, inv_zero] at hnw
    exact hnw rfl
  -- each Lagrange basis polynomial is `∏_{j ≠ i}(X − ζ_j) / P'(ζ_i)`
  have hbasis : ∀ i ∈ s, ∀ z : ℂ, (Lagrange.basis s v i).eval z
      = (Lagrange.nodal (s.erase i) v).eval z
          / (derivative (Lagrange.nodal s v)).eval (v i) := by
    intro i hi z
    have hnw : (∏ j ∈ s.erase i, (v i - v j)⁻¹)
        = ((derivative (Lagrange.nodal s v)).eval (v i))⁻¹ :=
      Lagrange.nodalWeight_eq_eval_derivative_nodal hi
    simp only [Lagrange.basis, Lagrange.basisDivisor, eval_prod, eval_mul, eval_C, eval_sub,
      eval_X, Lagrange.eval_nodal]
    rw [Finset.prod_mul_distrib, hnw, div_eq_inv_mul]
  -- Lagrange interpolation of `H` at the roots
  have hHeval : ∀ z : ℂ, H.eval z
      = ∑ i ∈ s, H.eval (v i) * (Lagrange.nodal (s.erase i) v).eval z
          / (derivative (Lagrange.nodal s v)).eval (v i) := by
    intro z
    conv_lhs => rw [Lagrange.eq_interpolate hv hH]
    rw [Lagrange.interpolate_apply, eval_finsetSum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [eval_mul, eval_C, hbasis i hi z]
    ring
  -- the partial fraction expansion, valid on the contour
  have hkey : Set.EqOn
      (fun z : ℂ => Complex.exp z * H.eval z / (Lagrange.nodal s v).eval z)
      (fun z : ℂ => ∑ i ∈ s, H.eval (v i) / (derivative (Lagrange.nodal s v)).eval (v i)
          * Complex.exp z / (z - v i)) (sphere (0 : ℂ) R) := by
    intro z hz
    rw [mem_sphere, dist_zero_right] at hz
    have hne : ∀ i ∈ s, z - v i ≠ 0 := by
      intro i hi h
      rw [sub_eq_zero] at h
      have := hR i hi
      rw [← h, hz] at this
      exact lt_irrefl R this
    change Complex.exp z * H.eval z / (Lagrange.nodal s v).eval z
        = ∑ i ∈ s, H.eval (v i) / (derivative (Lagrange.nodal s v)).eval (v i)
            * Complex.exp z / (z - v i)
    rw [hHeval z, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hsplit : (Lagrange.nodal s v).eval z
        = (z - v i) * (Lagrange.nodal (s.erase i) v).eval z := by
      rw [Lagrange.nodal_eq_mul_nodal_erase hi]
      simp
    have hNne : (Lagrange.nodal (s.erase i) v).eval z ≠ 0 := by
      rw [Lagrange.eval_nodal]
      exact Finset.prod_ne_zero_iff.mpr fun j hj => hne j (Finset.mem_of_mem_erase hj)
    have hDne := hderiv_ne i hi
    have hzne := hne i hi
    rw [hsplit]
    field_simp
  -- integrate term by term
  have hintegrable : ∀ i ∈ s, CircleIntegrable
      (fun z : ℂ => H.eval (v i) / (derivative (Lagrange.nodal s v)).eval (v i)
        * Complex.exp z / (z - v i)) 0 R := by
    intro i hi
    refine ContinuousOn.circleIntegrable hR0.le ?_
    refine ContinuousOn.div (continuousOn_const.mul Complex.continuous_exp.continuousOn) ?_ ?_
    · fun_prop
    · intro z hz
      rw [mem_sphere, dist_zero_right] at hz
      intro h
      rw [sub_eq_zero] at h
      have := hR i hi
      rw [← h, hz] at this
      exact lt_irrefl R this
  rw [circleIntegral.integral_congr hR0.le hkey, circleIntegral.integral_fun_sum hintegrable,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hb : v i ∈ ball (0 : ℂ) R := by
    simpa [mem_ball, dist_zero_right] using hR i hi
  have hd : DifferentiableOn ℂ
      (fun z : ℂ => H.eval (v i) / (derivative (Lagrange.nodal s v)).eval (v i)
        * Complex.exp z) (closedBall (0 : ℂ) R) :=
    (Complex.differentiable_exp.const_mul _).differentiableOn
  rw [circleIntegral_div_sub hd hb, inv_mul_cancel_left₀ two_pi_I_ne_zero]
  ring

end NewtonBoundary
