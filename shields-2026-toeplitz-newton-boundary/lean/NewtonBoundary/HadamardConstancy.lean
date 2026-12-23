/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Shields
-/
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Hadamard's constancy step

The general theorem behind the identification `eq:Phi-product` in `thm:ML-spectrum`: an entire
function with no zeros whose growth is of order strictly below `1` is constant.  Only the growth
exponent matters, so the statement is stated for a bound `\exp(B + CR^ρ)` with `ρ < 1`, and only
along a **frequent** set of radii — which is what a minimum-modulus argument delivers, since the
radii on which a lower bound for the denominator holds are the ones avoiding its zeros.

Two ingredients, both resident in Mathlib:

* `Differentiable.isExactOn_univ` — Morera on the plane, giving a primitive `F` of `g'/g`.  Then
  `(g\exp(-F))' = 0`, so `g = \exp(h)` with `h` entire: `exists_entire_log`.  No branch cut, no
  monodromy, and no simply-connectedness API is needed.
* `Complex.borelCaratheodory` — converting the one-sided bound `\Re h ≤ M` on a disc into a
  two-sided bound `‖h‖ ≤ 2M + 3‖h(0)‖` on the half-disc.  Cauchy's estimate on `h'` then decays
  like `R^{ρ-1}`, and `ρ < 1` sends it to `0`.

The maximum principle carries the hypothesis from the circle to the disc, so the bound need only
be assumed where it is proved.

Sorry-free.
-/

open Complex Metric Filter Topology Set Bornology

namespace NewtonBoundary

/-! ### An entire logarithm -/

/-- **An entire function with no zeros is an exponential.**  `g'/g` is entire, so Morera on the
plane gives it a primitive `F`; then `g\exp(-F)` has vanishing derivative, hence is a nonzero
constant `\exp c`, and `h = c + F` is the logarithm. -/
theorem exists_entire_log {g : ℂ → ℂ} (hg : Differentiable ℂ g) (hg0 : ∀ z, g z ≠ 0) :
    ∃ h : ℂ → ℂ, Differentiable ℂ h ∧ ∀ z, g z = Complex.exp (h z) := by
  have hlogd : Differentiable ℂ fun z => deriv g z / g z :=
    hg.deriv.div hg fun z => hg0 z
  obtain ⟨F, hF⟩ := hlogd.isExactOn_univ
  have hFd : ∀ z, HasDerivAt F (deriv g z / g z) z := fun z => hF z (mem_univ z)
  have hFdiff : Differentiable ℂ F := fun z => (hFd z).differentiableAt
  set φ : ℂ → ℂ := fun z => g z * Complex.exp (-F z) with hφdef
  have hφd : ∀ z, HasDerivAt φ 0 z := by
    intro z
    have h1 : HasDerivAt g (deriv g z) z := (hg z).hasDerivAt
    have h2 : HasDerivAt (fun y => Complex.exp (-F y))
        (Complex.exp (-F z) * -(deriv g z / g z)) z := ((hFd z).neg).cexp
    have h3 := h1.mul h2
    have hzero : deriv g z * Complex.exp (-F z)
        + g z * (Complex.exp (-F z) * -(deriv g z / g z)) = 0 := by
      have := hg0 z
      field_simp
      ring
    rwa [hzero] at h3
  have hφdiff : Differentiable ℂ φ := fun z => (hφd z).differentiableAt
  have hconst : ∀ z, φ z = φ 0 :=
    fun z => is_const_of_deriv_eq_zero hφdiff (fun x => (hφd x).deriv) z 0
  have hφ0 : φ 0 ≠ 0 := mul_ne_zero (hg0 0) (Complex.exp_ne_zero _)
  refine ⟨fun z => Complex.log (φ 0) + F z, (differentiable_const _).add hFdiff, fun z => ?_⟩
  have hz := hconst z
  rw [Complex.exp_add, Complex.exp_log hφ0]
  rw [← hz, hφdef]
  rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

/-! ### The two-sided bound on the logarithm -/

/-- Borel–Carathéodory on the half-disc: a one-sided bound `\Re h ≤ M` on `ball 0 R` gives the
two-sided bound `‖h‖ ≤ 2M + 3‖h(0)‖` wherever `‖z‖ ≤ R/2`. -/
theorem norm_le_of_re_le {h : ℂ → ℂ} (hh : Differentiable ℂ h) {R M : ℝ} (hR : 0 < R)
    (hM : 0 < M) (hre : ∀ z ∈ ball (0 : ℂ) R, (h z).re ≤ M) {z : ℂ} (hz : ‖z‖ ≤ R / 2) :
    ‖h z‖ ≤ 2 * M + 3 * ‖h 0‖ := by
  have hzball : z ∈ ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff]; linarith
  have hbc := Complex.borelCaratheodory hM hh.differentiableOn
    (fun x hx => by simpa using hre x hx) hR hzball
  have hden : R / 2 ≤ R - ‖z‖ := by linarith
  have hdenpos : (0 : ℝ) < R - ‖z‖ := by linarith
  have hnn : (0 : ℝ) ≤ ‖z‖ := norm_nonneg _
  refine hbc.trans (add_le_add ?_ ?_)
  · rw [div_le_iff₀ hdenpos]
    have : 2 * M * ‖z‖ ≤ 2 * M * (R / 2) := by nlinarith
    nlinarith [norm_nonneg (h 0)]
  · rw [div_le_iff₀ hdenpos]
    have h1 : R + ‖z‖ ≤ 3 * (R - ‖z‖) := by linarith
    nlinarith [norm_nonneg (h 0)]

/-- Cauchy's estimate against the half-disc bound: `‖h'(c)‖ ≤ (2M + 3‖h(0)‖)/(R/4)` whenever
`‖c‖ ≤ R/4`, because the circle of radius `R/4` about `c` stays inside the half-disc. -/
theorem norm_deriv_le_of_re_le {h : ℂ → ℂ} (hh : Differentiable ℂ h) {R M : ℝ} (hR : 0 < R)
    (hM : 0 < M) (hre : ∀ z ∈ ball (0 : ℂ) R, (h z).re ≤ M) {c : ℂ} (hc : ‖c‖ ≤ R / 4) :
    ‖deriv h c‖ ≤ (2 * M + 3 * ‖h 0‖) / (R / 4) := by
  refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by linarith) hh.diffContOnCl ?_
  intro z hz
  rw [mem_sphere_iff_norm] at hz
  have : ‖z‖ ≤ R / 2 := by
    have := norm_add_le (z - c) c
    rw [sub_add_cancel] at this
    rw [hz] at this
    linarith
  exact norm_le_of_re_le hh hR hM hre this

/-! ### The decay of the Cauchy bound -/

/-- The Cauchy bound `4(2(Λ(R) + 1) + 3‖h(0)‖)/R` tends to `0` exactly when `Λ(R) = o(R)`, which
is the growth condition "order below one" in the only form the argument uses. -/
theorem tendsto_cauchyBound {Λ : ℝ → ℝ} {K : ℝ}
    (hΛ : Tendsto (fun R => Λ R / R) atTop (𝓝 0)) :
    Tendsto (fun R : ℝ => (2 * (Λ R + 1) + 3 * K) / (R / 4)) atTop (𝓝 0) := by
  have hrw : ∀ᶠ R : ℝ in atTop,
      (2 * (Λ R + 1) + 3 * K) / (R / 4) = 8 * (Λ R / R) + (8 + 12 * K) / R := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    field_simp
    ring
  refine Tendsto.congr' (hrw.mono fun x hx => hx.symm) ?_
  have h1 : Tendsto (fun R : ℝ => 8 * (Λ R / R)) atTop (𝓝 0) := by
    simpa using hΛ.const_mul (8 : ℝ)
  have h2 : Tendsto (fun R : ℝ => (8 + 12 * K) / R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  simpa using h1.add h2

/-- `R^a = o(R)` for `a < 1`. -/
theorem tendsto_rpow_div_atTop {a : ℝ} (ha : a < 1) :
    Tendsto (fun R : ℝ => R ^ a / R) atTop (𝓝 0) := by
  have hrw : ∀ᶠ R : ℝ in atTop, R ^ a / R = R ^ (a - 1) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    rw [Real.rpow_sub hR, Real.rpow_one]
  refine Tendsto.congr' (hrw.mono fun x hx => hx.symm) ?_
  have hneg : Tendsto (fun R : ℝ => R ^ (-(1 - a))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by linarith)
  simpa [neg_sub] using hneg

/-- `R^a\log R = o(R)` for `0 ≤ a < 3/4`.  `\log R ≤ 8R^{1/8}` moves the logarithm into the
exponent, and `a + 1/8 < 1` finishes.  With `a = 0` this is `\log R = o(R)`. -/
theorem tendsto_rpow_mul_log_div_atTop {a : ℝ} (_ha0 : 0 ≤ a) (ha : a < 3 / 4) :
    Tendsto (fun R : ℝ => R ^ a * Real.log R / R) atTop (𝓝 0) := by
  have hmaj : Tendsto (fun R : ℝ => 8 * (R ^ (a + 1 / 8) / R)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_div_atTop (a := a + 1 / 8) (by linarith)).const_mul (8 : ℝ)
  refine squeeze_zero' ?_ ?_ hmaj
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    have h1 : (0 : ℝ) ≤ R ^ a := Real.rpow_nonneg (by linarith) _
    have h2 : (0 : ℝ) ≤ Real.log R := Real.log_nonneg hR
    positivity
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    have hRpos : (0 : ℝ) < R := by linarith
    have hlog : Real.log R ≤ 8 * R ^ (1 / 8 : ℝ) := by
      have h := Real.log_le_rpow_div hRpos.le (by norm_num : (0 : ℝ) < 1 / 8)
      calc Real.log R ≤ R ^ (1 / 8 : ℝ) / (1 / 8 : ℝ) := h
        _ = 8 * R ^ (1 / 8 : ℝ) := by ring
    have hra : (0 : ℝ) ≤ R ^ a := Real.rpow_nonneg hRpos.le _
    have hsplit : R ^ (a + 1 / 8 : ℝ) = R ^ a * R ^ (1 / 8 : ℝ) := Real.rpow_add hRpos _ _
    rw [hsplit]
    have hnum : R ^ a * Real.log R ≤ R ^ a * (8 * R ^ (1 / 8 : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog hra
    calc R ^ a * Real.log R / R ≤ R ^ a * (8 * R ^ (1 / 8 : ℝ)) / R := by gcongr
      _ = 8 * (R ^ a * R ^ (1 / 8 : ℝ) / R) := by ring

/-! ### The constancy theorem -/

/-- **Hadamard's constancy step.**  An entire function with no zeros whose modulus is at most
`\exp(Λ(R))` on each of a frequent set of circles, with `Λ(R) = o(R)`, is constant.

The maximum principle carries the circle bound to the disc, `exists_entire_log` writes
`g = \exp h`, the disc bound reads as `\Re h ≤ Λ(R)`, Borel–Carathéodory makes it two-sided on
the half-disc, and Cauchy's estimate then bounds `h'` by a quantity of size `Λ(R)/R`, which the
growth hypothesis sends to `0` along the frequent set.  Hence `h' ≡ 0`.

`Λ(R) = o(R)` is exactly "order below one" as the argument consumes it; the power case
`Λ(R) = B + CR^ρ` with `ρ < 1` is `tendsto_rpow_div_atTop`. -/
theorem eq_const_of_frequently_sphere_norm_le {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hg0 : ∀ z, g z ≠ 0) {Λ : ℝ → ℝ} (hΛ0 : ∀ᶠ R : ℝ in atTop, 0 ≤ Λ R)
    (hΛ : Tendsto (fun R => Λ R / R) atTop (𝓝 0))
    (hbd : ∃ᶠ R : ℝ in atTop, ∀ z : ℂ, ‖z‖ = R → ‖g z‖ ≤ Real.exp (Λ R)) :
    ∀ z w : ℂ, g z = g w := by
  obtain ⟨h, hhd, hgh⟩ := exists_entire_log hg hg0
  -- the circle bound, carried to the disc and read on `\Re h`
  have hdisc : ∀ R : ℝ, 0 < R → (∀ z : ℂ, ‖z‖ = R → ‖g z‖ ≤ Real.exp (Λ R)) →
      ∀ z ∈ ball (0 : ℂ) R, (h z).re ≤ Λ R + 1 := by
    intro R hR hcirc z hz
    have hmax : ‖g z‖ ≤ Real.exp (Λ R) := by
      refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hg.diffContOnCl
        (fun x hx => ?_) (subset_closure hz)
      rw [frontier_ball (0 : ℂ) hR.ne'] at hx
      exact hcirc x (by simpa using mem_sphere_zero_iff_norm.mp hx)
    rw [hgh z, Complex.norm_exp] at hmax
    have := Real.exp_le_exp.mp hmax
    linarith
  -- the derivative of `h` vanishes
  have hderiv : ∀ c : ℂ, deriv h c = 0 := by
    intro c
    refine norm_le_zero_iff.1 (le_of_forall_gt_imp_ge_of_dense fun ε hε => ?_)
    have hev : ∀ᶠ R : ℝ in atTop,
        0 < R ∧ 4 * ‖c‖ ≤ R ∧ 0 ≤ Λ R ∧
          (2 * (Λ R + 1) + 3 * ‖h 0‖) / (R / 4) ≤ ε := by
      have h1 := eventually_gt_atTop (0 : ℝ)
      have h2 := eventually_ge_atTop (4 * ‖c‖)
      have h3 : ∀ᶠ R : ℝ in atTop, (2 * (Λ R + 1) + 3 * ‖h 0‖) / (R / 4) ≤ ε :=
        (tendsto_cauchyBound (Λ := Λ) (K := ‖h 0‖) hΛ).eventually (eventually_le_nhds hε)
      filter_upwards [h1, h2, hΛ0, h3] with R hR1 hR2 hR3 hR4 using ⟨hR1, hR2, hR3, hR4⟩
    obtain ⟨R, hcirc, hR1, hR2, hR3, hR4⟩ := (hbd.and_eventually hev).exists
    have hM : (0 : ℝ) < Λ R + 1 := by linarith
    have hcle : ‖c‖ ≤ R / 4 := by linarith
    exact le_trans (norm_deriv_le_of_re_le hhd hR1 hM (hdisc R hR1 hcirc) hcle) hR4
  intro z w
  rw [hgh z, hgh w, is_const_of_deriv_eq_zero hhd hderiv z w]

end NewtonBoundary
