/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Shields
-/
import NewtonBoundary.SquareRootOpening
import NewtonBoundary.Defect

/-!
# `thm:square-root-opening`: the asymptotics

Formalizes `shields-2026-toeplitz-newton-boundary.tex`, §4 (`sec:mobius-opening`),
`thm:square-root-opening`, composing the theorem's three `∼` statements out of the explicit
bounds `Defect` and `SquareRootOpening` prove.

Everything analytic is already there and is an **identity with a constant**: `defect_mass_bound`
gives `|𝔡 - α₁β₁E| ≤ (5/4)E²`, `radiusSq_asymptotic` gives `|r² - α₁β₁E| ≤ E²`, `EdgeRate` gives
`|rτ_± ∓ 1| ≤ η` with `η = O(E^{1/2})`, and `width_sq_of_variance` gives `(p₊-p₋)² = 16𝔡` from
the arcsine variance.  What was missing is the passage to the `∼` forms the theorem states,
which needs the regime's own limits `E → 0`, `α₁ → α_*`, `β₁ → β_*` and nothing else.

The one thing worth isolating is that the two-sided bound is against `α₁β₁E`, with the *moving*
parameters, while the theorem's asymptotic is against `α_*β_*E`, with the limiting ones.  The
difference `|α₁β₁ - α_*β_*|E` is `o(E)` and so is absorbed, but only because the comparison is
divided by `E` and not by `E²`: `tendsto_ratio_one_of_dist_le` is stated so that the error is
measured against the *denominator*, which is what makes that absorption automatic.

## Main results

* `tendsto_ratio_one_of_dist_le` — the ratio criterion.
* `OpeningRegime` — the theorem's hypotheses on the family.
* `tendsto_defect_ratio` — **`eq:defect-mass`**, `𝔡 ∼ α_*β_*E`.
* `tendsto_radiusSq_ratio`, `tendsto_radius_ratio` — `r² ∼ α_*β_*E` and `r ∼ (α_*β_*E)^{1/2}`.
* `tendsto_tau_ratio` — **`eq:critical-escape`**, `τ_± ∼ ±(α_*β_*E)^{-1/2}`, both signs at once.
* `tendsto_width_ratio` — **`eq:width-defect`**, `p₊ - p₋ ∼ 4√𝔡`.

Sorry-free.
-/

open Filter Topology

namespace NewtonBoundary

variable {ι : Type*} {l : Filter ι}

/-! ## The ratio criterion -/

/-- **`a ∼ b`.**  A two-sided bound `|a - b| ≤ c` whose error is `o(b)` gives `a/b → 1`.  The
error is measured against the denominator, which is what lets a perturbation of the denominator
itself be absorbed. -/
theorem tendsto_ratio_one_of_dist_le {a b c : ι → ℝ}
    (hab : ∀ᶠ i in l, |a i - b i| ≤ c i) (hb : ∀ᶠ i in l, b i ≠ 0)
    (hc : Tendsto (fun i => c i / |b i|) l (𝓝 0)) :
    Tendsto (fun i => a i / b i) l (𝓝 1) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' ?_ ?_ hc
  · filter_upwards with i using dist_nonneg
  · filter_upwards [hab, hb] with i hi hbi
    have hbabs : 0 < |b i| := abs_pos.mpr hbi
    rw [Real.dist_eq]
    have hrw : a i / b i - 1 = (a i - b i) / b i := by field_simp
    rw [hrw, abs_div]
    gcongr

/-! ## The regime -/

/-- The regime of `thm:square-root-opening`: the residual mass is positive and tends to zero,
and the two dominant parameters converge to positive limits. -/
structure OpeningRegime (l : Filter ι) (E α β : ι → ℝ) (αs βs : ℝ) : Prop where
  /-- The residual mass is positive. -/
  E_pos : ∀ᶠ i in l, 0 < E i
  /-- The residual mass tends to zero. -/
  E_tendsto : Tendsto E l (𝓝 0)
  /-- The dominant numerator parameter converges. -/
  α_tendsto : Tendsto α l (𝓝 αs)
  /-- The dominant denominator parameter converges. -/
  β_tendsto : Tendsto β l (𝓝 βs)
  /-- The limit is positive. -/
  αs_pos : 0 < αs
  /-- The limit is positive. -/
  βs_pos : 0 < βs

namespace OpeningRegime

variable {E α β : ι → ℝ} {αs βs : ℝ}

theorem prod_pos (h : OpeningRegime l E α β αs βs) : 0 < αs * βs := mul_pos h.αs_pos h.βs_pos

theorem denom_ne_zero (h : OpeningRegime l E α β αs βs) :
    ∀ᶠ i in l, αs * βs * E i ≠ 0 := by
  filter_upwards [h.E_pos] with i hi
  exact ne_of_gt (mul_pos h.prod_pos hi)

/-- The moving product converges to the limiting one, so the difference is `o(1)`. -/
theorem tendsto_prod_sub (h : OpeningRegime l E α β αs βs) :
    Tendsto (fun i => |α i * β i - αs * βs|) l (𝓝 0) := by
  have hprod : Tendsto (fun i => α i * β i) l (𝓝 (αs * βs)) := h.α_tendsto.mul h.β_tendsto
  have hsub : Tendsto (fun i => α i * β i - αs * βs) l (𝓝 0) := by
    simpa using hprod.sub_const (αs * βs)
  simpa using hsub.abs

end OpeningRegime

/-! ## The three asymptotics -/

/-- **The comparison against the limiting product.**  A quantity within `C·E²` of `α₁β₁E` is
within `C·E² + |α₁β₁ - α_*β_*|·E` of `α_*β_*E`, and dividing by `α_*β_*E` sends both to zero. -/
theorem tendsto_ratio_of_bound {E α β : ι → ℝ} {αs βs C : ℝ}
    (h : OpeningRegime l E α β αs βs) {a : ι → ℝ}
    (ha : ∀ᶠ i in l, |a i - α i * β i * E i| ≤ C * E i ^ 2) :
    Tendsto (fun i => a i / (αs * βs * E i)) l (𝓝 1) := by
  refine tendsto_ratio_one_of_dist_le (c := fun i => C * E i ^ 2 + |α i * β i - αs * βs| * E i)
    ?_ h.denom_ne_zero ?_
  · filter_upwards [ha, h.E_pos] with i hi hE
    have hsplit : a i - αs * βs * E i
        = (a i - α i * β i * E i) + (α i * β i - αs * βs) * E i := by ring
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    have h2 : |(α i * β i - αs * βs) * E i| = |α i * β i - αs * βs| * E i := by
      rw [abs_mul, abs_of_pos hE]
    rw [h2]
    linarith
  · have hquot : ∀ᶠ i in l,
        (C * E i ^ 2 + |α i * β i - αs * βs| * E i) / |αs * βs * E i|
          = (C * E i + |α i * β i - αs * βs|) / (αs * βs) := by
      filter_upwards [h.E_pos] with i hE
      have hpos : 0 < αs * βs * E i := mul_pos h.prod_pos hE
      rw [abs_of_pos hpos]
      field_simp
    refine Tendsto.congr' (EventuallyEq.symm hquot) ?_
    have hnum : Tendsto (fun i => C * E i + |α i * β i - αs * βs|) l (𝓝 0) := by
      simpa using (h.E_tendsto.const_mul C).add h.tendsto_prod_sub
    simpa using hnum.div_const (αs * βs)

/-- **`eq:defect-mass` as an asymptotic.**  `Defect.defect_mass_bound` gives the explicit
`|𝔡 - α₁β₁E| ≤ (5/4)E²`; with the regime's limits that is `𝔡 ∼ α_*β_*E`. -/
theorem tendsto_defect_ratio {E α β : ι → ℝ} {αs βs : ℝ}
    (h : OpeningRegime l E α β αs βs) {d : ι → ℝ}
    (hd : ∀ᶠ i in l, |d i - α i * β i * E i| ≤ 5 / 4 * E i ^ 2) :
    Tendsto (fun i => d i / (αs * βs * E i)) l (𝓝 1) :=
  tendsto_ratio_of_bound h hd

/-- **The radius asymptotic**, squared.  `SquareRootOpening.radiusSq_asymptotic` gives
`|r² - α₁β₁E| ≤ E²`. -/
theorem tendsto_radiusSq_ratio {E α β : ι → ℝ} {αs βs : ℝ}
    (h : OpeningRegime l E α β αs βs) {rsq : ι → ℝ}
    (hr : ∀ᶠ i in l, |rsq i - α i * β i * E i| ≤ E i ^ 2) :
    Tendsto (fun i => rsq i / (αs * βs * E i)) l (𝓝 1) := by
  refine tendsto_ratio_of_bound (C := 1) h ?_
  filter_upwards [hr] with i hi
  simpa using hi

/-- **The radius asymptotic.**  Taking square roots: `r ∼ (α_*β_*E)^{1/2}`. -/
theorem tendsto_radius_ratio {E α β : ι → ℝ} {αs βs : ℝ}
    (h : OpeningRegime l E α β αs βs) {r : ι → ℝ} (hpos : ∀ᶠ i in l, 0 < r i)
    (hr : ∀ᶠ i in l, |r i ^ 2 - α i * β i * E i| ≤ E i ^ 2) :
    Tendsto (fun i => r i / Real.sqrt (αs * βs * E i)) l (𝓝 1) := by
  have hsq := tendsto_radiusSq_ratio h hr
  have hcomp : Tendsto (fun i => Real.sqrt (r i ^ 2 / (αs * βs * E i))) l (𝓝 1) := by
    have := (Real.continuous_sqrt.tendsto 1).comp hsq
    simpa [Function.comp_def] using this
  refine hcomp.congr' ?_
  filter_upwards [hpos, h.E_pos] with i hri hE
  have hden : 0 < αs * βs * E i := mul_pos h.prod_pos hE
  rw [Real.sqrt_div (sq_nonneg (r i)), Real.sqrt_sq hri.le]

/-- **`eq:critical-escape`.**  The critical point satisfies `|rτ - 1| ≤ η` with `η → 0`
(`EdgeRate`, and `PencilPacket` for the named symbol), and `r ∼ (α_*β_*E)^{1/2}`, so
`τ ∼ (α_*β_*E)^{-1/2}`. -/
theorem tendsto_tau_ratio {E α β : ι → ℝ} {αs βs sgn : ℝ}
    (h : OpeningRegime l E α β αs βs) {r τ η : ι → ℝ} (hpos : ∀ᶠ i in l, 0 < r i)
    (hr : ∀ᶠ i in l, |r i ^ 2 - α i * β i * E i| ≤ E i ^ 2)
    (hτ : ∀ᶠ i in l, |r i * τ i - sgn| ≤ η i) (hη : Tendsto η l (𝓝 0)) :
    Tendsto (fun i => τ i * Real.sqrt (αs * βs * E i)) l (𝓝 sgn) := by
  have hrt : Tendsto (fun i => r i * τ i) l (𝓝 sgn) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' ?_ ?_ hη
    · filter_upwards with i using dist_nonneg
    · filter_upwards [hτ] with i hi
      rwa [Real.dist_eq]
  have hratio := tendsto_radius_ratio h hpos hr
  have hinv : Tendsto (fun i => Real.sqrt (αs * βs * E i) / r i) l (𝓝 1) := by
    have h1 : Tendsto (fun i => (r i / Real.sqrt (αs * βs * E i))⁻¹) l (𝓝 1) := by
      simpa using hratio.inv₀ one_ne_zero
    refine h1.congr' ?_
    filter_upwards [hpos, h.E_pos] with i hri hE
    have hden : 0 < Real.sqrt (αs * βs * E i) := Real.sqrt_pos.mpr (mul_pos h.prod_pos hE)
    rw [inv_div]
  have hmul := hrt.mul hinv
  rw [mul_one] at hmul
  refine hmul.congr' ?_
  filter_upwards [hpos, h.E_pos] with i hri hE
  field_simp

/-- **`eq:width-defect` as an asymptotic.**  The arcsine law on `[-1,1]` has variance `1/2`, so
`V/((p₊-p₋)/2)² → 1/2`; with `V = 2𝔡` this is `(p₊-p₋)² ∼ 16𝔡`, hence `p₊-p₋ ∼ 4√𝔡`. -/
theorem tendsto_width_ratio {V w d : ι → ℝ} (hV : ∀ᶠ i in l, V i = 2 * d i)
    (hw : ∀ᶠ i in l, 0 < w i) (hd : ∀ᶠ i in l, 0 < d i)
    (hvar : Tendsto (fun i => V i / (w i / 2) ^ 2) l (𝓝 (1 / 2))) :
    Tendsto (fun i => w i / (4 * Real.sqrt (d i))) l (𝓝 1) := by
  -- `V/(w/2)² = 8d/w²`, so `w²/(16d) → 1`
  have hsq : Tendsto (fun i => w i ^ 2 / (16 * d i)) l (𝓝 1) := by
    have hrw : ∀ᶠ i in l, V i / (w i / 2) ^ 2 = (1 / 2) * ((16 * d i) / w i ^ 2) := by
      filter_upwards [hV, hw] with i hVi hwi
      rw [hVi]
      field_simp
      ring
    have h2 : Tendsto (fun i => (16 * d i) / w i ^ 2) l (𝓝 1) := by
      have h3 : Tendsto (fun i => (1 / 2 : ℝ) * ((16 * d i) / w i ^ 2)) l (𝓝 (1 / 2)) :=
        hvar.congr' hrw
      have h4 := h3.const_mul (2 : ℝ)
      rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num] at h4
      refine h4.congr fun i => ?_
      ring
    have h5 : Tendsto (fun i => ((16 * d i) / w i ^ 2)⁻¹) l (𝓝 1) := by
      simpa using h2.inv₀ one_ne_zero
    refine h5.congr' ?_
    filter_upwards [hw, hd] with i hwi hdi
    rw [inv_div]
  -- take square roots
  have hcomp : Tendsto (fun i => Real.sqrt (w i ^ 2 / (16 * d i))) l (𝓝 1) := by
    have := (Real.continuous_sqrt.tendsto 1).comp hsq
    simpa [Function.comp_def] using this
  refine hcomp.congr' ?_
  filter_upwards [hw, hd] with i hwi hdi
  have h16 : Real.sqrt (16 * d i) = 4 * Real.sqrt (d i) := by
    rw [show (16 : ℝ) * d i = 4 ^ 2 * d i by norm_num, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
  rw [Real.sqrt_div (sq_nonneg (w i)), Real.sqrt_sq hwi.le, h16]

end NewtonBoundary
