/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import EdreiRecon.InfiniteParamMeasure
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# The logarithmic derivative of a Schoenberg--Edrei symbol

Formalizes `shields-2026-zero-reconstruction-edrei.tex`, §4.1 (`thm:spectral-image`,
`eq:parameter-measure`), analytic half: the symbol of a summable parameter family is an
honest analytic function on a disk, and its logarithmic derivative is the kernel of the
measure `τ_μ` that `InfiniteParamMeasure` builds.

`InfiniteParamMeasure` proves what `eq:tau-Edrei` asserts *about the measure*:
`K_τ(u) = γ + Σ α_i/(1-α_i u) + Σ β_j/(1+β_j u)`.  That is an identity between a measure
integral and a pair of series, and it says nothing about the symbol.  This file supplies the
other side, so the two can be joined:

* `seSymbol` is `e^{γu} ∏(1+α_i u) / ∏(1-β_j u)`, defined through `Complex.exp` of a series of
  logarithms rather than as a `tprod` -- which is what makes it differentiable term by term.
  `hasProd_seSymbolNumer` and `hasProd_seSymbolDenom` identify the two series with the actual
  infinite products, so the definition is not a private one.
* `hasDerivAt_logSeSymbol` differentiates the series termwise, on `‖u‖ < 1/2`, through
  `hasDerivAt_tsum_of_isPreconnected`: each factor stays in the right half-plane, so
  `Complex.log` is analytic at it, and the derivatives are dominated by `2|p_i|`.
* `logDeriv_seSymbol` is the conclusion, `f'/f = K_τ(-u)`: the derivative of the symbol is the
  symbol times the kernel of `τ_μ` at the reflected point.  The reflection is the one already
  visible in `eq:tau-Edrei` -- a denominator parameter sits at `-β_j` in the support -- and it
  is what turns `1/(1-su)` into the Euler factors of the symbol.

The radius `1/2` is not the true radius of convergence; it is where the estimate
`‖log(1+z)‖ ≤ (3/2)‖z‖` applies with `|p_i| ≤ 1`, which the normalization
`γ + Σα + Σβ = 1` supplies.  Analyticity on the whole disk of convergence is not needed: the
identity is between two functions analytic near `0` and it is their germ at `0` that
`thm:spectral-image` uses.

What remains for `thm:spectral-image`(1) ⟹ (3) is the coefficient side -- that the Taylor
coefficients of `seSymbol` are the sequence `InfiniteSymbol.seSeqInf` builds.  That is a
statement about the product expansion, not about convergence, and it is not proved here.

Sorry-free.
-/

open Complex Filter Topology Set

namespace EdreiRecon

section LogDerivative

/-! ## The Euler factors on `‖u‖ < 1/2`

A single factor `1 + pu` with `|p| ≤ 1` and `‖u‖ < 1/2` has real part at least `1/2`, so it is
nonzero, lies in the slit plane, and `Complex.log` is analytic at it.  Everything below rests
on those three facts and on `Complex.norm_log_one_add_half_le_self`. -/

theorem norm_param_mul_le {p : ℝ} (hp : |p| ≤ 1) {u : ℂ} (hu : ‖u‖ < 1 / 2) :
    ‖(p : ℂ) * u‖ ≤ 1 / 2 := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  nlinarith [norm_nonneg u, abs_nonneg p]

theorem half_le_one_add_re {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) : 1 / 2 ≤ (1 + z).re := by
  have h := (Complex.abs_re_le_norm z).trans hz
  have := (abs_le.mp h).1
  simp only [Complex.add_re, Complex.one_re]
  linarith

theorem one_add_mem_slitPlane {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) : 1 + z ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith [half_le_one_add_re hz]))

theorem one_add_ne_zero' {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) : 1 + z ≠ 0 := by
  intro h
  have := half_le_one_add_re hz
  rw [h] at this
  norm_num at this

/-- The Euler factor is bounded below in modulus, which is what bounds its logarithmic
derivative. -/
theorem half_le_norm_one_add {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) : 1 / 2 ≤ ‖1 + z‖ :=
  le_trans (half_le_one_add_re hz) ((Complex.re_le_norm _).trans (le_refl _))

theorem hasDerivAt_logFactor (p : ℝ) {z : ℂ} (hz : ‖(p : ℂ) * z‖ ≤ 1 / 2) :
    HasDerivAt (fun w : ℂ => Complex.log (1 + (p : ℂ) * w)) ((p : ℂ) / (1 + (p : ℂ) * z)) z := by
  have h1 : HasDerivAt (fun w : ℂ => 1 + (p : ℂ) * w) (p : ℂ) z := by
    simpa using ((hasDerivAt_id z).const_mul (p : ℂ)).const_add (1 : ℂ)
  exact h1.clog (one_add_mem_slitPlane hz)

/-! ## The series of logarithms -/

/-- `∑_i log(1 + p_i u)`, the logarithm of one of the symbol's two products. -/
noncomputable def logProdTerm (p : ℕ → ℝ) (u : ℂ) : ℂ :=
  ∑' i, Complex.log (1 + (p i : ℂ) * u)

theorem summable_logFactor {p : ℕ → ℝ} (hp : ∀ i, |p i| ≤ 1) (hsp : Summable fun i => |p i|)
    {u : ℂ} (hu : ‖u‖ < 1 / 2) :
    Summable fun i => Complex.log (1 + (p i : ℂ) * u) := by
  refine Summable.of_norm_bounded ((hsp.mul_right ‖u‖).mul_left (3 / 2)) fun i => ?_
  refine (Complex.norm_log_one_add_half_le_self (norm_param_mul_le (hp i) hu)).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]

/-- The derivative bound: `‖p_i/(1 + p_i u)‖ ≤ 2|p_i|`, uniformly on the disk. -/
theorem norm_logFactor_deriv_le {p : ℝ} (hp : |p| ≤ 1) {z : ℂ} (hz : ‖z‖ < 1 / 2) :
    ‖(p : ℂ) / (1 + (p : ℂ) * z)‖ ≤ 2 * |p| := by
  have hpz := norm_param_mul_le hp hz
  have hden : 1 / 2 ≤ ‖1 + (p : ℂ) * z‖ := half_le_norm_one_add hpz
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
  rw [div_le_iff₀ (by linarith : (0 : ℝ) < ‖1 + (p : ℂ) * z‖)]
  nlinarith [abs_nonneg p]

theorem hasDerivAt_logProdTerm {p : ℕ → ℝ} (hp : ∀ i, |p i| ≤ 1) (hsp : Summable fun i => |p i|)
    {u : ℂ} (hu : ‖u‖ < 1 / 2) :
    HasDerivAt (logProdTerm p) (∑' i, (p i : ℂ) / (1 + (p i : ℂ) * u)) u := by
  have hball : IsOpen (Metric.ball (0 : ℂ) (1 / 2)) := Metric.isOpen_ball
  have hconn : IsPreconnected (Metric.ball (0 : ℂ) (1 / 2)) :=
    (convex_ball (0 : ℂ) (1 / 2)).isPreconnected
  have hmem : u ∈ Metric.ball (0 : ℂ) (1 / 2) := by simpa [Metric.mem_ball] using hu
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (1 / 2) := by simp
  have key : HasDerivAt (fun z : ℂ => ∑' i, Complex.log (1 + (p i : ℂ) * z))
      (∑' i, (p i : ℂ) / (1 + (p i : ℂ) * u)) u := by
    refine hasDerivAt_tsum_of_isPreconnected (u := fun i => 2 * |p i|)
      (g := fun i w => Complex.log (1 + (p i : ℂ) * w))
      (g' := fun i w => (p i : ℂ) / (1 + (p i : ℂ) * w))
      (hsp.mul_left 2) hball hconn (fun i z hz => ?_) (fun i z hz => ?_) h0 ?_ hmem
    · exact hasDerivAt_logFactor (p i)
        (norm_param_mul_le (hp i) (by simpa [Metric.mem_ball] using hz))
    · exact norm_logFactor_deriv_le (hp i) (by simpa [Metric.mem_ball] using hz)
    · simp
  exact key

/-! ## The symbol -/

/-- The logarithm of the Schoenberg--Edrei symbol. -/
noncomputable def logSeSymbol (gam : ℝ) (α β : ℕ → ℝ) (u : ℂ) : ℂ :=
  (gam : ℂ) * u + logProdTerm α u - logProdTerm (fun j => -(β j)) u

/-- The Schoenberg--Edrei symbol `e^{γu} ∏_i (1+α_i u) / ∏_j (1-β_j u)` of `eq:SE-symbol`. -/
noncomputable def seSymbol (gam : ℝ) (α β : ℕ → ℝ) (u : ℂ) : ℂ :=
  Complex.exp (logSeSymbol gam α β u)

/-- The denominator series in the form `eq:SE-symbol` displays it. -/
theorem logProdTerm_neg (β : ℕ → ℝ) (u : ℂ) :
    logProdTerm (fun j => -(β j)) u = ∑' j, Complex.log (1 - (β j : ℂ) * u) := by
  refine tsum_congr fun j => congrArg Complex.log ?_
  push_cast
  ring

theorem logSeSymbol_eq (gam : ℝ) (α β : ℕ → ℝ) (u : ℂ) :
    logSeSymbol gam α β u
      = (gam : ℂ) * u + (∑' i, Complex.log (1 + (α i : ℂ) * u))
        - ∑' j, Complex.log (1 - (β j : ℂ) * u) := by
  rw [logSeSymbol, logProdTerm_neg]
  rfl

/-- The numerator series really is the infinite product `∏_i (1+α_i u)`. -/
theorem hasProd_seSymbolNumer {p : ℕ → ℝ} (hp : ∀ i, |p i| ≤ 1) (hsp : Summable fun i => |p i|)
    {u : ℂ} (hu : ‖u‖ < 1 / 2) :
    HasProd (fun i => 1 + (p i : ℂ) * u) (Complex.exp (logProdTerm p u)) := by
  have h := ((summable_logFactor hp hsp hu).hasSum).cexp
  have hfun : (Complex.exp ∘ fun i => Complex.log (1 + (p i : ℂ) * u))
      = fun i => 1 + (p i : ℂ) * u := by
    funext i
    exact Complex.exp_log (one_add_ne_zero' (norm_param_mul_le (hp i) hu))
  rwa [hfun] at h

/-- The denominator series really is the infinite product `∏_j (1-β_j u)`. -/
theorem hasProd_seSymbolDenom {β : ℕ → ℝ} (hβ : ∀ j, |β j| ≤ 1) (hsβ : Summable fun j => |β j|)
    {u : ℂ} (hu : ‖u‖ < 1 / 2) :
    HasProd (fun j => 1 - (β j : ℂ) * u)
      (Complex.exp (logProdTerm (fun j => -(β j)) u)) := by
  have hp : ∀ j, |(-(β j))| ≤ 1 := fun j => by rw [abs_neg]; exact hβ j
  have hsp : Summable fun j => |(-(β j))| := by simpa using hsβ
  have h := hasProd_seSymbolNumer hp hsp hu
  have hfun : (fun j => 1 + ((-(β j) : ℝ) : ℂ) * u) = fun j => 1 - (β j : ℂ) * u := by
    funext j
    push_cast
    ring
  rwa [hfun] at h

/-- **The symbol is the product `eq:SE-symbol` displays.**  Both products converge, and the
symbol is `e^{γu}` times the first divided by the second. -/
theorem seSymbol_eq_mul {gam : ℝ} {α β : ℕ → ℝ} (hα : ∀ i, |α i| ≤ 1) (hβ : ∀ j, |β j| ≤ 1)
    (hsα : Summable fun i => |α i|) (hsβ : Summable fun j => |β j|) {u : ℂ} (hu : ‖u‖ < 1 / 2) :
    seSymbol gam α β u
      = Complex.exp ((gam : ℂ) * u) * (∏' i, (1 + (α i : ℂ) * u))
        * (∏' j, (1 - (β j : ℂ) * u))⁻¹ := by
  rw [(hasProd_seSymbolNumer hα hsα hu).tprod_eq, (hasProd_seSymbolDenom hβ hsβ hu).tprod_eq,
    seSymbol, logSeSymbol, Complex.exp_sub, Complex.exp_add, div_eq_mul_inv]

/-! ## The logarithmic derivative -/

theorem hasDerivAt_logSeSymbol {gam : ℝ} {α β : ℕ → ℝ} (hα : ∀ i, |α i| ≤ 1)
    (hβ : ∀ j, |β j| ≤ 1) (hsα : Summable fun i => |α i|) (hsβ : Summable fun j => |β j|)
    {u : ℂ} (hu : ‖u‖ < 1 / 2) :
    HasDerivAt (logSeSymbol gam α β)
      ((gam : ℂ) + (∑' i, (α i : ℂ) * (1 + (α i : ℂ) * u)⁻¹)
        + ∑' j, (β j : ℂ) * (1 - (β j : ℂ) * u)⁻¹) u := by
  have hp : ∀ j, |(-(β j))| ≤ 1 := fun j => by rw [abs_neg]; exact hβ j
  have hsp : Summable fun j => |(-(β j))| := by simpa using hsβ
  have hlin : HasDerivAt (fun w : ℂ => (gam : ℂ) * w) (gam : ℂ) u := by
    simpa using (hasDerivAt_id u).const_mul (gam : ℂ)
  have hnum := hasDerivAt_logProdTerm hα hsα hu
  have hden := hasDerivAt_logProdTerm hp hsp hu
  have hcombine := (hlin.add hnum).sub hden
  refine hcombine.congr_deriv ?_
  have hnegsum : (∑' j, ((-(β j) : ℝ) : ℂ) / (1 + ((-(β j) : ℝ) : ℂ) * u))
      = -∑' j, (β j : ℂ) * (1 - (β j : ℂ) * u)⁻¹ := by
    rw [← tsum_neg]
    refine tsum_congr fun j => ?_
    push_cast
    rw [div_eq_mul_inv]
    ring_nf
  rw [hnegsum]
  have hnumsum : (∑' i, (α i : ℂ) / (1 + (α i : ℂ) * u))
      = ∑' i, (α i : ℂ) * (1 + (α i : ℂ) * u)⁻¹ :=
    tsum_congr fun i => div_eq_mul_inv _ _
  rw [hnumsum]
  ring

/-- **The derivative of the symbol is the symbol times the kernel of `τ_μ`.** -/
theorem hasDerivAt_seSymbol {gam : ℝ} {α β : ℕ → ℝ} (hα : ∀ i, |α i| ≤ 1)
    (hβ : ∀ j, |β j| ≤ 1) (hsα : Summable fun i => |α i|) (hsβ : Summable fun j => |β j|)
    {u : ℂ} (hu : ‖u‖ < 1 / 2) :
    HasDerivAt (seSymbol gam α β)
      (seSymbol gam α β u * ((gam : ℂ) + (∑' i, (α i : ℂ) * (1 + (α i : ℂ) * u)⁻¹)
        + ∑' j, (β j : ℂ) * (1 - (β j : ℂ) * u)⁻¹)) u := by
  exact (hasDerivAt_logSeSymbol (gam := gam) hα hβ hsα hsβ hu).cexp

/-- **`eq:parameter-measure`, analytic half.**  For a normalized Schoenberg--Edrei symbol with
summably many parameters, the logarithmic derivative of the symbol at `u` is the kernel of the
parameter measure `τ_μ` at `-u`.

This is what joins `InfiniteParamMeasure` to the symbol: `kernelMeasure_tauEdrei` evaluates the
measure integral as a pair of series, and `hasDerivAt_seSymbol` produces the same pair of series
as `f'/f`.  The sign is the reflection already visible in `eq:tau-Edrei`, where a denominator
parameter sits at `-β_j`. -/
theorem hasDerivAt_seSymbol_kernelMeasure {gam : ℝ} {α β : ℕ → ℝ} (hgam : 0 ≤ gam)
    (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j) (hsα : Summable α) (hsβ : Summable β)
    (hnorm : gam + (∑' i, α i) + ∑' j, β j = 1) {u : ℂ} (hu : ‖u‖ < 1 / 2) :
    HasDerivAt (seSymbol gam α β)
      (seSymbol gam α β u * kernelMeasure (tauEdrei gam α β) (-u)) u := by
  obtain ⟨hα1, hβ1⟩ := param_le_one hgam hα hβ hsα hsβ hnorm
  have hαabs : ∀ i, |α i| ≤ 1 := fun i => by rw [abs_of_nonneg (hα i)]; exact hα1 i
  have hβabs : ∀ j, |β j| ≤ 1 := fun j => by rw [abs_of_nonneg (hβ j)]; exact hβ1 j
  have hsαabs : Summable fun i => |α i| := by
    simpa [abs_of_nonneg, fun i => abs_of_nonneg (hα i)] using hsα
  have hsβabs : Summable fun j => |β j| := by
    simpa [abs_of_nonneg, fun j => abs_of_nonneg (hβ j)] using hsβ
  have hker := kernelMeasure_tauEdrei hgam hα hβ hsα hsβ hnorm
    (u := -u) (by rw [norm_neg]; linarith)
  rw [hker]
  have hrw : ((gam : ℂ) + (∑' i, (α i : ℂ) * (1 - (α i : ℂ) * (-u))⁻¹)
      + ∑' j, (β j : ℂ) * (1 + (β j : ℂ) * (-u))⁻¹)
      = (gam : ℂ) + (∑' i, (α i : ℂ) * (1 + (α i : ℂ) * u)⁻¹)
        + ∑' j, (β j : ℂ) * (1 - (β j : ℂ) * u)⁻¹ := by
    congr 1
    · congr 1
      exact tsum_congr fun i => by ring_nf
    · exact tsum_congr fun j => by ring_nf
  rw [hrw]
  exact hasDerivAt_seSymbol hαabs hβabs hsαabs hsβabs hu

/-- The symbol is nonvanishing on the disk, so `f'/f` is defined there. -/
theorem seSymbol_ne_zero (gam : ℝ) (α β : ℕ → ℝ) (u : ℂ) : seSymbol gam α β u ≠ 0 :=
  Complex.exp_ne_zero _

/-- `logDeriv f = K_τ(-·)`, the quotient form of `hasDerivAt_seSymbol_kernelMeasure`. -/
theorem logDeriv_seSymbol {gam : ℝ} {α β : ℕ → ℝ} (hgam : 0 ≤ gam) (hα : ∀ i, 0 ≤ α i)
    (hβ : ∀ j, 0 ≤ β j) (hsα : Summable α) (hsβ : Summable β)
    (hnorm : gam + (∑' i, α i) + ∑' j, β j = 1) {u : ℂ} (hu : ‖u‖ < 1 / 2) :
    logDeriv (seSymbol gam α β) u = kernelMeasure (tauEdrei gam α β) (-u) := by
  have h := hasDerivAt_seSymbol_kernelMeasure hgam hα hβ hsα hsβ hnorm hu
  rw [logDeriv_apply, h.deriv, mul_comm, mul_div_assoc,
    div_self (seSymbol_ne_zero gam α β u), mul_one]

/-! ## Non-vacuity, and a cross-check on the reflection

The reflection in `hasDerivAt_seSymbol_kernelMeasure` -- that the kernel is evaluated at `-u`
and not at `u` -- is the one place a sign can hide, because both orientations typecheck.  The
witness below pins it: at `γ = 1/2` with a single numerator parameter `α_0 = 1/2` the symbol is
`e^{u/2}(1+u/2)`, and the general theorem is made to produce the derivative that a direct
differentiation of that function gives.  With the kernel taken at `u` instead of `-u` the two
disagree. -/

theorem logProdTerm_zero (u : ℂ) : logProdTerm (fun _ => 0) u = 0 := by
  simp [logProdTerm]

/-- The pure exponential: `γ = 1`, no parameters, `f(u) = e^u`. -/
theorem seSymbol_exp (u : ℂ) : seSymbol 1 (fun _ => 0) (fun _ => 0) u = Complex.exp u := by
  simp [seSymbol, logSeSymbol, logProdTerm_zero]

/-- One numerator parameter `α_0 = 1/2`, the rest zero. -/
noncomputable def oneParam : ℕ → ℝ := fun i => if i = 0 then 1 / 2 else 0

theorem oneParam_zero : oneParam 0 = 1 / 2 := by simp [oneParam]

theorem tsum_oneParam : ∑' i, oneParam i = 1 / 2 := by
  rw [tsum_eq_single 0 fun i hi => by simp [oneParam, hi]]
  simp [oneParam]

theorem summable_oneParam : Summable oneParam := by
  refine summable_of_ne_finset_zero (s := {0}) fun i hi => ?_
  simp only [Finset.mem_singleton] at hi
  simp [oneParam, hi]

theorem oneParam_nonneg (i : ℕ) : 0 ≤ oneParam i := by
  unfold oneParam; split <;> norm_num

theorem logProdTerm_oneParam (u : ℂ) :
    logProdTerm oneParam u = Complex.log (1 + (1 : ℂ) / 2 * u) := by
  rw [logProdTerm, tsum_eq_single 0 fun i hi => by simp [oneParam, hi]]
  norm_num [oneParam]

theorem seSymbol_oneParam {u : ℂ} (hu : ‖u‖ < 1 / 2) :
    seSymbol (1 / 2) oneParam (fun _ => 0) u
      = Complex.exp ((1 : ℂ) / 2 * u) * (1 + (1 : ℂ) / 2 * u) := by
  have hne : (1 : ℂ) + (1 : ℂ) / 2 * u ≠ 0 := by
    have : ‖((1 / 2 : ℝ) : ℂ) * u‖ ≤ 1 / 2 := norm_param_mul_le (by norm_num) hu
    have h := one_add_ne_zero' this
    simpa using h
  rw [seSymbol, logSeSymbol, logProdTerm_oneParam]
  simp only [neg_zero]
  rw [logProdTerm_zero, sub_zero, Complex.exp_add, Complex.exp_log hne]
  norm_num

/-- The derivative of `e^{u/2}(1+u/2)`, computed directly. -/
theorem hasDerivAt_oneParam_direct (u : ℂ) :
    HasDerivAt (fun w : ℂ => Complex.exp ((1 : ℂ) / 2 * w) * (1 + (1 : ℂ) / 2 * w))
      (Complex.exp ((1 : ℂ) / 2 * u) * ((1 : ℂ) / 2 * (1 + (1 : ℂ) / 2 * u) + (1 : ℂ) / 2)) u := by
  have hlin : HasDerivAt (fun w : ℂ => (1 : ℂ) / 2 * w) ((1 : ℂ) / 2) u := by
    simpa using (hasDerivAt_id u).const_mul ((1 : ℂ) / 2)
  have hfac : HasDerivAt (fun w : ℂ => 1 + (1 : ℂ) / 2 * w) ((1 : ℂ) / 2) u := by
    simpa using hlin.const_add (1 : ℂ)
  have h := hlin.cexp.mul hfac
  refine h.congr_deriv ?_
  ring

/-- **The general theorem reproduces that derivative.**  Nothing here is computed by hand: the
value comes out of `hasDerivAt_seSymbol_kernelMeasure` with the kernel evaluated through
`kernelMeasure_tauEdrei`, and it agrees with `hasDerivAt_oneParam_direct`. -/
theorem hasDerivAt_seSymbol_oneParam {u : ℂ} (hu : ‖u‖ < 1 / 2) :
    HasDerivAt (seSymbol (1 / 2) oneParam (fun _ => 0))
      (Complex.exp ((1 : ℂ) / 2 * u) * ((1 : ℂ) / 2 * (1 + (1 : ℂ) / 2 * u) + (1 : ℂ) / 2)) u := by
  have hnorm : (1 / 2 : ℝ) + (∑' i, oneParam i) + ∑' _ : ℕ, (0 : ℝ) = 1 := by
    rw [tsum_oneParam]; norm_num
  have h := hasDerivAt_seSymbol_kernelMeasure (gam := 1 / 2) (α := oneParam) (β := fun _ => 0)
    (by norm_num) oneParam_nonneg (fun _ => le_refl 0) summable_oneParam summable_zero hnorm hu
  refine h.congr_deriv ?_
  rw [seSymbol_oneParam hu,
    kernelMeasure_tauEdrei (by norm_num) oneParam_nonneg (fun _ => le_refl 0) summable_oneParam
      summable_zero hnorm (u := -u) (by rw [norm_neg]; linarith)]
  have hne : (1 : ℂ) + (1 : ℂ) / 2 * u ≠ 0 := by
    have : ‖((1 / 2 : ℝ) : ℂ) * u‖ ≤ 1 / 2 := norm_param_mul_le (by norm_num) hu
    simpa using one_add_ne_zero' this
  rw [tsum_eq_single 0 fun i hi => by simp [oneParam, hi], oneParam_zero,
    show ∑' _ : ℕ, ((0 : ℝ) : ℂ) * (1 + ((0 : ℝ) : ℂ) * -u)⁻¹ = 0 by simp]
  have hne2 : (2 : ℂ) + u ≠ 0 := fun h => hne (by linear_combination h / 2)
  push_cast
  rw [add_zero, show (1 : ℂ) - 1 / 2 * -u = 1 + 1 / 2 * u by ring]
  field_simp

end LogDerivative

end EdreiRecon
