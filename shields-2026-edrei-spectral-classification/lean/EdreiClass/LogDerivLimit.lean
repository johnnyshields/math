/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import EdreiClass.EdgeUniform

/-!
# The logarithmic derivative of a locally uniform limit

`edreiRInf` of `PickInfinite` is a *series*; the `R = -z f'/f` it is meant to be is the
logarithmic derivative of an infinite *product*.  `logDeriv_prod` turns a finite product's
logarithmic derivative into a finite sum, so what stands between the two is a limit: does the
logarithmic derivative pass to a locally uniform limit?

It does, wherever the limit does not vanish, and the proof is a division rather than an analytic
argument.  Mathlib's `TendstoLocallyUniformlyOn.deriv` carries the numerator, and the denominator
is bounded away from zero on each compact subset because a nonvanishing continuous function on a
compact set attains a positive minimum.  `EdgeUniform.tendstoUniformlyOn_div` then divides them.

The non-vanishing hypothesis is on the **limit** only.  Convergence puts `F n` eventually within
half of that minimum, so the approximants are nonvanishing on each compact set as a consequence
— which is Hurwitz's theorem in the only form this needs, and `tendstoUniformlyOn_div` derives it
internally rather than assuming it.

**What Mathlib already has, and what it does not.**  `Complex.logDeriv_tendsto` is the *pointwise*
statement — `logDeriv (F n) x → logDeriv f x` at each `x` — and `logDeriv_tprod_eq_tsum` is the
pointwise identity for an infinite product.  **That pointwise identity is what `PickInfinite` should
consume**, and `PickEdrei.neg_mul_logDeriv_zeroFactor` and `neg_mul_logDeriv_poleFactor` are the
per-factor computations that meet it.  What is absent is the *locally uniform* upgrade, which is
this file: `logDeriv_tendsto` divides two pointwise limits, and a uniform quotient needs the
denominator bounded below on each compact set, which is a different argument.

* `tendstoLocallyUniformlyOn_logDeriv` — the limit theorem, locally uniform.
* `logDeriv_tsum_of_tendstoLocallyUniformlyOn` — the partial sums of the factors' logarithmic
  derivatives converge locally uniformly.  The pointwise consequence is Mathlib's, and a caller who
  needs only that should use `logDeriv_tprod_eq_tsum`; this is here for the uniformity.

Sorry-free.
-/

open Filter Topology Set

namespace EdreiClass

/-- **The logarithmic derivative passes to a locally uniform limit**, wherever the limit does not
vanish.  Stated as `deriv (F n)/F n` rather than `logDeriv (F n)` so that it composes with
`EdgeUniform.tendstoUniformlyOn_div` without unfolding; `logDeriv` is that quotient by
definition. -/
theorem tendstoLocallyUniformlyOn_logDeriv {ι : Type*} {φ : Filter ι} [φ.NeBot]
    {F : ι → ℂ → ℂ} {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : TendstoLocallyUniformlyOn F f φ U)
    (hF : ∀ᶠ n in φ, DifferentiableOn ℂ (F n) U) (hf0 : ∀ z ∈ U, f z ≠ 0) :
    TendstoLocallyUniformlyOn (fun n z => deriv (F n) z / F n z)
      (fun z => deriv f z / f z) φ U := by
  have hfd : DifferentiableOn ℂ f U := hf.differentiableOn hF hU
  have hana : AnalyticOnNhd ℂ f U := hfd.analyticOnNhd hU
  have hd : TendstoLocallyUniformlyOn (fun n => deriv (F n)) (deriv f) φ U := hf.deriv hF hU
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU] at hf hd ⊢
  intro K hKU hK
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp [TendstoUniformlyOn]
  have hcf : ContinuousOn f K := (hana.continuousOn).mono hKU
  have hcd : ContinuousOn (deriv f) K := (hana.deriv.continuousOn).mono hKU
  obtain ⟨Mf, hMf⟩ := hK.exists_bound_of_continuousOn hcd
  obtain ⟨Mg, hMg⟩ := hK.exists_bound_of_continuousOn hcf
  obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn hKne hcf.norm
  have hm : 0 < ‖f z₀‖ := norm_pos_iff.mpr (hf0 z₀ (hKU hz₀))
  exact EdgeUniform.tendstoUniformlyOn_div hm (hd K hKU hK) (hf K hKU hK) hMf hMg
    fun z hz => isMinOn_iff.mp hmin z hz

/-- **The logarithmic derivative of an infinite product, as a sum.**  If the partial products
converge locally uniformly to a nonvanishing limit, the limit's logarithmic derivative is the
locally uniform limit of the partial sums of the factors' logarithmic derivatives.  `logDeriv_prod`
does the finite step; `tendstoLocallyUniformlyOn_logDeriv` does the passage.

This is the link `PickInfinite` needs: it makes `edreiRInf`, a series, the `R = -z f'/f` of a
product, once the product's convergence is supplied. -/
theorem logDeriv_tsum_of_tendstoLocallyUniformlyOn {ι : Type*}
    {g : ι → ℂ → ℂ} {f : ℂ → ℂ} {U : Set ℂ} {φ : Filter (Finset ι)} [φ.NeBot] (hU : IsOpen U)
    (hg : ∀ i, DifferentiableOn ℂ (g i) U) (hg0 : ∀ i, ∀ z ∈ U, g i z ≠ 0)
    (hconv : TendstoLocallyUniformlyOn (fun s : Finset ι => fun z => ∏ i ∈ s, g i z) f φ U)
    (hf0 : ∀ z ∈ U, f z ≠ 0) :
    TendstoLocallyUniformlyOn (fun s : Finset ι => fun z => ∑ i ∈ s, deriv (g i) z / g i z)
      (fun z => deriv f z / f z) φ U := by
  classical
  have hdiff : ∀ s : Finset ι, DifferentiableOn ℂ (fun z => ∏ i ∈ s, g i z) U :=
    fun s => DifferentiableOn.fun_finsetProd fun i _ => hg i
  have hlim := tendstoLocallyUniformlyOn_logDeriv hU hconv
    (Filter.Eventually.of_forall hdiff) hf0
  refine hlim.congr fun s z hz => ?_
  have hprod : logDeriv (fun z => ∏ i ∈ s, g i z) z = ∑ i ∈ s, logDeriv (g i) z :=
    logDeriv_fun_prod (fun i _ => hg0 i z hz)
      (fun i _ => ((hg i).differentiableAt (hU.mem_nhds hz)))
  simpa [logDeriv] using hprod

/-! ### Non-vacuity

The bundle is satisfiable: constant factors `g i = 1` make every partial product `1`, so the
convergence hypothesis and both non-vanishing hypotheses hold at once and the conclusion is the
zero series.  Trivial as mathematics, and the point is only that the four hypotheses are
compatible. -/

theorem logDeriv_tsum_nonvacuous :
    TendstoLocallyUniformlyOn
      (fun s : Finset ℕ => fun z : ℂ => ∑ _i ∈ s, deriv (fun _ : ℂ => (1 : ℂ)) z / (1 : ℂ))
      (fun z : ℂ => deriv (fun _ : ℂ => (1 : ℂ)) z / (1 : ℂ)) atTop Set.univ := by
  refine logDeriv_tsum_of_tendstoLocallyUniformlyOn (g := fun _ _ => (1 : ℂ))
    isOpen_univ (fun _ => differentiableOn_const 1) (fun _ _ _ => one_ne_zero) ?_
    (fun _ _ => one_ne_zero)
  have hconst : TendstoLocallyUniformlyOn (fun (_ : Finset ℕ) (_ : ℂ) => (1 : ℂ))
      (fun _ : ℂ => (1 : ℂ)) atTop Set.univ := by
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε hε z _
    exact ⟨Set.univ, Filter.univ_mem, Filter.Eventually.of_forall fun _ _ _ => by simpa using hε⟩
  simpa using hconst

/-! ### Axiom footprint -/

/-- info: 'EdreiClass.tendstoLocallyUniformlyOn_logDeriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendstoLocallyUniformlyOn_logDeriv

/-- info: 'EdreiClass.logDeriv_tsum_of_tendstoLocallyUniformlyOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms logDeriv_tsum_of_tendstoLocallyUniformlyOn

/-- info: 'EdreiClass.logDeriv_tsum_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms logDeriv_tsum_nonvacuous

end EdreiClass
