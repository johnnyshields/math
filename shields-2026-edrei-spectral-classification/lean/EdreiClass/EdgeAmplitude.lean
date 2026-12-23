/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Shields
-/
import EdreiClass.EdgeUniformizer

/-!
# The amplitude's phase, and `eq:beta-shift` with `δ` identified

Formalizes `shields-2026-edrei-spectral-classification.tex`, §9 «Generic bi-infinite bands
and two sinc edges» (`lem:edge-normal-form`, `eq:edge-sine`, `eq:beta-shift`).

`EdgeResidues.betaShift_eq_neg_deltaDeriv` assembles the right-hand side of
`eq:beta-shift` from `τg'(τ)/g(τ) - τf'''(τ)/(3f''(τ))`.  What it does not do is *identify*
that expression as `-δ'(0)` for `δ = arg A`.  This module does, and with it `eq:beta-shift`
is proved from the amplitude rather than assumed.

## `δ` is a branch, not the principal argument

`δ` is `arg A` on a **continuous branch**, and the distinction is load-bearing rather than
pedantic: `A(0) = W(p_*)g(τ)/(p_*τf''(τ))` is real, and it is *negative* whenever
`f''(τ) < 0` — which is exactly the lower edge, where `τ` is an interior maximum.  There the
principal `Complex.arg` sits on its own cut and is not even continuous at `θ = 0`.  So `δ`
is taken as `Im ∘ L` for an analytic branch `L` of `\log A`, which is what the paper's
"`\log A = \log(iθ) + \log W(p) - \log p + \log g(t_+) - \log f'(t_+)`" means; the branch
constant is the proof's "the first term contributes only a constant to `arg A`", and it
drops on differentiation.

* `deriv_branch_eq` — `L'(0) = A'(0)/A(0)` for any branch.
* `hasDerivAt_delta` — **`δ'(0) = Im(A'(0)/A(0))`**, as a real derivative along the real
  `θ` axis.  `HasDerivAt.comp_ofReal` restricts the complex derivative and `Complex.imCLM`
  takes the imaginary part.

## The amplitude

* `exists_simpleZeroFactor` — an analytic `F` with `F(0) = 0` is `z·G(z)` with `G` analytic,
  `G(0) = F'(0)` and `G'(0) = F''(0)/2`.  Built from `dslope` and Mathlib's removable
  singularity theorem.
* `exists_amplitudeFactor` — **the paper's step (4)**:
  `f'(t_+(θ)) = iθ·τf''(τ)·Φ(θ)` with `Φ` analytic, `Φ(0) = 1` and
  `Φ'(0) = i·τf'''(τ)/(3f''(τ))`.  The coefficient is `τf'''/(2f'') - a` reduced by
  `a = τf'''/(6f'')`, which is `EdgeResidues.edgeCubic_sub_eq`; here it comes out of
  `F''(0) = f'''(τ)T'(0)² + f''(τ)T''(0) = -2τ²f'''(τ)/3` instead, with no expansion.
* `amplitude_logDeriv_eq` — **`A'(0)/A(0) = iτ·g'(τ)/g(τ) - Φ'(0)/Φ(0)`**.  `W(p)` and
  `1/p` drop out because `p` is even in `θ` (`TwoCluster.edgeParam_neg`), so `p'(0) = 0`.

## `eq:beta-shift`

* `neg_deltaDeriv_eq_betaShift` — **`-δ'(0) = β_{k,±}`**, given that the two real
  the amplitude's logarithmic derivative.  This is `eq:beta-shift` with `δ` identified
  rather than named — and it needs **no** reality hypothesis, because `Im(iw) = Re w`.

`scripts/verify_edge_delta_deriv.py` checks the five steps, three exactly and two at high
precision, including that the principal argument really does fail at a negative `A(0)`.

Sorry-free.
-/

open Set Filter Topology

namespace EdreiClass

namespace EdgeAmplitude

/-! ## The phase of an analytic branch -/

/-- The logarithmic derivative of a branch: `L'(0) = A'(0)/A(0)`. -/
theorem deriv_branch_eq {A L : ℂ → ℂ} (hL : AnalyticAt ℂ L 0)
    (hexp : ∀ᶠ z in 𝓝 (0 : ℂ), Complex.exp (L z) = A z) (hA0 : A 0 ≠ 0) :
    deriv L 0 = deriv A 0 / A 0 := by
  have hval : Complex.exp (L 0) = A 0 := hexp.self_of_nhds
  have hLd : HasDerivAt (fun z => Complex.exp (L z)) (Complex.exp (L 0) * deriv L 0) 0 := by
    have h := hL.differentiableAt.hasDerivAt.cexp
    simpa [mul_comm] using h
  have hEq : deriv (fun z => Complex.exp (L z)) 0 = deriv A 0 :=
    Filter.EventuallyEq.deriv_eq hexp
  rw [hLd.deriv, hval] at hEq
  field_simp
  linear_combination hEq

/-- **`δ'(0) = Im(A'(0)/A(0))`.**  `δ = arg A` on the branch `L`, differentiated along the
real `θ` axis.  Nothing here uses the principal argument, which at a negative `A(0)` — the
lower edge — is not even continuous at the origin. -/
theorem hasDerivAt_delta {A L : ℂ → ℂ} (hL : AnalyticAt ℂ L 0)
    (hexp : ∀ᶠ z in 𝓝 (0 : ℂ), Complex.exp (L z) = A z) (hA0 : A 0 ≠ 0) :
    HasDerivAt (fun x : ℝ => (L (x : ℂ)).im) (deriv A 0 / A 0).im 0 := by
  have hd : HasDerivAt L (deriv A 0 / A 0) 0 := by
    have h := hL.differentiableAt.hasDerivAt
    rwa [deriv_branch_eq hL hexp hA0] at h
  have hd0 : HasDerivAt L (deriv A 0 / A 0) ((0 : ℝ) : ℂ) := by simpa using hd
  have hr : HasDerivAt (fun x : ℝ => L (x : ℂ)) (deriv A 0 / A 0) 0 := hd0.comp_ofReal
  have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hr
  simpa [Function.comp_def] using him

/-! ## Splitting off a simple zero -/

/-- **An analytic function vanishing at the origin is `z·G(z)`**, with `G` analytic,
`G(0) = F'(0)` and `G'(0) = F''(0)/2`.  `dslope` plus Mathlib's removable singularity
theorem. -/
theorem exists_simpleZeroFactor {F : ℂ → ℂ} (hF : AnalyticAt ℂ F 0) (hF0 : F 0 = 0) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧ (∀ z, F z = z * G z) ∧ G 0 = deriv F 0 ∧
      deriv G 0 = deriv (deriv F) 0 / 2 := by
  -- `F` is differentiable on a ball about the origin
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hF.eventually_analyticAt
  have hballmem : Metric.ball (0 : ℂ) ε ∈ 𝓝 (0 : ℂ) := Metric.ball_mem_nhds _ hε
  have hFdiff : DifferentiableOn ℂ F (Metric.ball (0 : ℂ) ε) := fun z hz =>
    (hball (by simpa [dist_eq_norm] using hz)).differentiableAt.differentiableWithinAt
  have hGdiff : DifferentiableOn ℂ (dslope F 0) (Metric.ball (0 : ℂ) ε) :=
    (Complex.differentiableOn_dslope hballmem).mpr hFdiff
  have hGa : AnalyticAt ℂ (dslope F 0) 0 := hGdiff.analyticAt hballmem
  have hfac : ∀ z, F z = z * dslope F 0 z := by
    intro z
    have := sub_smul_dslope_of_zero (f := F) (a := (0 : ℂ)) hF0 z
    simpa using this.symm
  refine ⟨dslope F 0, hGa, hfac, dslope_same F 0, ?_⟩
  -- differentiate `F z = z G z` twice
  have hfun : F = fun z => z * dslope F 0 z := funext hfac
  have hd1 : ∀ᶠ z in 𝓝 (0 : ℂ), deriv F z
      = dslope F 0 z + z * deriv (dslope F 0) z := by
    filter_upwards [hGa.eventually_analyticAt] with z hz
    have hbase : HasDerivAt (fun v : ℂ => v * dslope F 0 v)
        (1 * dslope F 0 z + z * deriv (dslope F 0) z) z :=
      (hasDerivAt_id' (x := z)).fun_mul hz.differentiableAt.hasDerivAt
    have h : HasDerivAt F (1 * dslope F 0 z + z * deriv (dslope F 0) z) z :=
      hbase.congr_of_eventuallyEq (Filter.Eventually.of_forall hfac)
    rw [h.deriv]; ring
  have hd2 : deriv (deriv F) 0 = 2 * deriv (dslope F 0) 0 := by
    have hE : deriv F =ᶠ[𝓝 (0 : ℂ)] fun z => dslope F 0 z + z * deriv (dslope F 0) z := hd1
    rw [hE.deriv_eq]
    have h : HasDerivAt (fun v : ℂ => dslope F 0 v + v * deriv (dslope F 0) v)
        (deriv (dslope F 0) 0
          + (1 * deriv (dslope F 0) 0 + 0 * deriv (deriv (dslope F 0)) 0)) 0 :=
      hGa.differentiableAt.hasDerivAt.fun_add
        ((hasDerivAt_id' (x := (0 : ℂ))).fun_mul hGa.deriv.differentiableAt.hasDerivAt)
    rw [h.deriv]; ring
  rw [hd2]; ring

/-! ## The regularized amplitude factor -/

/-- **`lem:edge-normal-form`, step (4).**  `f'(t_+(θ)) = iθ·τf''(τ)·Φ(θ)` with `Φ`
analytic, `Φ(0) = 1` and `Φ'(0) = i·τf'''(τ)/(3f''(τ))`.

The cubic coefficient enters through `T''(0) = 2τa` with `a = τf'''/(6f'')`, which is
`EdgeResidues.edgeCubic_eq` transported to the `θ` coordinate by
`EdgeUniformizer.edgeCubic_eq_theta_coeff`.  The composite second derivative
`F''(0) = f'''(τ)T'(0)² + f''(τ)T''(0)` is `-2τ²f'''(τ)/3`, and halving it after the
`dslope` gives the stated `Φ'(0)`. -/
theorem exists_amplitudeFactor {f T : ℂ → ℂ} {τ : ℂ}
    (hf : AnalyticAt ℂ (deriv f) τ) (hT : AnalyticAt ℂ T 0) (hT0 : T 0 = τ)
    (hcrit : deriv f τ = 0) (hτ : τ ≠ 0) (hf2 : deriv (deriv f) τ ≠ 0)
    (hT1 : deriv T 0 = Complex.I * τ)
    (hT2 : deriv (deriv T) 0
      = 2 * τ * (τ * deriv (deriv (deriv f)) τ / (6 * deriv (deriv f) τ))) :
    ∃ Φ : ℂ → ℂ, AnalyticAt ℂ Φ 0 ∧
      (∀ z, deriv f (T z) = Complex.I * z * (τ * deriv (deriv f) τ) * Φ z) ∧
      Φ 0 = 1 ∧
      deriv Φ 0
        = Complex.I * (τ * deriv (deriv (deriv f)) τ / (3 * deriv (deriv f) τ)) := by
  have hfT : AnalyticAt ℂ (deriv f) (T 0) := by rw [hT0]; exact hf
  have hFa : AnalyticAt ℂ (fun z => deriv f (T z)) 0 := hfT.comp hT
  have hF0 : (fun z => deriv f (T z)) 0 = 0 := by simp only [hT0, hcrit]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  -- the two derivatives of `f' ∘ t_+` at the edge
  have hF1 : deriv (fun z => deriv f (T z)) 0 = deriv (deriv f) τ * (Complex.I * τ) := by
    have h : HasDerivAt (fun z => deriv f (T z)) (deriv (deriv f) (T 0) * deriv T 0) 0 :=
      hfT.differentiableAt.hasDerivAt.comp 0 hT.differentiableAt.hasDerivAt
    rw [h.deriv, hT0, hT1]
  have hF2 : deriv (deriv (fun z => deriv f (T z))) 0
      = -(2 * τ ^ 2 * deriv (deriv (deriv f)) τ / 3) := by
    rw [EdgeUniformizer.deriv_two_comp hfT hT, hT0, hT1, hT2, mul_pow, hI2]
    field_simp
    ring
  obtain ⟨G, hGa, hfac, hG0, hG1⟩ := exists_simpleZeroFactor hFa hF0
  have hc : Complex.I * τ * deriv (deriv f) τ ≠ 0 :=
    mul_ne_zero (mul_ne_zero Complex.I_ne_zero hτ) hf2
  refine ⟨fun z => G z / (Complex.I * τ * deriv (deriv f) τ), hGa.div_const, ?_, ?_, ?_⟩
  · intro z
    change deriv f (T z) = Complex.I * z * (τ * deriv (deriv f) τ)
      * (G z / (Complex.I * τ * deriv (deriv f) τ))
    rw [hfac z]
    field_simp
  · change G 0 / (Complex.I * τ * deriv (deriv f) τ) = 1
    rw [hG0, hF1]
    field_simp
  · show deriv (fun z => G z / (Complex.I * τ * deriv (deriv f) τ)) 0
      = Complex.I * (τ * deriv (deriv (deriv f)) τ / (3 * deriv (deriv f) τ))
    rw [deriv_div_const, hG1, hF2, div_eq_iff hc]
    field_simp
    linear_combination (-(deriv (deriv (deriv f)) τ)) * hI2

/-! ## The amplitude's logarithmic derivative -/

/-- **`A'(0)/A(0) = iτ·g'(τ)/g(τ) - Φ'(0)/Φ(0)`.**  The inner-cluster factor `W(p)` and the
`1/p` both drop out, because `p` is an even analytic function of `θ`
(`TwoCluster.edgeParam_neg`) and so has `p'(0) = 0`. -/
theorem amplitude_logDeriv_eq {W p Gg T Φ Aamp : ℂ → ℂ} {τ c : ℂ}
    (hW : AnalyticAt ℂ W (p 0)) (hp : AnalyticAt ℂ p 0) (hG : AnalyticAt ℂ Gg τ)
    (hT : AnalyticAt ℂ T 0) (hT0 : T 0 = τ) (hΦ : AnalyticAt ℂ Φ 0)
    (hp0 : deriv p 0 = 0) (hT1 : deriv T 0 = Complex.I * τ)
    (hWne : W (p 0) ≠ 0) (hpne : p 0 ≠ 0) (hGne : Gg τ ≠ 0) (hΦne : Φ 0 ≠ 0) (hc : c ≠ 0)
    (hA : ∀ z, Aamp z = W (p z) * Gg (T z) / (p z * (c * Φ z))) :
    logDeriv Aamp 0 = Complex.I * τ * logDeriv Gg τ - logDeriv Φ 0 := by
  have hGT0 : AnalyticAt ℂ Gg (T 0) := by rw [hT0]; exact hG
  have hnumD : HasDerivAt (fun z => W (p z) * Gg (T z))
      (deriv W (p 0) * deriv p 0 * Gg (T 0)
        + W (p 0) * (deriv Gg (T 0) * deriv T 0)) 0 :=
    (hW.differentiableAt.hasDerivAt.comp 0 hp.differentiableAt.hasDerivAt).fun_mul
      (hGT0.differentiableAt.hasDerivAt.comp 0 hT.differentiableAt.hasDerivAt)
  have hdenD : HasDerivAt (fun z => p z * (c * Φ z))
      (deriv p 0 * (c * Φ 0) + p 0 * (c * deriv Φ 0)) 0 :=
    hp.differentiableAt.hasDerivAt.fun_mul (hΦ.differentiableAt.hasDerivAt.const_mul c)
  have hden : p 0 * (c * Φ 0) ≠ 0 := mul_ne_zero hpne (mul_ne_zero hc hΦne)
  have hAD : HasDerivAt Aamp
      (((deriv W (p 0) * deriv p 0 * Gg (T 0) + W (p 0) * (deriv Gg (T 0) * deriv T 0))
          * (p 0 * (c * Φ 0))
        - W (p 0) * Gg (T 0) * (deriv p 0 * (c * Φ 0) + p 0 * (c * deriv Φ 0)))
        / (p 0 * (c * Φ 0)) ^ 2) 0 :=
    (hnumD.div hdenD hden).congr_of_eventuallyEq (Filter.Eventually.of_forall hA)
  have hA0 : Aamp 0 = W (p 0) * Gg (T 0) / (p 0 * (c * Φ 0)) := hA 0
  rw [logDeriv_apply, logDeriv_apply, logDeriv_apply, hAD.deriv, hA0, hT0, hT1, hp0]
  field_simp
  ring

/-! ## `eq:beta-shift` -/

/-- **`eq:beta-shift`, with `δ` identified.**  `-δ'(0) = β_{k,±}` for `δ` the phase of the
amplitude on a branch.

No reality hypothesis is needed, and the paper's justification for one — "the inner index
set is stable under conjugation, so `W`, `𝔯_I` and `g(τ)` are real" — is not consumed here.
`A'(0)/A(0)` is `i` times `-β_{k,±}`, and `Im(iw) = Re w` for every `w`, so the real
derivative comes out as `Re β_{k,±}` whatever `β_{k,±}` is.  Reality of `β_{k,±}` is a
separate true statement, and what it buys is that `Re β_{k,±}` is `β_{k,±}` itself. -/
theorem neg_deltaDeriv_eq_betaShift {ι : Type*} {Aamp L Φ : ℂ → ℂ} {τ f2 f3 : ℂ} {k : ℕ}
    {t : ι → ℂ} {s : Finset ι}
    (hL : AnalyticAt ℂ L 0) (hexp : ∀ᶠ z in 𝓝 (0 : ℂ), Complex.exp (L z) = Aamp z)
    (hA0 : Aamp 0 ≠ 0)
    (hlog : logDeriv Aamp 0 = Complex.I * τ * logDeriv (EdgeResidues.innerG k t s) τ
      - logDeriv Φ 0)
    (hΦ : logDeriv Φ 0 = Complex.I * (τ * f3 / (3 * f2)))
    (hτ : τ ≠ 0) (ht : ∀ ν ∈ s, τ - t ν ≠ 0) :
    HasDerivAt (fun x : ℝ => (L (x : ℂ)).im)
      (-(EdgeResidues.betaShift k τ f2 f3 t s).re) 0 := by
  have hd := hasDerivAt_delta hL hexp hA0
  have hval : deriv Aamp 0 / Aamp 0
      = Complex.I * -(EdgeResidues.betaShift k τ f2 f3 t s) := by
    rw [← logDeriv_apply, hlog, hΦ,
      ← EdreiClass.EdgeResidues.betaShift_eq_neg_deltaDeriv k t s hτ ht]
    ring
  rw [hval] at hd
  have him : (Complex.I * -(EdgeResidues.betaShift k τ f2 f3 t s)).im
      = -(EdgeResidues.betaShift k τ f2 f3 t s).re := by
    simp [Complex.mul_im]
  rwa [him] at hd

end EdgeAmplitude

/-! ## Axiom footprint

The guards of `EdreiClass.AxiomCheck` for the declarations of this module. -/

/-- info: 'EdreiClass.EdgeAmplitude.deriv_branch_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EdgeAmplitude.deriv_branch_eq

/-- info: 'EdreiClass.EdgeAmplitude.hasDerivAt_delta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EdgeAmplitude.hasDerivAt_delta

/-- info: 'EdreiClass.EdgeAmplitude.exists_simpleZeroFactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EdgeAmplitude.exists_simpleZeroFactor

/-- info: 'EdreiClass.EdgeAmplitude.exists_amplitudeFactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EdgeAmplitude.exists_amplitudeFactor

/-- info: 'EdreiClass.EdgeAmplitude.amplitude_logDeriv_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EdgeAmplitude.amplitude_logDeriv_eq

/-- info: 'EdreiClass.EdgeAmplitude.neg_deltaDeriv_eq_betaShift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EdgeAmplitude.neg_deltaDeriv_eq_betaShift

end EdreiClass
