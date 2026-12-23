/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Shields
-/
import EdreiClass.EdgeUniform

/-!
# The branch `Lg` and the reflection algebra

Formalizes `shields-2026-edrei-spectral-classification.tex`, §9 «Generic bi-infinite bands
and two sinc edges» (`prop:two-cluster`, `lem:edge-normal-form`, `eq:edge-analytic`).

`EdgeUniform` proves `hunif` from three statements that belong to `prop:two-cluster`: the two
Schwarz reflections `EdgeReflective A`, `EdgeReflective Lg`, and the branch choice.  It takes
`A` and `Lg` as abstract analytic data.  This module supplies the two pieces of the
instantiation that do **not** route through the packet expansion, so they are available
whatever happens to `hgap`:

* **`Lg` exists.**  `exists_analyticAt_log` builds an analytic branch of `\log 𝔯_+` at the
  edge from nothing but analyticity and nonvanishing of `𝔯_+`, with the normalization
  `L(0) = \log 𝔯_+(0)` and `L'(0) = 𝔯_+'(0)/𝔯_+(0)` — the logarithmic derivative
  `EdgeUniformizer.branchDeriv_eq` consumes.  Nothing in the tree constructed such a branch
  before; `𝔯_+` is nonvanishing near the edge because it is a product of nonzero level roots.
* **The reflection is an algebra.**  `EdgeReflective` is closed under products and
  quotients, forces its value at the origin to be real, and — the point — passes to a
  logarithm branch only **modulo `2πi`**, because `\log` has no single-valued reflection
  across a negative real value.  `edgeProfileFn_reflective_of_periodic` is the version of
  `EdgeUniform.edgeProfileFn_reflective` that survives that, and it is the one the paper
  needs: `𝔯_+(0) = 𝔯_I(p_*)τ` has `Θ_* = \arg(𝔯_I(p_*)τ) ∈ \{0, π\}`, so it is real but may
  be **negative**, and then no branch of its logarithm is reflective on the nose.

The weakening costs nothing downstream: `Lg` enters `edgeProfileFn` only through
`e^{-n Lg}`, and `e^{-n(2πic)} = 1` for integer `c` and natural `n`.

`scripts/verify_edge_branch.py` checks the branch, its derivative, the reflection algebra,
and that the `2πi` really does appear at a negative value — with the naive
`EdgeReflective Lg` failing there.

Sorry-free.
-/

open Set Filter Topology Complex

namespace EdreiClass

namespace EdgeUniform

/-! ## A local branch of the logarithm -/

/-- **An analytic branch of `\log g` at a point where `g` does not vanish.**  Written
`\log g(z₀) + \log(g(z)/g(z₀))`, which is legitimate because `g(z)/g(z₀)` is near `1` and the
principal logarithm is analytic there; no monodromy question arises because the statement is
local.  This is what supplies the `Lg` of `eq:edge-analytic` from `𝔯_+`. -/
theorem exists_analyticAt_log {g : ℂ → ℂ} {z₀ : ℂ} (hg : AnalyticAt ℂ g z₀) (hg0 : g z₀ ≠ 0) :
    ∃ L : ℂ → ℂ, AnalyticAt ℂ L z₀ ∧ L z₀ = Complex.log (g z₀) ∧
      (∀ᶠ z in 𝓝 z₀, Complex.exp (L z) = g z) ∧
      deriv L z₀ = deriv g z₀ / g z₀ := by
  have hq : AnalyticAt ℂ (fun z => g z / g z₀) z₀ := hg.div_const
  have hq0 : (fun z => g z / g z₀) z₀ = 1 := by simp [div_self hg0]
  have hmem : (fun z => g z / g z₀) z₀ ∈ Complex.slitPlane := by
    rw [hq0]; exact Complex.one_mem_slitPlane
  refine ⟨fun z => Complex.log (g z₀) + Complex.log (g z / g z₀), ?_, ?_, ?_, ?_⟩
  · exact analyticAt_const.add (hq.clog hmem)
  · change Complex.log (g z₀) + Complex.log (g z₀ / g z₀) = Complex.log (g z₀)
    rw [div_self hg0, Complex.log_one, add_zero]
  · -- `exp(L z) = g z₀ · (g z / g z₀) = g z` wherever `g z ≠ 0`
    have hne : ∀ᶠ z in 𝓝 z₀, g z ≠ 0 := hg.continuousAt.eventually_ne hg0
    filter_upwards [hne] with z hz
    rw [Complex.exp_add, Complex.exp_log hg0, Complex.exp_log (div_ne_zero hz hg0)]
    field_simp
  · -- the logarithmic derivative
    have h1 : HasDerivAt (fun z => g z / g z₀) (deriv g z₀ / g z₀) z₀ :=
      (hg.differentiableAt.hasDerivAt).div_const _
    have h2 : HasDerivAt Complex.log ((1 : ℂ)⁻¹) ((fun z => g z / g z₀) z₀) := by
      rw [hq0]; exact Complex.hasDerivAt_log Complex.one_mem_slitPlane
    have hcomp : HasDerivAt (fun z => Complex.log (g z / g z₀))
        ((1 : ℂ)⁻¹ * (deriv g z₀ / g z₀)) z₀ := by
      simpa [Function.comp_def] using h2.comp z₀ h1
    have hL : HasDerivAt (fun z => Complex.log (g z₀) + Complex.log (g z / g z₀))
        (deriv g z₀ / g z₀) z₀ := by
      refine ((hasDerivAt_const z₀ (Complex.log (g z₀))).add hcomp).congr_deriv ?_
      simp
    exact hL.deriv

/-! ## The reflection is an algebra -/

/-- An `EdgeReflective` function is real at the origin.  In particular `𝔯_+(0)` is real,
which is the paper's `Θ_* = \arg(𝔯_I(p_*)τ) ∈ \{0, π\}`. -/
theorem EdgeReflective.im_zero {g : ℂ → ℂ} (h : EdgeReflective g) : (g 0).im = 0 := by
  have h0 := h 0
  simp only [neg_zero, map_zero] at h0
  exact Complex.conj_eq_iff_im.mp h0.symm

theorem EdgeReflective.mul {f g : ℂ → ℂ} (hf : EdgeReflective f) (hg : EdgeReflective g) :
    EdgeReflective fun z => f z * g z := by
  intro z
  simp only [hf z, hg z, map_mul]

theorem EdgeReflective.div {f g : ℂ → ℂ} (hf : EdgeReflective f) (hg : EdgeReflective g) :
    EdgeReflective fun z => f z / g z := by
  intro z
  simp only [hf z, hg z, map_div₀]

theorem EdgeReflective.const_ofReal (c : ℝ) : EdgeReflective fun _ => ((c : ℝ) : ℂ) := by
  intro z
  simp

/-! ## The logarithm reflects only modulo `2πi` -/

/-- **`e^{-nL}` sees only `L` modulo `2πi`.**  So a branch that reflects up to an integer
multiple of `2πi` is as good as one that reflects on the nose, which matters because at a
negative `𝔯_+(0)` — the paper's `Θ_* = π` — no branch reflects on the nose. -/
theorem edgeProfileFn_reflective_of_periodic {A Lg : ℂ → ℂ} (n : ℕ)
    (hA : EdgeReflective A)
    (hL : ∀ z : ℂ, ∃ c : ℤ, Lg (-z)
      = starRingEnd ℂ (Lg (starRingEnd ℂ z)) + (c : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) :
    EdgeReflective (edgeProfileFn A Lg n) := by
  intro z
  obtain ⟨c, hc⟩ := hL z
  simp only [edgeProfileFn, hA z, hc]
  rw [map_mul, ← Complex.exp_conj]
  congr 1
  have hsplit : -((n : ℂ) * (starRingEnd ℂ (Lg (starRingEnd ℂ z))
      + (c : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)))
      = -((n : ℂ) * starRingEnd ℂ (Lg (starRingEnd ℂ z)))
        + ((-(n * c) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  congr 1
  simp

/-- **A branch of `\log g` of a reflective `g` reflects modulo `2πi`, and that is sharp.**
`e^{L(-z)} = g(-z) = \overline{g(\bar z)} = e^{\overline{L(\bar z)}}`, so the two differ by an
integer multiple of `2πi` — and no more can be said, because at a negative `g(0)` (the
paper's `Θ_* = π`) the two normalizing constants `\log g(0)` really do differ by `2πi`. -/
theorem exp_eq_of_reflective {L g : ℂ → ℂ}
    (hexp : ∀ᶠ z in 𝓝 (0 : ℂ), Complex.exp (L z) = g z) (hgr : EdgeReflective g) :
    ∀ᶠ z in 𝓝 (0 : ℂ), ∃ c : ℤ, L (-z)
      = starRingEnd ℂ (L (starRingEnd ℂ z)) + (c : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
  have hneg : Tendsto (fun z : ℂ => -z) (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by
    simpa using (continuous_neg (G := ℂ)).tendsto (0 : ℂ)
  have hconj : Tendsto (fun z : ℂ => starRingEnd ℂ z) (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by
    simpa using (Complex.continuous_conj).tendsto (0 : ℂ)
  filter_upwards [hneg.eventually hexp, hconj.eventually hexp] with z h1 h2
  have hkey : Complex.exp (L (-z)) = Complex.exp (starRingEnd ℂ (L (starRingEnd ℂ z))) := by
    rw [h1, hgr z, Complex.exp_conj, h2]
  rw [Complex.exp_eq_exp_iff_exists_int] at hkey
  obtain ⟨c, hc⟩ := hkey
  refine ⟨c, ?_⟩
  rw [hc]

end EdgeUniform

/-! ## Axiom footprint

The guards of `EdreiClass.AxiomCheck` for the declarations of this module. -/

/-- info: 'EdreiClass.EdgeUniform.exists_analyticAt_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EdgeUniform.exists_analyticAt_log

/-- info: 'EdreiClass.EdgeUniform.EdgeReflective.im_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EdgeUniform.EdgeReflective.im_zero

/-- info: 'EdreiClass.EdgeUniform.edgeProfileFn_reflective_of_periodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EdgeUniform.edgeProfileFn_reflective_of_periodic

end EdreiClass
