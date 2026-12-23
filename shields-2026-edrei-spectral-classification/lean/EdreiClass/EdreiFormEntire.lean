/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import EdreiClass.EdreiRepresentation

/-!
# The Padé limit is entire, and so is anything the approximants converge to

`tendsto_padeApprox` sends the approximants, under property (P) alone and with no hypothesis on
the symbol's generating function, to

  `e^{γz} ∏ⱼ (1 + β'ⱼ z)`,

written here as `padeApproxLimit`.  It is entire by construction: an exponential times a
convergent product whose multipliers are nonnegative (`recipMultiplier_nonneg`) and summable
(`summable_recipMultiplier`).  That is `differentiable_padeApproxLimit`, a structural fact about
the limit carrying no hypothesis on the symbol beyond property (P).

The consequence is `differentiable_of_tendsto_padeApprox`: any `f` the approximants converge to
pointwise is entire.  Entirety is therefore a *necessary* condition on any statement concluding
that the approximants converge to the generating function, rather than a narrowing of one.
Property (P) does not supply it — a symbol carrying a pole can satisfy property (P) — so the
hypothesis has to be carried explicitly.

This is the general Edrei form `edreiForm γ α β` of `SchoenbergSumBound` specialized to the case
with no poles; the two are kept apart because that one is meromorphic and this one is not.

Sorry-free.
-/

open Filter
open scoped Topology

namespace EdreiClass

variable {a : ℕ → ℝ}

/-- The Edrei form the approximants converge to: the exponential left over after the multipliers
are subtracted, times the multiplier product. -/
noncomputable def padeApproxLimit (a : ℕ → ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((recipExpParam a : ℂ) * z) * multiplierProd (recipMultiplier a) z

theorem tendsto_padeApproxLimit (h : HasPropertyP a) (z : ℂ) :
    Tendsto (fun n => padeApprox a n z) atTop (𝓝 (padeApproxLimit a z)) :=
  tendsto_padeApprox h z

/-- **The Edrei form is entire.**  The multipliers are nonnegative and summable, so the partial
products converge locally uniformly and the limit inherits differentiability. -/
theorem differentiable_padeApproxLimit (h : HasPropertyP a) :
    Differentiable ℂ (padeApproxLimit a) :=
  (isNegRayLimit_exp_mul_multiplierProd (recipExpParam_nonneg h) (recipMultiplier_nonneg h)
    (summable_recipMultiplier h)).differentiable

/-- Pointwise convergence pins the limit to the Edrei form, by uniqueness of limits. -/
theorem eq_padeApproxLimit_of_tendsto_padeApprox (h : HasPropertyP a) {f : ℂ → ℂ}
    (hconv : ∀ z, Tendsto (fun n => padeApprox a n z) atTop (𝓝 (f z))) :
    f = padeApproxLimit a :=
  funext fun z => tendsto_nhds_unique (hconv z) (tendsto_padeApproxLimit h z)

/-- **Anything the approximants converge to pointwise is entire.** -/
theorem differentiable_of_tendsto_padeApprox (h : HasPropertyP a) {f : ℂ → ℂ}
    (hconv : ∀ z, Tendsto (fun n => padeApprox a n z) atTop (𝓝 (f z))) :
    Differentiable ℂ f := by
  rw [eq_padeApproxLimit_of_tendsto_padeApprox h hconv]
  exact differentiable_padeApproxLimit h

/-- **The contrapositive.**  A generating function that is not entire is not a pointwise limit of
the approximants, whatever the symbol's total positivity. -/
theorem not_tendsto_padeApprox_of_not_differentiable (h : HasPropertyP a) {f : ℂ → ℂ}
    (hf : ¬ Differentiable ℂ f) :
    ¬ ∀ z, Tendsto (fun n => padeApprox a n z) atTop (𝓝 (f z)) :=
  fun hconv => hf (differentiable_of_tendsto_padeApprox h hconv)

end EdreiClass

/-! ### Axiom footprint -/

section AxiomCheck

/-- info: 'EdreiClass.differentiable_padeApproxLimit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EdreiClass.differentiable_padeApproxLimit

/-- info: 'EdreiClass.differentiable_of_tendsto_padeApprox' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EdreiClass.differentiable_of_tendsto_padeApprox

end AxiomCheck
