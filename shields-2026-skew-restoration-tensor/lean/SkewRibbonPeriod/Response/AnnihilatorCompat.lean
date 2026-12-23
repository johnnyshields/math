-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Response/AnnihilatorCompat.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Response/AnnihilatorCompat.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Response/AnnihilatorCompat.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Response.ClockCommutators

/-!
# Compatibility of two annihilating clocks

Formalizes `shields-2026-skew-ribbon-period.tex`, section "The complete scalar and its second
channel" (`sec:response`, subsection "The sum horizon and clock rigidity"), the annihilator
consequences of the commutators used in the proof of `prop:clocks`.

If one function is annihilated by two clocked derivations (or by a Hall derivation and a clocked
one) it is annihilated by their commutator, which is the clocked relation at the sum index.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open SkewGluing

/-- Two ordinary annihilators `𝔇_p(α) f = 0`, `𝔇_q(β) f = 0` give
`(p - q) V_{p+q} f + (qβ - pα) δ_{p+q} f = 0`. -/
theorem annihilator_clock_clock {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (α β : ℚ) {f : Lambda}
    (hα : clockDer p α f = 0) (hβ : clockDer q β f = 0) :
    ((p : ℚ) - q) • weightDer (p + q) f + (q * β - p * α) • hallDer (p + q) f = 0 := by
  have h := commutator_clock_clock hp hq α β
  have := congrArg (fun D => D f) h
  simp only [Derivation.commutator_apply, hα, hβ, map_zero, sub_zero, Derivation.add_apply,
    Derivation.smul_apply] at this
  exact this.symm

/-- A Hall annihilator `δ_p f = 0` and an ordinary annihilator `𝔇_q(β) f = 0` give
`δ_{p+q} f = 0`. -/
theorem annihilator_hall_clock {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (β : ℚ) {f : Lambda}
    (hα : hallDer p f = 0) (hβ : clockDer q β f = 0) : hallDer (p + q) f = 0 := by
  have h := commutator_hall_clock hp hq β
  have := congrArg (fun D => D f) h
  simp only [Derivation.commutator_apply, hα, hβ, map_zero, sub_zero, Derivation.smul_apply] at this
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  exact (smul_eq_zero.mp this.symm).resolve_left hp'

end SkewRibbonPeriod.Response
