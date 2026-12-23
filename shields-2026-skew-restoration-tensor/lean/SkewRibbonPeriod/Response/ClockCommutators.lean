-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Response/ClockCommutators.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Response/ClockCommutators.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Response/ClockCommutators.lean (dependency closure of the cell admission)
import Mathlib.RingTheory.Derivation.Lie
import SkewRibbonPeriod.Response.ShiftedGradient

/-!
# Commutators of the clocked derivations

Formalizes `shields-2026-skew-ribbon-period.tex`, section "The complete scalar and its second
channel" (`sec:response`, subsection "The sum horizon and clock rigidity", before
`prop:clocks`), together with the line-chart clock computation after `eq:whole-observers`.

For `0 < p, q` the derivations `δ_p`, `𝔇_p(α) = V_p - α δ_p`, `𝔇_q(β)` satisfy
`[𝔇_p(α), 𝔇_q(β)] = (p-q) V_{p+q} + (qβ - pα) δ_{p+q}` and `[δ_p, 𝔇_q(β)] = p δ_{p+q}`, checked on
every generator `h_j` including the equality case `j = p+q` that produces `h₀`.  The line-chart
clock identities `V₁ h_J = (J-1) h_{J-1}`, `δ₁ h_J = h_{J-1}` are the case `q = 1`.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open MvPolynomial SkewGluing

theorem derivation_ext_hh {D₁ D₂ : Derivation ℚ Lambda Lambda}
    (h : ∀ n : ℤ, D₁ (hh n) = D₂ (hh n)) : D₁ = D₂ :=
  MvPolynomial.derivation_ext fun i => by rw [← hh_pnat]; exact h _

theorem intCast_mul_eq_smul (z : ℤ) (x : Lambda) : ((z : ℤ) : Lambda) * x = (z : ℚ) • x := by
  rw [Algebra.smul_def, map_intCast]

theorem weightDer_hh_smul {q : ℕ} (hq : 0 < q) (n : ℤ) :
    weightDer q (hh n) = ((n : ℚ) - q) • hh (n - q) := by
  rw [weightDer_hh hq, intCast_mul_eq_smul, Int.cast_sub, Int.cast_natCast]

theorem clockDer_hh {q : ℕ} (hq : 0 < q) (lam : ℚ) (n : ℤ) :
    clockDer q lam (hh n) = ((n : ℚ) - q - lam) • hh (n - q) := by
  simp only [clockDer, Derivation.sub_apply, Derivation.smul_apply]
  rw [weightDer_hh_smul hq, hallDer_hh hq, ← sub_smul]

/-- The clocked derivation maps `h_J` to a multiple of `h_{J-q}`; for the line charts, `q = 1`,
`V₁ h_J = (J-1) h_{J-1}` and `δ₁ h_J = h_{J-1}`. -/
theorem weightDer_one_hh (J : ℤ) : weightDer 1 (hh J) = ((J : ℚ) - 1) • hh (J - 1) := by
  simpa using weightDer_hh_smul (q := 1) one_pos J

theorem hallDer_one_hh (J : ℤ) : hallDer 1 (hh J) = hh (J - 1) := by
  simpa using hallDer_hh (q := 1) one_pos J

/-- `[δ_p, 𝔇_q(β)] = p δ_{p+q}`. -/
theorem commutator_hall_clock {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (β : ℚ) :
    ⁅hallDer p, clockDer q β⁆ = (p : ℚ) • hallDer (p + q) := by
  refine derivation_ext_hh fun n => ?_
  rw [Derivation.commutator_apply, clockDer_hh hq, Derivation.map_smul, hallDer_hh hp,
    hallDer_hh hp, clockDer_hh hq, Derivation.smul_apply, hallDer_hh (by omega)]
  have e1 : n - p - q = n - ((p + q : ℕ) : ℤ) := by push_cast; ring
  have e2 : n - q - p = n - ((p + q : ℕ) : ℤ) := by push_cast; ring
  rw [e1, e2, ← sub_smul]
  congr 1
  push_cast
  ring

/-- `[𝔇_p(α), 𝔇_q(β)] = (p-q) V_{p+q} + (qβ - pα) δ_{p+q}`. -/
theorem commutator_clock_clock {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (α β : ℚ) :
    ⁅clockDer p α, clockDer q β⁆
      = ((p : ℚ) - q) • weightDer (p + q) + (q * β - p * α) • hallDer (p + q) := by
  refine derivation_ext_hh fun n => ?_
  rw [Derivation.commutator_apply, clockDer_hh hq, Derivation.map_smul, clockDer_hh hp,
    clockDer_hh hp, Derivation.map_smul, clockDer_hh hq, Derivation.add_apply,
    Derivation.smul_apply, Derivation.smul_apply,
    weightDer_hh_smul (by omega), hallDer_hh (by omega), smul_smul, smul_smul, smul_smul]
  have e1 : n - p - q = n - ((p + q : ℕ) : ℤ) := by push_cast; ring
  have e2 : n - q - p = n - ((p + q : ℕ) : ℤ) := by push_cast; ring
  rw [e1, e2, ← sub_smul, ← add_smul]
  congr 1
  push_cast
  ring

end SkewRibbonPeriod.Response
