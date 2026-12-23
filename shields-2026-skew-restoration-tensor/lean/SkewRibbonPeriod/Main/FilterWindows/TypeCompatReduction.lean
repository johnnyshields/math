-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/FilterWindows/TypeCompatReduction.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/FilterWindows/TypeCompatReduction.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/FilterWindows/TypeCompatReduction.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.FilterWindows.PZero
import SkewRibbonPeriod.Response.ClockCommutators

/-!
# Mixed and ordinary comparisons do not occur

Formalizes `shields-2026-skew-ribbon-period.tex`, section "The complete scalar and its second
channel" (`sec:response`, `lem:sum-horizon`, `prop:clocks`, first paragraph of the proof).

A mixed chart of period `k` gives the Hall zero `δ_k s_F = 0` (`hall_zero_of_mixed`,
`hall_zero_of_mixed_larger`); an ordinary line chart gives a clocked zero `𝔇_k(β) s_F = 0`
(`ordinary_zero_of_line`, `ordinary_zero_at_p`).  The commutator `[δ_p, 𝔇_q(β)] = p δ_{p+q}`
(`commutator_hall_clock`) turns one of each into the Hall zero at the sum horizon
(`hall_sum_zero`).  What remains is the statement of `lem:boolean`, last sentence, that a Hall zero
and an ordinary zero cannot coexist on one deck: `HallOrdDeck` for the mixed larger chart (the
`q`-deck carries the ordinary zero `𝔇_q(β)` and the Hall zero at `p + q`), `HallOrdDeckRev` for the
mixed competing chart.  `typeCompat_of_deck` derives `TypeCompat` from the two.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor

/-- **The Hall zero at the sum horizon.**  `δ_p f = 0` and `𝔇_q(β) f = 0` give `δ_{p+q} f = 0`. -/
theorem hall_sum_zero {p q : ℕ} (hp : 0 < p) (hq : 0 < q) {β : ℚ} {f : Lambda}
    (hH : Response.hallDer p f = 0) (hO : Response.clockDer q β f = 0) :
    Response.hallDer (p + q) f = 0 := by
  have h := Response.commutator_hall_clock hp hq β
  have h1 : (⁅Response.hallDer p, Response.clockDer q β⁆ : Derivation ℚ Lambda Lambda) f = 0 := by
    rw [Derivation.commutator_apply, hO, hH]; simp
  rw [h, Derivation.smul_apply] at h1
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  exact (smul_eq_zero.mp h1).resolve_left hp'

/-- **A mixed larger chart supplies the Hall zero at `p`.** -/
theorem hall_zero_of_mixed_larger {n : ℕ} {F H : Diagram} {χ χ' : Chart}
    (c : Comparison n F H χ χ') (hm : χ.ω.case.IsMixed) :
    Response.hallDer c.p (cellProfile F).2.schur = 0 := by
  have hFc := connected_of_isChartOf c.minF.1 c.minF.2.1
  have hq : ((χ.ω.period.toNat : ℕ)) = c.p := rfl
  have h := SkewMarkedFactor.mixed_period_derivative_zero c.minF.1.2.2.2.readoutLegal hm
    c.minF.1.1 (k := 1) one_pos
  rw [one_mul, hq] at h
  rw [← cellSchur_of_isConnectedSkew hFc, chart_schur_of_isChartOf c.minF.2.1]
  exact h

/-- **`lem:boolean`, last sentence, for a mixed larger chart.**  On the `q`-deck of a comparison
with ordinary competing chart, the ordinary zero `𝔇_q(β) s_F = 0` and the Hall zero at the sum
horizon `p + q` (whose low cap and return data are those of `q`, `lem:sum-horizon`) cannot
coexist: the Hall high equation forces `e_R + e_L = 1`, and the ordinary one gives
`β (1 - e_R - e_L) = a + σ - τ > 0`. -/
def HallOrdDeck : Prop :=
  ∀ {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ') {A B g L r : ℕ}
    {σ τ : ℤ}, CapCtx c A B g L r σ τ → ¬ χ'.ω.case.IsMixed → ∀ β : ℚ,
    Response.clockDer c.q β (cellProfile F).2.schur = 0 →
    Response.hallDer (c.p + c.q) (cellProfile F).2.schur = 0 → False

/-- **The reverse ordered case** (`prop:clocks`: "interchange parents"): a mixed competing chart
and an ordinary larger chart.  The ordinary zero `𝔇_p(α) s_F = 0` and the Hall zeros at `q` and at
`q + p` cannot coexist. -/
def HallOrdDeckRev : Prop :=
  ∀ {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ') {A B g L r : ℕ}
    {σ τ : ℤ}, CapCtx c A B g L r σ τ → χ'.ω.case.IsMixed → ¬ χ.ω.case.IsMixed → ∀ α : ℚ,
    Response.clockDer c.p α (cellProfile F).2.schur = 0 →
    Response.hallDer c.q (cellProfile F).2.schur = 0 →
    Response.hallDer (c.q + c.p) (cellProfile F).2.schur = 0 → False

/-- **`TypeCompat` from the two deck exclusions.** -/
theorem typeCompat_of_deck (hA : HallOrdDeck) (hB : HallOrdDeckRev) : TypeCompat := by
  intro n F H χ χ' c A B g L r σ τ x
  constructor
  · intro hm'
    by_contra hχ
    obtain ⟨α, hα⟩ := ordinary_zero_at_p c hχ x.hDl
    have hH := hall_zero_of_mixed c hm'
    exact hB c x hm' hχ α hα hH (hall_sum_zero c.q_pos (by have := c.q_lt_p; omega) hH hα)
  · intro hm
    by_contra hχ'
    obtain ⟨β, hβ, -⟩ := ordinary_zero_of_line c hχ' x.hCl
    have hH := hall_zero_of_mixed_larger c hm
    exact hA c x hχ' β hβ (hall_sum_zero (by have := c.q_lt_p; omega) c.q_pos hH hβ)

end SkewRibbonPeriod
