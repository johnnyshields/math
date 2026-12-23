-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/Filter/OrdinaryZero.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/Filter/OrdinaryZero.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/Filter/OrdinaryZero.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.ScalarPrivate
import SkewRibbonPeriod.Reduction.CoincidentClock
import SkewRibbonPeriod.Reduction.ZeroOffsetDescent

/-!
# The ordinary clocked zero of the competing chart

Formalizes `shields-2026-skew-ribbon-period.tex`, section "The complete scalar and its second
channel" (`sec:response`, after `eq:whole-observers`): "an original ordinary chart supplies
`O_λ = 0` at its own fixed signed clock", with the line-chart clock
`λ = ε q (J - 1) + θ`.

`ordinary_zero_of_line` gives, for an ordinary competing chart whose outer is a line with `J`
cells, a clocked zero `𝔇_q(λ) s_F = 0` on the source's Jacobi--Trudi determinant at one of the two
clocks `±q (J - 1) + θ`, `θ` the read-outer offset.  That this clock equals `a + σ - τ` is the
content of `prop:clocks` and is not asserted here.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor

/-- **The ordinary clocked zero of a line competing chart.** -/
theorem ordinary_zero_of_line {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ')
    (hm : ¬ χ'.ω.case.IsMixed) (hl : IsLine χ'.D) :
    ∃ lam : ℚ, Response.clockDer c.q lam (cellProfile F).2.schur = 0 ∧
      (lam = (c.q : ℚ) * ((χ'.D.card : ℚ) - 1) + ((readoutOffset χ'.ω : ℤ) : ℚ) ∨
        lam = -((c.q : ℚ) * ((χ'.D.card : ℚ) - 1)) + ((readoutOffset χ'.ω : ℤ) : ℚ)) := by
  have hFc := connected_of_isChartOf c.minF.1 c.minF.2.1
  have hp := c.minH.1
  have hDc : IsConnectedSkew χ'.D := hp.1
  have hleg := hp.2.2.2
  have hJ : 1 ≤ χ'.D.card := Finset.card_pos.mpr hDc.2.1
  have hq : ((χ'.ω.period.toNat : ℕ)) = c.q := rfl
  obtain ⟨c1, c2⟩ := line_chart_clock hleg hm hDc hJ
  have hs : cellProfile F |>.2.schur = cellSchur (χ'.ω.compose χ'.D) := by
    rw [← cellSchur_of_isConnectedSkew hFc, c.schur, chart_schur_of_isChartOf c.minH.2.1]
  have hout : readoutOuter χ'.ω χ'.D = hPos χ'.D.card ∨
      readoutOuter χ'.ω χ'.D = schurInvolution (hPos χ'.D.card) := by
    unfold readoutOuter
    rcases cellSchur_line hDc hl with e | e
    · by_cases hb : χ'.ω.case = .b
      · rw [if_pos hb, e]; exact Or.inr rfl
      · rw [if_neg hb, e]; exact Or.inl rfl
    · by_cases hb : χ'.ω.case = .b
      · rw [if_pos hb, e, schurInvolution_involutive]; exact Or.inl rfl
      · rw [if_neg hb, e]; exact Or.inr rfl
  have hper : (χ'.ω.period : ℚ) = (c.q : ℚ) := by
    have h0 := c.minH.1.2.2.2.period_pos
    have : (χ'.ω.period) = ((c.q : ℕ) : ℤ) := by
      change χ'.ω.period = ((χ'.ω.period.toNat : ℕ) : ℤ)
      exact (Int.toNat_of_nonneg (by omega)).symm
    rw [this]; simp
  rw [hs]
  rcases hout with e | e
  · refine ⟨_, ?_, Or.inl rfl⟩
    have := c1 e
    rw [hper, hq] at this
    exact this
  · refine ⟨_, ?_, Or.inr rfl⟩
    have := c2 e
    rw [hper, hq] at this
    exact this

end SkewRibbonPeriod
