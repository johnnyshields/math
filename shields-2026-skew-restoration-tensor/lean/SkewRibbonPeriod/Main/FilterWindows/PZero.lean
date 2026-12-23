-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/FilterWindows/PZero.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/FilterWindows/PZero.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/FilterWindows/PZero.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.Filter.OrdinaryZero
import SkewRibbonPeriod.Main.FilterWindows.ClockProps
import SkewRibbonPeriod.Main.FilterWindows.OrdinaryBranch

/-!
# The ordinary zero of the larger chart

Formalizes `shields-2026-skew-ribbon-period.tex`, section "The complete scalar and its second
channel" (`sec:response`, `prop:clocks`, `eq:whole-observers`).

When the larger chart is ordinary with a line outer, the source `F` carries a clocked zero at the
larger period `p = A g` (`ordinary_zero_at_p`), and then so does its antitranspose, at the opposite
clock (`zero_at_p_anti`).  Together with the zero at `q` this supplies the two clocks of the sum
horizon (`source_sum_zero`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor

/-- **The ordinary clocked zero of a line source chart.** -/
theorem ordinary_zero_at_p {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ')
    (hm : ¬ χ.ω.case.IsMixed) (hl : IsLine χ.D) :
    ∃ lam : ℚ, Response.clockDer c.p lam (cellProfile F).2.schur = 0 := by
  have hFc := connected_of_isChartOf c.minF.1 c.minF.2.1
  have hp := c.minF.1
  have hDc : IsConnectedSkew χ.D := hp.1
  have hleg := hp.2.2.2
  have hJ : 1 ≤ χ.D.card := Finset.card_pos.mpr hDc.2.1
  have hq : ((χ.ω.period.toNat : ℕ)) = c.p := rfl
  obtain ⟨c1, c2⟩ := line_chart_clock hleg hm hDc hJ
  have hs : cellProfile F |>.2.schur = cellSchur (χ.ω.compose χ.D) := by
    rw [← cellSchur_of_isConnectedSkew hFc, chart_schur_of_isChartOf c.minF.2.1]
  have hout : readoutOuter χ.ω χ.D = hPos χ.D.card ∨
      readoutOuter χ.ω χ.D = schurInvolution (hPos χ.D.card) := by
    unfold readoutOuter
    rcases cellSchur_line hDc hl with e | e
    · by_cases hb : χ.ω.case = .b
      · rw [if_pos hb, e]; exact Or.inr rfl
      · rw [if_neg hb, e]; exact Or.inl rfl
    · by_cases hb : χ.ω.case = .b
      · rw [if_pos hb, e, schurInvolution_involutive]; exact Or.inl rfl
      · rw [if_neg hb, e]; exact Or.inr rfl
  have hper : (χ.ω.period : ℚ) = (c.p : ℚ) := by
    have h0 := c.minF.1.2.2.2.period_pos
    have : (χ.ω.period) = ((c.p : ℕ) : ℤ) := by
      change χ.ω.period = ((χ.ω.period.toNat : ℕ) : ℤ)
      exact (Int.toNat_of_nonneg (by omega)).symm
    rw [this]; simp
  rw [hs]
  rcases hout with e | e
  · refine ⟨(c.p : ℚ) * ((χ.D.card : ℚ) - 1) + ((readoutOffset χ.ω : ℤ) : ℚ), ?_⟩
    have := c1 e
    rw [hper, hq] at this
    exact this
  · refine ⟨-((c.p : ℚ) * ((χ.D.card : ℚ) - 1)) + ((readoutOffset χ.ω : ℤ) : ℚ), ?_⟩
    have := c2 e
    rw [hper, hq] at this
    exact this

/-- **A zero of `F` at `p` gives a zero of `AT F` at `p`.** -/
theorem zero_at_p_anti {p : ℕ} (hp : 0 < p) {F : Diagram} (hFc : IsConnectedSkew F) {lam : ℚ}
    (h : Response.clockDer p lam (cellProfile F).2.schur = 0) :
    ∃ lam' : ℚ, Response.clockDer p lam' (cellProfile (antitranspose F)).2.schur = 0 := by
  refine ⟨-lam, ?_⟩
  rw [← cellSchur_of_isConnectedSkew (isConnectedSkew_antitranspose hFc), cellSchur_antitranspose,
    clockDer_schurInvolution hp, cellSchur_of_isConnectedSkew hFc, neg_neg, h]
  simp

/-- **The zero at `p` of `S ∈ {F, AT F}`** for an ordinary comparison whose larger chart is
ordinary. -/
theorem zero_at_p_source {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ')
    (hm : ¬ χ.ω.case.IsMixed) (hl : IsLine χ.D) (S : Diagram)
    (hS : S = F ∨ S = antitranspose F) :
    ∃ alp : ℚ, Response.clockDer c.p alp (cellProfile S).2.schur = 0 := by
  obtain ⟨lam, h⟩ := ordinary_zero_at_p c hm hl
  rcases hS with rfl | rfl
  · exact ⟨lam, h⟩
  · have hp : 0 < c.p := by
      have h0 := c.minF.1.2.2.2.period_pos
      change 0 < χ.ω.period.toNat
      omega
    exact zero_at_p_anti hp (connected_of_isChartOf c.minF.1 c.minF.2.1) h

end SkewRibbonPeriod
