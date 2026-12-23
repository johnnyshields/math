/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Statement
import SkewRestorationBash.ElementaryExits
import SkewRestorationBash.SingleAnchor
import SkewRestorationBash.SingleAnchorWordHandoff
import SkewRestorationBash.SingleAnchorExteriorSquare

/-!
# The one-noncell source-interior exit

A source-minimal chart whose outer has connected southeast interior of at least two cells.
A line mark is settled by the elementary line exit.  For every other mark the actual
positioned anchor, its lower chart and both margins come from
`exists_single_anchor_exteriors`; the chart on the specified mate then follows from the word
handoff once the two exterior words are returned.  That return, for arbitrary margins, is the
single named hypothesis `SingleAnchorExteriorReturn`.  When each margin is one period the
hypothesis is not needed.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction

/-- The balanced self-turn configuration, settled by the balanced square: equal margins, a
source equal to its own half-turn up to translation, and the source mark carried unrotated. -/
def SingleSelfTurnBalanced (F : Diagram) (χ : Chart) (ω : MarkedInner) (j k : ℕ) : Prop :=
  (∃ v, rotate F = translate v F) ∧ ω = χ.ω ∧ j = k

/-- The exterior word return of `rs:single-result` for a source with one noncell interior
component, restricted to the margin pairs `(span B, j, k)` satisfying `case`: the native fixed
words of the specified mate agree with those of the carried mark outside the closed anchor
window, for the two positioned margins `j` and `k` periods.  The balanced self-turn
configuration is excluded; it has its own proof. -/
def SingleAnchorExteriorReturnOn (n : ℕ) (case : ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ (F H Y B : Diagram) (χ : Chart) (ω : MarkedInner), JointPackage n →
    χ.IsSourceMinimal F → ¬ LineInner χ.ω → IsConnectedSkew H → cellSchur F = cellSchur H →
    F.card = n + 1 → IsConnectedSkew (SkewRibbonPeriod.interior χ.D) →
    2 ≤ (SkewRibbonPeriod.interior χ.D).card →
    Y ∈ edgeComponents (SkewRibbonPeriod.interior H) → IsConnectedSkew B →
    (ω = χ.ω ∨ ω = χ.ω.rotate) → ω.IsLegal → 2 ≤ ω.period →
    ∀ {s t : ℤ}, ω.HasPhases s t → (∃ v, Y = translate v (ω.compose B)) →
    span B = span (SkewRibbonPeriod.interior χ.D) →
    ∀ {j k : ℕ}, 1 ≤ j → 1 ≤ k → (span χ.D : ℤ) = j + span B + k →
    ¬ SingleSelfTurnBalanced F χ ω j k → case (span B) j k →
    minContent Y = minContent H + (j : ℤ) * ω.period →
    (span H : ℤ) = (↑(j + span B + k) : ℤ) * ω.period + ω.widthZ →
    SingleAnchorExteriorWords ω H (j + span B + k) s t
      ((j : ℤ) * ω.period) ((j : ℤ) * ω.period + span Y)

/-- The shorter margin does not pass the owner span: `min j k ≤ t`, where `t` is the span of the
connected interior component. -/
def SingleReturnWithinOwner (n : ℕ) : Prop :=
  SingleAnchorExteriorReturnOn n fun t j k => min j k ≤ t

/-- The shorter margin is exactly one period past the owner span: `min j k = t + 1`. -/
def SingleReturnAtTerminal (n : ℕ) : Prop :=
  SingleAnchorExteriorReturnOn n fun t j k => min j k = t + 1

/-- The shorter margin is at least two periods past the owner span: `t + 2 ≤ min j k`. -/
def SingleReturnBeyondOwner (n : ℕ) : Prop :=
  SingleAnchorExteriorReturnOn n fun t j k => t + 2 ≤ min j k

private theorem two_le_period_of_proper {χ : Chart} (hχ : χ.IsProperLegal) : 2 ≤ χ.ω.period := by
  have hnat : (2 : ℤ) ≤ (χ.period.toNat : ℤ) := by exact_mod_cast hχ.two_le_period
  rw [hχ.period_toNat] at hnat
  exact hnat

/-- The line-mark part of the one-noncell exit is unconditional. -/
theorem single_exit_of_lineInner {F H : Diagram} {χ : Chart} (hχ : χ.IsSourceMinimal F)
    (hline : LineInner χ.ω) (hH : IsConnectedSkew H) (hs : cellSchur F = cellSchur H) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H := by
  have hF : χ.IsChartOf F := by
    obtain ⟨u, hu⟩ := hχ.2.1
    exact ⟨u, hu⟩
  obtain ⟨ψ, hp, hc, _⟩ := exists_strict_chart_of_line_inner_mate hχ.1 hF hline hH.1 hs
  exact ⟨ψ, hp, hc⟩

/-- With one period at each end the one-noncell exit needs no further input. -/
theorem single_exit_of_two_periods {n : ℕ} (hJ : JointPackage n) {F H : Diagram} {χ : Chart}
    (hχ : χ.IsSourceMinimal F) (hH : IsConnectedSkew H) (hs : cellSchur F = cellSchur H)
    (hn : F.card = n + 1) (hT : IsConnectedSkew (SkewRibbonPeriod.interior χ.D))
    (hT₂ : 2 ≤ (SkewRibbonPeriod.interior χ.D).card)
    (hM : span χ.D = span (SkewRibbonPeriod.interior χ.D) + 2) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H := by
  by_cases hline : LineInner χ.ω
  · exact single_exit_of_lineInner hχ hline hH hs
  · obtain ⟨ψ, hp, hc, _⟩ :=
      exists_strict_single_anchor_chart_two_periods hJ hχ hline hH hs hn hT hT₂ hM
    exact ⟨ψ, hp, hc⟩

/-- The one-noncell exit at area `n + 1`, from the joint package at `n` and the three exterior
word returns, split by the shorter margin against the owner span.  Line marks and the balanced
self-turn configuration are proved. -/
theorem topologyChartExitAt_singleNoncell {n : ℕ} (hJ : JointPackage n)
    (hWithin : SingleReturnWithinOwner n) (hTerm : SingleReturnAtTerminal n)
    (hBeyond : SingleReturnBeyondOwner n) : TopologyChartExitAt (n + 1) .singleNoncell := by
  intro F H χ hχ hH hs hn hk
  obtain ⟨hT, hT₂⟩ := hk
  by_cases hline : LineInner χ.ω
  · exact single_exit_of_lineInner hχ hline hH hs
  have h := exists_single_anchor_exteriors hJ hχ hline hH hs hn hT hT₂
  dsimp only at h
  obtain ⟨Y, hY, hwhole, hYspan, hmar, ψ, hψp, hψY, hψω, hψspan, -, -⟩ := h
  have hpp := two_le_period_of_proper hχ.1
  have hωl := hχ.1.2.2.2
  have hψpp : ψ.ω.period = χ.ω.period := by
    rcases hψω with h | h
    · rw [h]
    · rw [h, MarkedInner.period_rotate]
  have hψw : ψ.ω.widthZ = χ.ω.widthZ := by
    rcases hψω with h | h
    · rw [h]
    · rw [h]
      simp only [MarkedInner.widthZ, MarkedInner.width_rotate]
  have hωψ := hψp.2.2.2
  have hpψ : 2 ≤ ψ.ω.period := two_le_period_of_proper hψp
  obtain ⟨s, t, hph⟩ := hωψ.exists_hasPhases
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : ℤ,
      j₀ = minContent (SkewRibbonPeriod.interior χ.D) - minContent χ.D := ⟨_, rfl⟩
  rw [← hj₀] at hmar
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℤ,
      k₀ = (span χ.D : ℤ) - j₀ - (span (SkewRibbonPeriod.interior χ.D) : ℤ) := ⟨_, rfl⟩
  rw [← hk₀] at hmar
  have hjk : ∃ j k : ℕ, 1 ≤ j ∧ 1 ≤ k ∧
      minContent Y - minContent H = (j : ℤ) * χ.ω.period ∧
      (span H : ℤ) - (minContent Y - minContent H) - span Y = (k : ℤ) * χ.ω.period ∧
      ((j₀ = j ∧ k₀ = k) ∨ (j₀ = k ∧ k₀ = j)) := by
    obtain ⟨hc, hpa, hpb⟩ := hmar
    have hpos : 0 < χ.ω.period := hωl.period_pos
    have key : ∀ x y : ℤ, χ.ω.period ≤ x * χ.ω.period → χ.ω.period ≤ y * χ.ω.period →
        ∃ j k : ℕ, 1 ≤ j ∧ 1 ≤ k ∧ (j : ℤ) = x ∧ (k : ℤ) = y := by
      intro x y hx hy
      have hx1 : 1 ≤ x := by
        by_contra h
        push Not at h
        nlinarith
      have hy1 : 1 ≤ y := by
        by_contra h
        push Not at h
        nlinarith
      exact ⟨x.toNat, y.toNat, by omega, by omega, by omega, by omega⟩
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨j, k, hj, hk, hjx, hky⟩ := key _ _ (h1 ▸ hpa) (h2 ▸ hpb)
      exact ⟨j, k, hj, hk, by rw [h1, hjx], by rw [h2, hky], Or.inl ⟨hjx.symm, hky.symm⟩⟩
    · obtain ⟨j, k, hj, hk, hjx, hky⟩ := key _ _ (h2 ▸ hpb) (h1 ▸ hpa)
      exact ⟨k, j, hk, hj, by rw [h1, hky], by rw [h2, hjx], Or.inr ⟨hjx.symm, hky.symm⟩⟩
  obtain ⟨j, k, hj, hk, hpos, hmarg, hjk₂⟩ := hjk
  have hDsum : (span χ.D : ℤ) = j + span ψ.D + k := by
    rw [hψspan]
    rcases hjk₂ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · omega
    · omega
  have hB : IsConnectedSkew ψ.D := hψp.1
  have hchart : ∃ v, Y = translate v (ψ.ω.compose ψ.D) := by
    obtain ⟨v, hv⟩ := hψY
    exact ⟨v, hv⟩
  have hpos' : minContent Y = minContent H + (j : ℤ) * ψ.ω.period := by
    rw [hψpp, ← hpos]; ring
  have hspan : (span H : ℤ) = (↑(j + span ψ.D + k) : ℤ) * ψ.ω.period + ψ.ω.widthZ := by
    rw [hψpp, hψw, hψspan]
    push_cast
    linear_combination hmarg + hpos + hYspan
  by_cases hsb : SingleSelfTurnBalanced F χ ψ.ω j k
  · obtain ⟨hTurn, hωeq, hjeq⟩ := hsb
    have hF := isConnectedSkew_of_isSourceMinimal hχ
    have hFchart : χ.IsChartOf F := by
      obtain ⟨u, hu⟩ := hχ.2.1
      exact ⟨u, hu⟩
    obtain ⟨Y₀, hY₀, -, -, hpos₀⟩ :=
      single_anchor_placement hχ.1 hFchart hpp hT hT₂ hF rfl
    rw [← hj₀, ← hk₀] at hpos₀
    have hpos₀' : minContent Y₀ = minContent F + (j : ℤ) * χ.ω.period := by
      subst hjeq
      have : minContent Y₀ - minContent F = (j : ℤ) * χ.ω.period := by
        rcases hjk₂ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hpos₀ with h | h <;>
          first | (rw [h, h1]) | (rw [h, h2])
      omega
    have hsrc : ∃ v, F = translate v (χ.ω.compose χ.D) := by
      obtain ⟨v, hv⟩ := hχ.2.1
      exact ⟨v, hv⟩
    rw [hωeq] at hph hchart
    have hAspan : span χ.D = j + span ψ.D + j := by
      subst hjeq
      omega
    have hpos'' : minContent Y = minContent H + (j : ℤ) * χ.ω.period := by
      rw [hωeq] at hpos'
      exact hpos'
    obtain ⟨ψ', -, -, hp', hc', -⟩ := single_anchor_balanced_chart_of_self_turn_source hJ hχ hs hn hH
      hωl hpp hph hχ.1.1 hsrc hY₀ hY hB hchart hj hAspan hpos₀' hpos'' hTurn
    exact ⟨ψ', hp', hc'⟩
  · have hcase : min j k ≤ span ψ.D ∨ min j k = span ψ.D + 1 ∨ span ψ.D + 2 ≤ min j k := by omega
    have hExt : SingleAnchorExteriorWords ψ.ω H (j + span ψ.D + k) s t
        ((j : ℤ) * ψ.ω.period) ((j : ℤ) * ψ.ω.period + span Y) := by
      rcases hcase with h | h | h
      · exact hWithin F H Y ψ.D χ ψ.ω hJ hχ hline hH hs hn hT hT₂ hY hB hψω hωψ hpψ hph hchart
          hψspan hj hk hDsum hsb h hpos' hspan
      · exact hTerm F H Y ψ.D χ ψ.ω hJ hχ hline hH hs hn hT hT₂ hY hB hψω hωψ hpψ hph hchart
          hψspan hj hk hDsum hsb h hpos' hspan
      · exact hBeyond F H Y ψ.D χ ψ.ω hJ hχ hline hH hs hn hT hT₂ hY hB hψω hωψ hpψ hph hchart
          hψspan hj hk hDsum hsb h hpos' hspan
    obtain ⟨ψ', -, -, hp', hc', -⟩ :=
      single_anchor_chart_of_returned_exteriors hJ hχ hs hn hH hωψ hpψ hph
        hY hB hchart hj hk hpos' hspan hExt
    exact ⟨ψ', hp', hc'⟩

end SkewRestorationBash
