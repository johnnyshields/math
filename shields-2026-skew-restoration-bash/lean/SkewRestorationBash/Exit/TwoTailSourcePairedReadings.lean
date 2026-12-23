/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SourcePairedReadings
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSector
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSourceBits
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailCalibration
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailReferenceProducts
import SkewRestorationBash.Exit.TwoTailRibbonOrdinaryAsymPaired
import SkewRestorationBash.OrdinaryTailCutoff

/-!
TODO-COPIED: mechanical TwoTail copy of `Exit/SourcePairedReadings.lean` in the nonspanning-zero two-tail sector
(phases `(s,t)` with `s < w`, `0 < t`, bundled as `TwoTailSector`); declarations are renamed with a
`tt_` prefix.
-/

/-!
# The paired native readings of the source

The source is its own mate: its two caps carry the calibration `(W, s₀, w)` of the mark, whose zero
board loses the initial column and so does not span.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- **The paired native readings of the source from its cap flags.** -/
theorem tt_source_paired_readings {χ : Chart} {N : ℕ} {s₀ t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hph : χ.ω.IsPhases s₀ t) (hTT : TwoTailSector χ.ω s₀ t)
    (hshort : s₀ < χ.ω.widthZ)
    (hNF : span (χ.ω.compose χ.D) = N + 1)
    (α : markedCapLowerField χ.ω.width)
    (hα : noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile χ.ω.W).2)
    (hc₀ : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
    (hc₁ : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1)) :
    ∃ Ra Rb : OrdinaryBalancedReading (rawBeforePole χ.ω.width) (ordinaryBalancedRaw χ.ω.width α),
      (Rb.s.val : ℤ) = (χ.ω.width : ℤ) - t ∧ Ra.left = Rb.center ∧ Rb.left = Ra.center ∧
      (∀ n ≤ χ.ω.width, PowerSeries.coeff n (Ra.slope * Rb.slope) = 0) ∧
      (∀ n ≤ χ.ω.width, PowerSeries.coeff n (Rb.slope * Ra.slope) = 0) ∧
      ordinaryCapTurn Rb.live.physicalInverse = Ra.live.physicalInverse ∧
      ordinaryCapTurn Rb.zero.physicalInverse = Ra.zero.physicalInverse ∧
      ordinaryCapTurn Ra.live.physicalInverse = Rb.live.physicalInverse ∧
      ordinaryCapTurn Ra.zero.physicalInverse = Rb.zero.physicalInverse ∧
      Ra.center = ordinaryMappedCapCenter (χ.ω.compose χ.D) χ.ω.width α ∧
      Ra.slope = ordinaryMappedCapSlope (χ.ω.compose χ.D) χ.ω.width ∧
      Rb.center = ordinaryMappedCapCenter (rotate (χ.ω.compose χ.D)) χ.ω.width α ∧
      Rb.slope = ordinaryMappedCapSlope (rotate (χ.ω.compose χ.D)) χ.ω.width := by
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hp : 2 ≤ χ.ω.period := by
    rw [← hω.1.period_toNat_cast]
    exact_mod_cast hχ.1.two_le_period
  have hD : IsConnectedSkew χ.D := hχ.1.1
  have hWc : IsConnectedSkew χ.ω.W := hω.nonemptyMark.2.1
  have hw : 0 < χ.ω.width := by
    have h : (1 : ℤ) ≤ (χ.ω.width : ℤ) := hω.width_pos
    omega
  obtain ⟨a, b₀, ha, hbv, h₀, h₁, -, -⟩ := two_tail_source_cap_flags hω hHH hp hD hph hTT.2.1 hNF
    (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hc₀)
    (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hc₁)
  have hn : ¬ OrdinaryZeroSpans χ.ω.W (a.val : ℤ) ((χ.ω.width : ℤ) - b₀.val) := by
    have e : (χ.ω.width : ℤ) - b₀.val = t := by omega
    rw [ha, e]; exact hTT.2.2
  obtain ⟨Ra, Rb, h⟩ := tt_paired_readings_exist (F := χ.ω.compose χ.D) (H := χ.ω.compose χ.D)
    (U := χ.ω.W) (χ := χ) (s := s₀) hχ hW hHH hI (isConnectedSkew_of_isSourceMinimal hχ) rfl hph hTT
    hshort rfl hWc rfl hw (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hc₀)
    (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hc₁) hc₀ hc₁ a b₀ h₀ h₁
    hn α hα
  obtain ⟨-, hb, h2⟩ := h
  exact ⟨Ra, Rb, by rw [hb]; exact_mod_cast (by omega : (b₀.val : ℤ) = (χ.ω.width : ℤ) - t), h2⟩

end SkewRestorationBash
