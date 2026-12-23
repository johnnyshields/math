/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.ReadingsCap
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSector
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSourceBits
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailCalibration
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailReferenceProducts
import SkewRestorationBash.Exit.TwoTailBothLiveMate
import SkewRestorationBash.Exit.TwoTailPairedReadingsCap
import SkewRestorationBash.Exit.TwoTailMateSectorReadings
import SkewRestorationBash.Exit.TwoTailSourcePairedReadings

/-!
TODO-COPIED: mechanical TwoTail copy of `Exit/ReadingsCap.lean` in the nonspanning-zero two-tail sector
(phases `(s,t)` with `s < w`, `0 < t`, bundled as `TwoTailSector`); declarations are renamed with a
`tt_` prefix.
-/

/-!
# The readings of the mate and of the source, with the cap board and gauge named

The same statements as `tt_mate_sector_readings` and `tt_source_paired_readings`, with the further
conclusion that each reading's cap board is the physical board of the actual cap of the cut and
its gauge is the marked cap unit.  The proofs are copies that call the versions of
`PairedReadingsCap`.
-/

-- TODO-COPIED: the proofs of `tt_mate_sector_readings` and `tt_source_paired_readings`.

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction
open SkewCofactorIndependence (BetaDiagram)
open SkewCoframeRigidity.Coframe (CohField rowSet colSet)

/-- **The calibration of the mate at a pin live in both source readings, and its two sectors.** -/
theorem tt_mate_sector_readings_cap {H : Diagram} {χ : Chart} {N : ℕ} {s₀ t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H) (hph : χ.ω.IsPhases s₀ t) (hTT : TwoTailSector χ.ω s₀ t)
    (hshort : s₀ < χ.ω.widthZ)
    (hNF : span (χ.ω.compose χ.D) = N + 1) (hNH : span H = N + 1)
    (α : markedCapLowerField χ.ω.width)
    (hα : noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile χ.ω.W).2)
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hlf : ordinarySourceLiveBit χ.D j = true)
    (hlt : ordinarySourceLiveBit (rotate χ.D) j = true)
    (hd₀ : HasPhysicalSquareCutBefore H (χ.ω.width + 1))
    (hd₁ : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1)) :
    ∃ (U : Diagram) (hU : IsConnectedSkew U) (hUw : span U = χ.ω.width) (a b : Fin (χ.ω.width + 1)),
      (OneTailClosedFlags.ofSpan U hU hUw).OmitsRow
        (OneTailActualCap.ofCut H χ.ω.width hd₀).physicalBoard a ∧
      (OneTailClosedFlags.ofSpan (rotate U) (isConnectedSkew_rotate hU)
        (span_rotate.trans hUw)).OmitsRow
        (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).physicalBoard b ∧
      noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile U).2 ∧
      (OrdinaryZeroSpans U (a.val : ℤ) ((χ.ω.width : ℤ) - b.val) ∨
        ∃ Ra Rb : OrdinaryBalancedReading (rawBeforePole χ.ω.width)
            (ordinaryBalancedRaw χ.ω.width α),
          Ra.s = a ∧ Rb.s = b ∧ Ra.left = Rb.center ∧ Rb.left = Ra.center ∧
          (∀ n ≤ χ.ω.width, PowerSeries.coeff n (Ra.slope * Rb.slope) = 0) ∧
          (∀ n ≤ χ.ω.width, PowerSeries.coeff n (Rb.slope * Ra.slope) = 0) ∧
          ordinaryCapTurn Rb.live.physicalInverse = Ra.live.physicalInverse ∧
          ordinaryCapTurn Rb.zero.physicalInverse = Ra.zero.physicalInverse ∧
          ordinaryCapTurn Ra.live.physicalInverse = Rb.live.physicalInverse ∧
          ordinaryCapTurn Ra.zero.physicalInverse = Rb.zero.physicalInverse ∧
          Ra.center = ordinaryMappedCapCenter H χ.ω.width α ∧
          Ra.slope = ordinaryMappedCapSlope H χ.ω.width ∧
          Rb.center = ordinaryMappedCapCenter (rotate H) χ.ω.width α ∧
          Rb.slope = ordinaryMappedCapSlope (rotate H) χ.ω.width ∧
          Ra.cap = (OneTailActualCap.ofCut H χ.ω.width hd₀).physicalBoard ∧
          Ra.gauge = ordinaryMarkedCapUnit H χ.ω.width hd₀ ∧
          Rb.cap = (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).physicalBoard ∧
          Rb.gauge = ordinaryMarkedCapUnit (rotate H) χ.ω.width hd₁) := by
  classical
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hWc : IsConnectedSkew χ.ω.W := hω.nonemptyMark.2.1
  have hw : 0 < χ.ω.width := by
    have h : (1 : ℤ) ≤ (χ.ω.width : ℤ) := hω.width_pos
    omega
  obtain ⟨m₀, m₁, U₀, U₁, hm, ⟨⟨hcols0, s0, hs0mem, -, hrows0⟩, ⟨hcols1, s1, hs1mem, -, hrows1⟩⟩,
      ⟨hU₀, hU₁, hcW₀, hcW₁, hsp₀, hsp₁, hsch₀, hsch₁, hwords₀, hwords₁⟩, hU₀', hU₁', hprof⟩ :=
    tt_mate_both_live_flags hχ hW hHH hI hH hs hph hTT hshort hNF hNH α hα hj hjM hlf hlt hd₀ hd₁
  have hUs₀ : SkewCoframeRigidity.Coframe.span U₀ = χ.ω.width :=
    (betaRealize_span U₀ hU₀).symm.trans hsp₀
  have hUs₁ : SkewCoframeRigidity.Coframe.span U₁ = χ.ω.width :=
    (betaRealize_span U₁ hU₁).symm.trans hsp₁
  have hs0' : s0 ∈ insert (SkewCoframeRigidity.Coframe.span U₀) (rowSet U₀) := by
    rw [hUs₀]; exact hs0mem
  have hs1' : s1 ∈ insert (SkewCoframeRigidity.Coframe.span U₁) (rowSet U₁) := by
    rw [hUs₁]; exact hs1mem
  obtain ⟨-, hs0w⟩ := bounds_of_mem_insert_rowSet U₀ hs0'
  obtain ⟨-, hs1w⟩ := bounds_of_mem_insert_rowSet U₁ hs1'
  rw [hUs₀] at hs0w
  rw [hUs₁] at hs1w
  have ha₀ := omitsRow_of_cap_flags U₀ hU₀ hUs₀ (OneTailActualCap.ofCut H χ.ω.width hd₀)
    hrows0 hcols0 hs0mem hs0w hsp₀
  have ha₁ := omitsRow_of_cap_flags U₁ hU₁ hUs₁ (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁)
    hrows1 hcols1 hs1mem hs1w hsp₁
  have hsp₀' : span (rotate (betaRealize U₀ hU₀)) = χ.ω.width := span_rotate.trans hsp₀
  have hb := omitsRow_rotate_realize U₀ U₁ hU₀ hU₁ hUs₀ hprof hsp₁ hsp₀' ha₁
  have hα₀ : noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile (betaRealize U₀ hU₀)).2 :=
    hα.trans (ordinary_one_tail_monic_of_whole hWc hcW₀ hsch₀.symm)
  refine ⟨betaRealize U₀ hU₀, hcW₀, hsp₀, ⟨s0, by omega⟩, ⟨s1, by omega⟩, ha₀, hb, hα₀, ?_⟩
  by_cases hn : OrdinaryZeroSpans (betaRealize U₀ hU₀) ((⟨s0, by omega⟩ : Fin (χ.ω.width + 1)).val : ℤ)
      ((χ.ω.width : ℤ) - (⟨s1, by omega⟩ : Fin (χ.ω.width + 1)).val)
  · exact Or.inl hn
  · refine Or.inr ?_
    obtain ⟨Ra, Rb, h⟩ := tt_paired_readings_exist_cap (F := χ.ω.compose χ.D) (H := H)
      (U := betaRealize U₀ hU₀) (χ := χ) (s := s₀) hχ hW hHH hI hH hs hph hTT hshort rfl hcW₀ hsp₀ hw
      (OneTailActualCap.ofCut H χ.ω.width hd₀) (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁)
      hd₀ hd₁ ⟨s0, by omega⟩ ⟨s1, by omega⟩ ha₀ hb hn α hα₀
    exact ⟨Ra, Rb, h⟩


/-- **The paired native readings of the source from its cap flags.** -/
theorem tt_source_paired_readings_cap {χ : Chart} {N : ℕ} {s₀ t : ℤ}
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
      Rb.slope = ordinaryMappedCapSlope (rotate (χ.ω.compose χ.D)) χ.ω.width ∧
      Ra.cap = (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hc₀).physicalBoard ∧
      Ra.gauge = ordinaryMarkedCapUnit (χ.ω.compose χ.D) χ.ω.width hc₀ ∧
      Rb.cap = (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hc₁).physicalBoard ∧
      Rb.gauge = ordinaryMarkedCapUnit (rotate (χ.ω.compose χ.D)) χ.ω.width hc₁ := by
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
  obtain ⟨Ra, Rb, h⟩ := tt_paired_readings_exist_cap (F := χ.ω.compose χ.D) (H := χ.ω.compose χ.D)
    (U := χ.ω.W) (χ := χ) (s := s₀) hχ hW hHH hI (isConnectedSkew_of_isSourceMinimal hχ) rfl hph hTT
    hshort rfl hWc rfl hw (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hc₀)
    (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hc₁) hc₀ hc₁ a b₀ h₀ h₁
    hn α hα
  obtain ⟨-, hb, h2⟩ := h
  exact ⟨Ra, Rb, by rw [hb]; exact_mod_cast (by omega : (b₀.val : ℤ) = (χ.ω.width : ℤ) - t), h2⟩

end SkewRestorationBash
