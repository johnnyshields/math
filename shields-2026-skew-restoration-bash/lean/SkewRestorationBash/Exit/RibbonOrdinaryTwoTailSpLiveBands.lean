/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpLiveReadings
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpLiveBand

/-!
# The live bands of both readings are the candidates

The live band of the forward reading at a live pin is the normalized inverse of the candidate `V`
(flags of `U`), and that of the turned reading the normalized inverse of the turned candidate `Vo`
(flags of `rotate U`), each in the cap gauge of its reading.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewRibbonPeriod (betaX betaY)
open SkewCoframeRigidity.Coframe (CohField)

/-- The turned candidate has the flags of the half-turn of the overlap. -/
theorem tts_turned_candidate_words {U : Diagram} (hU : IsConnectedSkew U) {w : ℕ}
    (hUw : span U = w) (V Vo : OrdinaryGapBoard (physicalRawMatrix (w + 1)))
    (hV : ∀ i : Fin (w + 1),
      (i ∈ V.rows ↔ (i.val : ℤ) ∈ betaX U) ∧ (i ∈ V.cols ↔ (i.val : ℤ) ∈ betaY U))
    (hVo : ∀ i : Fin (w + 1), (i ∈ Vo.rows ↔ i.rev ∈ V.cols) ∧ (i ∈ Vo.cols ↔ i.rev ∈ V.rows))
    (i : Fin (w + 1)) :
    (i ∈ Vo.rows ↔ (i.val : ℤ) ∈ betaX (rotate U)) ∧
      (i ∈ Vo.cols ↔ (i.val : ℤ) ∈ betaY (rotate U)) := by
  have hUr := isConnectedSkew_rotate hU
  have hsr : span (rotate U) = w := span_rotate.trans hUw
  have hiw : (i.val : ℤ) ≤ w := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
  have hrev : ((i.rev).val : ℤ) = (w : ℤ) - i.val := by
    rw [Fin.val_rev]; push_cast
    have : i.val < w + 1 := i.isLt
    omega
  have hspU : (span U : ℤ) = w := by exact_mod_cast hUw
  have hspr : (span (rotate U) : ℤ) = w := by exact_mod_cast hsr
  constructor
  · rw [(hVo i).1, (hV i.rev).2, hrev, SkewRibbonPeriod.mem_betaY_iff_Yw hU,
      SkewRibbonPeriod.mem_betaX_iff_Xw hUr, Xw_rotate_eq hU (by omega) (by omega), hspU, hspr]
    omega
  · rw [(hVo i).2, (hV i.rev).1, hrev, SkewRibbonPeriod.mem_betaX_iff_Xw hU,
      SkewRibbonPeriod.mem_betaY_iff_Yw hUr, Yw_rotate_eq hU (by omega) (by omega), hspU, hspr]
    omega

open Polynomial Classical in
/-- **The live bands are the candidates.**  For both readings, at every interior pin whose live-pole
corner bit is set, the band of the reading is the normalized physical inverse of the candidate
(`V` forward, `Vo` turned) in the cap gauge of the reading.  The calibration whole clause is an
explicit hypothesis `hWU`. -/
theorem tts_live_bands_candidates {χ : Chart} {N : ℕ} {s t : ℤ} {H : Diagram}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hEq : cellSchur (χ.ω.compose χ.D) = cellSchur H) (hph : χ.ω.IsPhases s t)
    (hTT : TwoTailSectorSp χ.ω s t)
    (hNF : span (χ.ω.compose χ.D) = N + 1) (hNH : span H = N + 1)
    (hSrc : ∀ (hF : IsConnectedSkew (χ.ω.compose χ.D)),
      TTSourceCornerBitsAreLive χ.ω.W (χ.ω.compose χ.D) χ.D hF hNF χ.ω.period.toNat χ.ω.width
        (span χ.D))
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hAs : ordinarySourceLiveBit χ.D j ≠ ordinarySourceLiveBit (rotate χ.D) j)
    (α : markedCapLowerField χ.ω.width)
    (hα : noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile χ.ω.W).2)
    {U : Diagram} (hU : IsConnectedSkew U) (hUw : span U = χ.ω.width)
    (hWU : cellSchur χ.ω.W = cellSchur U) {x y : ℤ}
    (hcal : OrdinaryCapCalibratedWords H U (span χ.D) χ.ω.period.toNat χ.ω.width x y)
    (V Vo : OrdinaryGapBoard (physicalRawMatrix (χ.ω.width + 1)))
    (hV : ∀ i : Fin (χ.ω.width + 1),
      (i ∈ V.rows ↔ (i.val : ℤ) ∈ betaX U) ∧ (i ∈ V.cols ↔ (i.val : ℤ) ∈ betaY U))
    (hVo : ∀ i : Fin (χ.ω.width + 1),
      (i ∈ Vo.rows ↔ i.rev ∈ V.cols) ∧ (i ∈ Vo.cols ↔ i.rev ∈ V.rows)) :
    ∀ k, 0 < k → k < span χ.D →
      (ttCornerBit χ.ω.W (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width k = true →
        ∃ hg : wholeCreationCoefficients (cellProfile H).2
            (oneTailOriginalRead H hH hNH false).top 0 = 1,
          oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width k =
            normalizedInverse (toeplitzGaugeUnit (χ.ω.width + 1) hg) V.physicalInverse) ∧
      (ttCornerBit χ.ω.W (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width k = true →
        ∃ hg : wholeCreationCoefficients (cellProfile (rotate H)).2
            (oneTailOriginalRead H hH hNH true).top 0 = 1,
          oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width k =
            normalizedInverse (toeplitzGaugeUnit (χ.ω.width + 1) hg) Vo.physicalInverse) := by
  have hgrid := ordinary_one_tail_original_grid hχ hW hI hH hEq
  dsimp only at hgrid
  obtain ⟨hM, hw0, hpw, hSF, hSH, cF, cFr, cH, cHr⟩ := hgrid
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := by omega
  have hWords := tts_live_words_both_readings hχ hW hHH hI hH hEq hph hTT hNF hNH hSrc hj hjM hAs
    α hα hU hUw hWU hcal
  intro k hk hkM
  obtain ⟨h1, h2⟩ := hWords k hk hkM
  refine ⟨fun hb => ?_, fun hb => ?_⟩
  · obtain ⟨u, hu⟩ := h1 hb
    obtain ⟨hg, -⟩ := tts_read_band_board (D := H) hH
      (oneTailOriginalRead H hH hNH false).top hN hpw cH hk hkM
    exact ⟨hg, tts_live_band_eq_candidate (oneTailOriginalRead H hH hNH false) hH hN hpw cH hk hkM
      hg hU hUw V hV u hu⟩
  · obtain ⟨u, hu⟩ := h2 hb
    have hHr := isConnectedSkew_rotate hH
    have hN' : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hN
    obtain ⟨hg, -⟩ := tts_read_band_board (D := rotate H) hHr
      (oneTailOriginalRead H hH hNH true).top hN hpw cHr hk hkM
    exact ⟨hg, tts_live_band_eq_candidate (oneTailOriginalRead H hH hNH true) hHr hN hpw cHr hk hkM
      hg (isConnectedSkew_rotate hU) (span_rotate.trans hUw) Vo
      (tts_turned_candidate_words hU hUw V Vo hV hVo) u hu⟩

end SkewRestorationBash
