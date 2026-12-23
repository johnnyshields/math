/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymPinLive
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSectorSp
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailLiveCornerBits
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpanningCalibration
import SkewRestorationBash.Exit.TwoTailSpRibbonOneTailFirstLivePrimed
import SkewRestorationBash.Exit.TwoTailSpRibbonOrdinaryAsymWindowInputs
import SkewRestorationBash.Exit.RibbonOrdinaryAsymSZero
import SkewRestorationBash.Exit.TwoTailSpRibbonOrdinaryAsymHgSource
import SkewRestorationBash.Exit.RibbonOrdinaryAsymRootUnique
import SkewRestorationBash.Exit.TwoTailSpRibbonOrdinaryAsymSourceBits
import SkewRestorationBash.Exit.TwoTailSpRibbonOrdinaryAsymChain
import SkewRestorationBash.Exit.TwoTailSpRibbonLiveWindowSourceS0

/-!
TODO-COPIED: mechanical TwoTail copy of `Exit/RibbonOrdinaryAsymPinLive.lean` in the nonspanning-zero two-tail sector
(phases `(s,t)` with `s < w`, `0 < t`, bundled as `TwoTailSectorSp`); declarations are renamed with a
`tt_` prefix.
-/

/-!
# The live and zero bands of the source at an asymmetric pin

At a pin whose source bits differ, one reading of the source is live and the other zero.  The live
band has the cleared residue `-coframeTensor w 1 S₀`, where \(S₀\) is the product of the two source
series, whose coefficients through degree `w` are fixed by the mark alone; the zero band has the
cleared residue \(0\).
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction

open Classical in
/-- At a pin with differing source bits, the live reading carries the residue
`-coframeTensor w 1 S₀` and the other reading the residue zero. -/
theorem tts_pin_live_data {χ : Chart} {N : ℕ} {s t : ℤ} {H : Diagram}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hEq : cellSchur (χ.ω.compose χ.D) = cellSchur H) (hph : χ.ω.IsPhases s t) (hTT : TwoTailSectorSp χ.ω s t)
    (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hSrc : ∀ (hF : IsConnectedSkew (χ.ω.compose χ.D)),
      TTSourceCornerBitsAreLive χ.ω.W (χ.ω.compose χ.D) χ.D hF hNF χ.ω.period.toNat χ.ω.width
        (span χ.D))
    {k : ℕ} (hk : 0 < k) (hkM : k < span χ.D)
    (hAk : ordinarySourceLiveBit χ.D k ≠ ordinarySourceLiveBit (rotate χ.D) k)
    (α : markedCapLowerField χ.ω.width)
    (hα : noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile χ.ω.W).2) :
    ∃ (σ : Bool) (S₀ : PowerSeries (markedCapLowerField χ.ω.width)),
      PowerSeries.constantCoeff S₀ = 1 ∧
      (∀ i ≤ χ.ω.width, algebraMap (markedCapLowerField χ.ω.width) PhysicalCoframeField
          (PowerSeries.coeff i S₀) =
        (cellPhysicalCoframe χ.ω.W * cellPhysicalCoframe (rotate χ.ω.W)).coeff i) ∧
      ∃ L Z : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) PhysicalCoframeField,
        L.map positiveRawEmbedding = oneTailBand
          (oneTailOriginalRead (χ.ω.compose χ.D) (isConnectedSkew_of_isSourceMinimal hχ) hNF σ)
          χ.ω.period.toNat χ.ω.width k ∧
        Z.map positiveRawEmbedding = oneTailBand
          (oneTailOriginalRead (χ.ω.compose χ.D) (isConnectedSkew_of_isSourceMinimal hχ) hNF
            (!σ)) χ.ω.period.toNat χ.ω.width k ∧
        ttCornerBit χ.ω.W (oneTailOriginalRead (χ.ω.compose χ.D) (isConnectedSkew_of_isSourceMinimal hχ)
          hNF σ) χ.ω.period.toNat χ.ω.width k = true ∧
        ttCornerBit χ.ω.W (oneTailOriginalRead (χ.ω.compose χ.D) (isConnectedSkew_of_isSourceMinimal hχ)
          hNF (!σ)) χ.ω.period.toNat χ.ω.width k = false ∧
        HasClearedLiveMatrix (markedCapRawEval χ.ω.width) α L (-coframeTensor χ.ω.width 1 S₀) ∧
        HasClearedLiveMatrix (markedCapRawEval χ.ω.width) α Z 0 := by
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hp : 2 ≤ χ.ω.period := by
    rw [← hω.1.period_toNat_cast]
    exact_mod_cast hχ.1.two_le_period
  have hD : IsConnectedSkew χ.D := hχ.1.1
  have hF : IsConnectedSkew (χ.ω.compose χ.D) := isConnectedSkew_of_isSourceMinimal hχ
  have hw : 0 < χ.ω.width := by
    have h : (0 : ℤ) < (χ.ω.width : ℤ) := by
      have := hω.width_pos
      change 0 < χ.ω.widthZ
      omega
    exact_mod_cast h
  have hgrid := ordinary_one_tail_original_grid hχ hW hI hH hEq
  dsimp only at hgrid
  obtain ⟨-, -, -, hSF, -⟩ := hgrid
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := by omega
  obtain ⟨hNF', hNH, hJ, src, mate, α', σ, τ, S, T, hMono, hPair, -, hdiff, hc₀, hc₁, hd₀, hd₁,
    hs0, hs1, -, -⟩ := tts_ordinary_one_tail_first_live_of_original' hω hHH hp hD hI hph hTT hH hEq hk hkM hAk hN
  obtain rfl : α' = α := root_unique hw hMono hα
  have hWc0 := hω.nonemptyMark.2.1
  have hαt : α' = ttAlpha χ.ω.W χ.ω.width :=
    root_unique hw hα (ttAlpha_spec hWc0 hw rfl)
  have hWc := hω.nonemptyMark.2.1
  obtain ⟨a, b₀, -, -, h₀, h₁, -, -⟩ := two_tail_source_cap_flags hω hHH hp hD hph hTT.2.1 hNF
    (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hc₀)
    (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hc₁)
  have hcor := S.corners
  have hbit := hSrc hF
  cases σ
  · -- forward reading live
    have h1 : oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false)
        χ.ω.period.toNat χ.ω.width k 0 (Fin.last χ.ω.width) =
        -(noTailTopEval χ.ω.width (X - C α'))⁻¹ := hcor.1
    have h2 : oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true)
        χ.ω.period.toNat χ.ω.width k 0 (Fin.last χ.ω.width) =
        -(noTailPanelMonic (cellProfile (spZ χ.ω s t hTT.2.2)).2)⁻¹ := hcor.2
    have hbT : ttCornerBit χ.ω.W (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false)
        χ.ω.period.toNat χ.ω.width k = true := by
      unfold ttCornerBit; rw [← hαt]; exact decide_eq_true h1
    have hbF : ttCornerBit χ.ω.W (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true)
        χ.ω.period.toNat χ.ω.width k = false := by
      unfold ttCornerBit; rw [← hαt]; exact decide_eq_false (by rw [h2]; exact hdiff)
    have hlive : ordinarySourceLiveBit χ.D k = true := by
      have h := hbit false k hk hkM
      have h' : ttReadingCornerBits χ.ω.W (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF)
          χ.ω.period.toNat χ.ω.width false k = true := hbT
      rw [h] at h'
      simpa [sourceBits] using h'
    have hwords := source_live_pin_words hχ hW hHH hI hph hk hkM hlive
    have hg := tts_source_hg_first_live hω hp hD hI hNF hN src S hk hkM hc₀ hWc rfl hwords hα
      (OneTailClosedFlags.ofSpan χ.ω.W hWc rfl) a h₀
    have hS0 := tts_source_S0_of_single_tensor hω hp hD hI hNF hN S hk hkM hc₀
      (liveCapGaugeResidue_ofCut_eq (src false) hc₀ α') hWc rfl hwords
    refine ⟨false, S.right * S.left, (tts_source_residue_of_single_tensor S hg).1, hS0,
      S.head false, S.head true, S.maps_to_original false, S.maps_to_original true, hbT, hbF,
      tts_source_live_residue_of_single_tensor S hg, ?_⟩
    simpa using S.regular
  · -- turned reading live
    have h1 : oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true)
        χ.ω.period.toNat χ.ω.width k 0 (Fin.last χ.ω.width) =
        -(noTailTopEval χ.ω.width (X - C α'))⁻¹ := hcor.1
    have h2 : oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false)
        χ.ω.period.toNat χ.ω.width k 0 (Fin.last χ.ω.width) =
        -(noTailPanelMonic (cellProfile (spZ χ.ω s t hTT.2.2)).2)⁻¹ := hcor.2
    have hbT : ttCornerBit χ.ω.W (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true)
        χ.ω.period.toNat χ.ω.width k = true := by
      unfold ttCornerBit; rw [← hαt]; exact decide_eq_true h1
    have hbF : ttCornerBit χ.ω.W (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false)
        χ.ω.period.toNat χ.ω.width k = false := by
      unfold ttCornerBit; rw [← hαt]; exact decide_eq_false (by rw [h2]; exact hdiff)
    have hlive : ordinarySourceLiveBit (rotate χ.D) k = true := by
      have h := hbit true k hk hkM
      have h' : ttReadingCornerBits χ.ω.W (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF)
          χ.ω.period.toNat χ.ω.width true k = true := hbT
      rw [h] at h'
      simpa [sourceBits] using h'
    have hwords := source_turned_live_pin_words hχ hW hHH hI hph hk hkM hlive (by omega)
    have hWr : IsConnectedSkew (rotate χ.ω.W) := isConnectedSkew_rotate hWc
    have hMono' : noTailTopEval χ.ω.width (X - C α') =
        noTailPanelMonic (cellProfile (rotate χ.ω.W)).2 :=
      hα.trans (ordinary_one_tail_monic_of_whole hWc hWr (cellSchur_rotate χ.ω.W).symm)
    have hg := tts_source_hg_first_live_turned hω hp hD hI hNF hN src S hk hkM hc₁ hWr span_rotate
      hwords hMono' (OneTailClosedFlags.ofSpan (rotate χ.ω.W) hWr span_rotate) b₀ h₁
    have hS0 := tts_source_S0_of_single_tensor_turned hω hp hD hI hNF hN S hk hkM hc₁
      (liveCapGaugeResidue_ofCut_eq (src true) hc₁ α') hWr span_rotate hwords
    refine ⟨true, S.right * S.left, (tts_source_residue_of_single_tensor S hg).1, ?_,
      S.head true, S.head false, S.maps_to_original true, S.maps_to_original false, hbT, hbF,
      tts_source_live_residue_of_single_tensor S hg, ?_⟩
    · intro i hi
      rw [hS0 i hi, SkewGluing.rotate_rotate, mul_comm]
    · simpa using S.regular

end SkewRestorationBash
