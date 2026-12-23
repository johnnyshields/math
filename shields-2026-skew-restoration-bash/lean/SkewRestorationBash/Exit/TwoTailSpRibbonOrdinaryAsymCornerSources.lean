/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymCornerSources
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSectorSp
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailLiveCornerBits
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpanningCalibration
import SkewRestorationBash.Exit.TwoTailSpRibbonOrdinaryAsymCornerAllPins
import SkewRestorationBash.Exit.RibbonOrdinaryAsymCornerExport
import SkewRestorationBash.Exit.TwoTailSpRibbonOrdinaryAsymCornerCount
import SkewRestorationBash.Exit.RibbonOrdinaryAsymHsum
import SkewRestorationBash.Exit.RibbonOrdinaryAsymSourcePhys

/-!
TODO-COPIED: mechanical TwoTail copy of `Exit/RibbonOrdinaryAsymCornerSources.lean` in the nonspanning-zero two-tail sector
(phases `(s,t)` with `s < w`, `0 < t`, bundled as `TwoTailSectorSp`); declarations are renamed with a
`tt_` prefix.
-/

/-!
# The occupied corners of the mate at one pin

At a pin whose source bands are each live or zero, every occupied corner of either reading of the
mate has the exact value `-(noTailTopEval w (X - C α))⁻¹`.  The residue count, the corner count
and the sum of the two heads' residues are combined.
-/

namespace SkewRestorationBash

variable (W : SkewGluing.Diagram)
include W

open Polynomial SkewGluing SkewAreaInduction

open Classical in
/-- The per-pin corner value from the source's live and zero bands at two pins. -/
theorem tts_corner_value_at_pin_of_sources {ω : MarkedInner} {D H : Diagram} {N n' M : ℕ}
    (hω : ω.IsLegalNonempty) (hp : 2 ≤ ω.period) (hD : IsConnectedSkew D)
    (hI : SkewRibbonPeriod.interior D = ∅)
    (hH : IsConnectedSkew H) (hWhole : cellSchur (ω.compose D) = cellSchur H)
    (hNH : span H = N + 1) (hN : N + 1 = span D * ω.period.toNat + ω.width)
    (α : markedCapLowerField ω.width)
    {j : ℕ} (hj : 0 < j) (hjM : j < span D)
    (hMj : M = span D)
    (hcapF : HasPhysicalSquareCutBefore H (ω.width + 1))
    (hcapT : HasPhysicalSquareCutBefore (rotate H) (ω.width + 1))
    (readF : Bool → NoTailRead n')
    (hm : OrdinaryBitPairsMatch M
      (ttReadingCornerBits W (oneTailOriginalRead H hH hNH) ω.period.toNat ω.width)
      (ttReadingCornerBits W readF ω.period.toNat ω.width))
    (Qf Qt : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) PhysicalCoframeField)
    (hQf : Qf.map positiveRawEmbedding =
      oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j)
    (hQt : Qt.map positiveRawEmbedding =
      oneTailBand (oneTailOriginalRead H hH hNH true) ω.period.toNat ω.width j)
    (Vf Vt : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) (markedCapLowerField ω.width))
    (hclf : HasClearedLiveMatrix (markedCapRawEval ω.width) α Qf Vf)
    (hclt : HasClearedLiveMatrix (markedCapRawEval ω.width) α Qt Vt)
    (hformf : Vf = 0 ∨ ∃ u v : PowerSeries (markedCapLowerField ω.width),
      PowerSeries.constantCoeff u = 1 ∧ PowerSeries.constantCoeff v = 1 ∧
        Vf = -coframeTensor ω.width u v)
    (hformt : Vt = 0 ∨ ∃ u v : PowerSeries (markedCapLowerField ω.width),
      PowerSeries.constantCoeff u = 1 ∧ PowerSeries.constantCoeff v = 1 ∧
        Vt = -coframeTensor ω.width u v)
    (hcf : Vf ≠ 0 → oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j 0
      (Fin.last ω.width) =
      -(noTailTopEval ω.width (X - C α))⁻¹)
    (hct : Vt ≠ 0 → oneTailBand (oneTailOriginalRead H hH hNH true) ω.period.toNat ω.width j 0
      (Fin.last ω.width) =
      -(noTailTopEval ω.width (X - C α))⁻¹)
    (S₀ : PowerSeries (markedCapLowerField ω.width)) (hS : PowerSeries.constantCoeff S₀ = 1)
    -- the source's pin independence in each reading, and one live and one zero pin of each
    (hPI : ∀ σ : Bool, ∀ k k', 0 < k → k < M → 0 < k' → k' < M →
      ttCornerBit W (readF σ) ω.period.toNat ω.width k = ttCornerBit W (readF σ) ω.period.toNat ω.width k' →
        oneTailBand (readF σ) ω.period.toNat ω.width k =
          oneTailBand (readF σ) ω.period.toNat ω.width k')
    (pl pz : Bool → ℕ) (hpl : ∀ σ, 0 < pl σ ∧ pl σ < M) (hpz : ∀ σ, 0 < pz σ ∧ pz σ < M)
    (hbl : ∀ σ, ttCornerBit W (readF σ) ω.period.toNat ω.width (pl σ) = true)
    (hbz : ∀ σ, ttCornerBit W (readF σ) ω.period.toNat ω.width (pz σ) = false)
    (L Z : Bool → Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) PhysicalCoframeField)
    (hL : ∀ σ, (L σ).map positiveRawEmbedding =
      oneTailBand (readF σ) ω.period.toNat ω.width (pl σ))
    (hZ : ∀ σ, (Z σ).map positiveRawEmbedding =
      oneTailBand (readF σ) ω.period.toNat ω.width (pz σ))
    (hLf : HasClearedLiveMatrix (markedCapRawEval ω.width) α (L false)
      (-coframeTensor ω.width 1 S₀))
    (hLt : HasClearedLiveMatrix (markedCapRawEval ω.width) α (L true)
      (-coframeTensor ω.width 1 S₀))
    (hZf : HasClearedLiveMatrix (markedCapRawEval ω.width) α (Z false) 0)
    (hZt : HasClearedLiveMatrix (markedCapRawEval ω.width) α (Z true) 0)
    (hpairBand : oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j +
        oneTailBand (oneTailOriginalRead H hH hNH true) ω.period.toNat ω.width j =
      oneTailBand (readF false) ω.period.toNat ω.width j +
        oneTailBand (readF true) ω.period.toNat ω.width j) :
    (oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j 0
        (Fin.last ω.width) =
      -(noTailTopEval ω.width (X - C α))⁻¹ →
      oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j 0
        (Fin.last ω.width) = -(noTailTopEval ω.width (X - C α))⁻¹) ∧
    (oneTailBand (oneTailOriginalRead H hH hNH true) ω.period.toNat ω.width j 0
        (Fin.last ω.width) =
      -(noTailTopEval ω.width (X - C α))⁻¹ →
      oneTailBand (oneTailOriginalRead H hH hNH true) ω.period.toNat ω.width j 0
        (Fin.last ω.width) = -(noTailTopEval ω.width (X - C α))⁻¹) := by
  have hF0 := band_phys_at_pin (M := M) (fun k => oneTailBand (readF false) ω.period.toNat ω.width k)
    (fun k => ttCornerBit W (readF false) ω.period.toNat ω.width k) (hPI false)
    (hpl false).1 (hpl false).2 (hpz false).1 (hpz false).2 (hbl false) (hbz false) (L false)
    (Z false) (hL false) (hZ false) (k := j) hj (hMj ▸ hjM)
  have hF1 := band_phys_at_pin (M := M) (fun k => oneTailBand (readF true) ω.period.toNat ω.width k)
    (fun k => ttCornerBit W (readF true) ω.period.toNat ω.width k) (hPI true)
    (hpl true).1 (hpl true).2 (hpz true).1 (hpz true).2 (hbl true) (hbz true) (L true)
    (Z true) (hL true) (hZ true) (k := j) hj (hMj ▸ hjM)
  have hpair := hpair_of_bands (M := M)
    (fun σ => oneTailBand (oneTailOriginalRead H hH hNH σ) ω.period.toNat ω.width j)
    (fun σ => oneTailBand (readF σ) ω.period.toNat ω.width j) Qf Qt (L false) (L true) (Z false)
    (Z true) (ttCornerBit W (readF false) ω.period.toNat ω.width j)
    (ttCornerBit W (readF true) ω.period.toNat ω.width j) hQf hQt hpairBand hF0 hF1
  exact tts_corner_value_at_pin W hω hp hD hI hH hWhole hNH hN α hj hjM hMj hcapF hcapT readF hm Qf Qt
    hQf hQt Vf Vt hclf hclt hformf hformt hcf hct S₀ hS (L false) (L true) (Z false) (Z true)
    hLf hLt hZf hZt hpair

end SkewRestorationBash
