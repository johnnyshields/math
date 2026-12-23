/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymCornerExport
import SkewRestorationBash.Exit.RibbonOrdinaryAsymCornerCount
import SkewRestorationBash.Exit.RibbonOrdinaryAsymHsum
import SkewRestorationBash.Exit.RibbonOrdinaryAsymSourcePhys
import SkewRestorationBash.Exit.RibbonOrdinaryAsymCornerSources
import SkewRestorationBash.Exit.RibbonLiveWindowZeroCorner

/-!
# The occupied corners of the mate at one pin

At a pin whose source bands are each live or zero, every occupied corner of either reading of the
mate has the exact value `-(noTailTopEval w (X - C α))⁻¹`.  The residue count, the corner count
and the sum of the two heads' residues are combined.
-/

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction

open Classical in
/-- The per-pin corner value, with the zero-corner implication derived. -/
theorem corner_value_at_pin_full {ω : MarkedInner} {D H : Diagram} {N n' M : ℕ}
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
      (readingCornerBits (oneTailOriginalRead H hH hNH) ω.period.toNat ω.width)
      (readingCornerBits readF ω.period.toNat ω.width))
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
    (S₀ : PowerSeries (markedCapLowerField ω.width)) (hS : PowerSeries.constantCoeff S₀ = 1)
    -- the source's pin independence in each reading, and one live and one zero pin of each
    (hPI : ∀ σ : Bool, ∀ k k', 0 < k → k < M → 0 < k' → k' < M →
      cornerBit (readF σ) ω.period.toNat ω.width k = cornerBit (readF σ) ω.period.toNat ω.width k' →
        oneTailBand (readF σ) ω.period.toNat ω.width k =
          oneTailBand (readF σ) ω.period.toNat ω.width k')
    (pl pz : Bool → ℕ) (hpl : ∀ σ, 0 < pl σ ∧ pl σ < M) (hpz : ∀ σ, 0 < pz σ ∧ pz σ < M)
    (hbl : ∀ σ, cornerBit (readF σ) ω.period.toNat ω.width (pl σ) = true)
    (hbz : ∀ σ, cornerBit (readF σ) ω.period.toNat ω.width (pz σ) = false)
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
        (Fin.last ω.width) ≠ 0 →
      oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j 0
        (Fin.last ω.width) = -(noTailTopEval ω.width (X - C α))⁻¹) ∧
    (oneTailBand (oneTailOriginalRead H hH hNH true) ω.period.toNat ω.width j 0
        (Fin.last ω.width) ≠ 0 →
      oneTailBand (oneTailOriginalRead H hH hNH true) ω.period.toNat ω.width j 0
        (Fin.last ω.width) = -(noTailTopEval ω.width (X - C α))⁻¹) := by
  have hcf : Vf ≠ 0 → oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j 0
      (Fin.last ω.width) ≠ 0 := by
    intro hV hz
    have h0 := liveWindowZeroCornerResidue hω hp hD hI hH hWhole hNH hN α hj hjM hcapF Qf hQf hz
    exact hV (cleared_live_matrix_unique (markedCapRawEval ω.width)
      (marked_cap_raw_eval_injective (by
        have := hω.width_pos
        have h : (0 : ℤ) < (ω.width : ℤ) := by change 0 < ω.widthZ; omega
        exact_mod_cast h)) α hclf h0)
  have hct : Vt ≠ 0 → oneTailBand (oneTailOriginalRead H hH hNH true) ω.period.toNat ω.width j 0
      (Fin.last ω.width) ≠ 0 := by
    intro hV hz
    have h0 := liveWindowZeroCornerResidueTurned hω hp hD hI hH hWhole hNH hN α hj hjM hcapT Qt hQt hz
    exact hV (cleared_live_matrix_unique (markedCapRawEval ω.width)
      (marked_cap_raw_eval_injective (by
        have := hω.width_pos
        have h : (0 : ℤ) < (ω.width : ℤ) := by change 0 < ω.widthZ; omega
        exact_mod_cast h)) α hclt h0)
  exact corner_value_at_pin_of_sources hω hp hD hI hH hWhole hNH hN α hj hjM hMj hcapF hcapT readF hm
    Qf Qt hQf hQt Vf Vt hclf hclt hformf hformt hcf hct S₀ hS hPI pl pz hpl hpz hbl hbz L Z hL hZ
    hLf hLt hZf hZt hpairBand

end SkewRestorationBash
