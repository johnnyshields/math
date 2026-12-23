/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymCornerExport
import SkewRestorationBash.Exit.RibbonOrdinaryAsymCornerCount
import SkewRestorationBash.Exit.RibbonOrdinaryAsymHsum

/-!
# The occupied corners of the mate at one pin

At a pin whose source bands are each live or zero, every occupied corner of either reading of the
mate has the exact value `-(noTailTopEval w (X - C α))⁻¹`.  The residue count, the corner count
and the sum of the two heads' residues are combined.
-/

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction

open Classical in
/-- The per-pin corner value, from the source's live and zero bands and the bit match. -/
theorem corner_value_at_pin {ω : MarkedInner} {D H : Diagram} {N n' M : ℕ}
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
    (hcf : Vf ≠ 0 → oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j 0
      (Fin.last ω.width) ≠ 0)
    (hct : Vt ≠ 0 → oneTailBand (oneTailOriginalRead H hH hNH true) ω.period.toNat ω.width j 0
      (Fin.last ω.width) ≠ 0)
    (S₀ : PowerSeries (markedCapLowerField ω.width)) (hS : PowerSeries.constantCoeff S₀ = 1)
    (Lf Lt Zf Zt : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) PhysicalCoframeField)
    (hLf : HasClearedLiveMatrix (markedCapRawEval ω.width) α Lf
      (-coframeTensor ω.width 1 S₀))
    (hLt : HasClearedLiveMatrix (markedCapRawEval ω.width) α Lt
      (-coframeTensor ω.width 1 S₀))
    (hZf : HasClearedLiveMatrix (markedCapRawEval ω.width) α Zf 0)
    (hZt : HasClearedLiveMatrix (markedCapRawEval ω.width) α Zt 0)
    (hpair : Qf + Qt =
      (if cornerBit (readF false) ω.period.toNat ω.width j = true then Lf else Zf) +
        (if cornerBit (readF true) ω.period.toNat ω.width j = true then Lt else Zt)) :
    (oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j 0
        (Fin.last ω.width) ≠ 0 →
      oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j 0
        (Fin.last ω.width) = -(noTailTopEval ω.width (X - C α))⁻¹) ∧
    (oneTailBand (oneTailOriginalRead H hH hNH true) ω.period.toNat ω.width j 0
        (Fin.last ω.width) ≠ 0 →
      oneTailBand (oneTailOriginalRead H hH hNH true) ω.period.toNat ω.width j 0
        (Fin.last ω.width) = -(noTailTopEval ω.width (X - C α))⁻¹) := by
  have hw : 0 < ω.width := by
    have := hω.width_pos
    have h : (0 : ℤ) < (ω.width : ℤ) := by change 0 < ω.widthZ; omega
    exact_mod_cast h
  have hcount := head_count_at_pin (markedCapRawEval ω.width) (marked_cap_raw_eval_injective hw)
    α S₀ hS Lf Lt Zf Zt Qf Qt hLf hLt hZf hZt (cornerBit (readF false) ω.period.toNat ω.width j)
    (cornerBit (readF true) ω.period.toNat ω.width j) hpair Vf Vt hclf hclt hformf hformt
  have hcard := corner_card_eq (oneTailOriginalRead H hH hNH) readF ω.period.toNat ω.width M j hj
    (hMj ▸ hjM) hm
  exact corner_value_pin hω hp hD hI hH hWhole hNH hN α hj hjM hcapF hcapT Qf Qt hQf hQt Vf Vt
    hclf hclt hcf hct
    (by
      convert (hcard.trans hcount.symm).le using 2
      ext σ
      simp)

end SkewRestorationBash
