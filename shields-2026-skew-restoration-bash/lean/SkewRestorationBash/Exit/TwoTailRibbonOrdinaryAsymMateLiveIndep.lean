/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymMateLiveIndep
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSector
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSourceBits
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailCalibration
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailReferenceProducts
import SkewRestorationBash.Exit.TwoTailRibbonOrdinaryAsymAllPinsPlain
import SkewRestorationBash.Exit.RibbonOrdinaryAsymFlagWords

/-!
TODO-COPIED: mechanical TwoTail copy of `Exit/RibbonOrdinaryAsymMateLiveIndep.lean` in the nonspanning-zero two-tail sector
(phases `(s,t)` with `s < w`, `0 < t`, bundled as `TwoTailSector`); declarations are renamed with a
`tt_` prefix.
-/

/-!
# The mate's live bands do not depend on the pin

In each reading, every occupied-corner window of the mate carries the words of one connected
diagram, so two occupied pins of one reading have the same band.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- Two occupied pins of one reading of the mate have the same band. -/
theorem tt_mate_live_band_indep {χ : Chart} {N : ℕ} {s t : ℤ} {H : Diagram}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hEq : cellSchur (χ.ω.compose χ.D) = cellSchur H) (hph : χ.ω.IsPhases s t) (hTT : TwoTailSector χ.ω s t)
    (hNF : span (χ.ω.compose χ.D) = N + 1) (hNH : span H = N + 1)
    (hSrc : ∀ (hF : IsConnectedSkew (χ.ω.compose χ.D)),
      SourceCornerBitsAreLive (χ.ω.compose χ.D) χ.D hF hNF χ.ω.period.toNat χ.ω.width
        (span χ.D))
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hAs : ordinarySourceLiveBit χ.D j ≠ ordinarySourceLiveBit (rotate χ.D) j)
    (α : markedCapLowerField χ.ω.width)
    (hα : noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile χ.ω.W).2)
    (σ : Bool) {k k' : ℕ} (hk : 0 < k) (hkM : k < span χ.D) (hk' : 0 < k') (hk'M : k' < span χ.D)
    (hne : oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width k 0
      (Fin.last χ.ω.width) ≠ 0)
    (hne' : oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width k' 0
      (Fin.last χ.ω.width) ≠ 0) :
    oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width k =
      oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width k' := by
  have hF : IsConnectedSkew (χ.ω.compose χ.D) := SkewAreaInduction.isConnectedSkew_of_isSourceMinimal hχ
  have hgrid := ordinary_one_tail_original_grid hχ hW hI hH hEq
  dsimp only at hgrid
  obtain ⟨hM, hw0, hpw, hSF, hSH, cF, cFr, cH, cHr⟩ := hgrid
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := by omega
  obtain ⟨U, hU, hUw, hplain⟩ := tt_occupiedCornerIsPlain_all_pins hχ hW hHH hI hH hEq hph hTT hNF hNH
    hSrc hj hjM hAs α hα σ
  have hp0 : 0 < χ.ω.period.toNat := by omega
  have hfit : ∀ i, i < span χ.D → i * χ.ω.period.toNat + (χ.ω.width + 1) ≤ N + 1 := by
    intro i hi
    have hMul := Nat.mul_le_mul_right χ.ω.period.toNat (show i + 1 ≤ span χ.D by omega)
    rw [Nat.add_mul, one_mul] at hMul
    omega
  have h1 := hplain k hk hkM hne
  have h2 := hplain k' hk' hk'M hne'
  cases σ
  · refine oneTailBand_eq_of_words (oneTailOriginalRead H hH hNH false) hH cH hk hk' hkM hk'M
      (fun c hc => ?_) hfit hp0
    obtain ⟨a1, a2⟩ := h1 c hc
    obtain ⟨b1, b2⟩ := h2 c hc
    exact ⟨a1.trans b1.symm, a2.trans b2.symm⟩
  · refine oneTailBand_eq_of_words (oneTailOriginalRead H hH hNH true)
      (isConnectedSkew_rotate hH) cHr hk hk' hkM hk'M (fun c hc => ?_) hfit hp0
    obtain ⟨a1, a2⟩ := h1 c hc
    obtain ⟨b1, b2⟩ := h2 c hc
    exact ⟨a1.trans b1.symm, a2.trans b2.symm⟩

end SkewRestorationBash
