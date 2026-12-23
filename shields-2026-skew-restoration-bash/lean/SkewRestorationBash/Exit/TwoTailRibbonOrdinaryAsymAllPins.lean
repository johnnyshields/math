/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymAllPins
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSector
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSourceBits
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailCalibration
import SkewRestorationBash.Exit.TwoTailRibbonOrdinaryAsymSourcePinData
import SkewRestorationBash.Exit.RibbonOrdinaryAsymCornerProps
import SkewRestorationBash.OrdinaryBalancedSecondPole

/-!
TODO-COPIED: mechanical TwoTail copy of `Exit/RibbonOrdinaryAsymAllPins.lean` in the nonspanning-zero two-tail sector
(phases `(s,t)` with `s < w`, `0 < t`, bundled as `TwoTailSector`); declarations are renamed with a
`tt_` prefix.
-/

/-!
# The exact corner value at every interior pin

Every occupied top corner of either reading of the mate, at every interior pin, has the value
\(-(\text{noTailTopEval}\,(X - C\alpha))^{-1}\).
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction

open Classical in
/-- The occupied corners of the mate have the exact value at every interior pin. -/
theorem tt_ordinaryLiveCornerValue_all_pins {χ : Chart} {N : ℕ} {s t : ℤ} {H : Diagram}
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
    (hα : noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile χ.ω.W).2) :
    OrdinaryLiveCornerValue (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width
      (span χ.D) (noTailTopEval χ.ω.width (X - C α)) := by
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hp : 2 ≤ χ.ω.period := by
    rw [← hω.1.period_toNat_cast]
    exact_mod_cast hχ.1.two_le_period
  have hD : IsConnectedSkew χ.D := hχ.1.1
  have hF : IsConnectedSkew (χ.ω.compose χ.D) := isConnectedSkew_of_isSourceMinimal hχ
  have hgrid := ordinary_one_tail_original_grid hχ hW hI hH hEq
  dsimp only at hgrid
  obtain ⟨hM, hw0, hpw, hSF, hSH, cF, cFr, cH, cHr⟩ := hgrid
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := by omega
  have hM0 : 0 < span χ.D := by omega
  have hd₀ : HasPhysicalSquareCutBefore H (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cH.2 0 hM0
  have hd₁ : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cHr.2 0 hM0
  obtain ⟨S₀, hS₀, hS0img, pl, pz, L, Z, hpl, hpz, hbl, hbz, hL, hZ, hLc, hZc, hPI⟩ :=
    tt_source_pin_data hχ hW hHH hI hH hEq hph hTT hNF hSrc hj hjM hAs α hα
  have hm := ordinary_cornerBits_match hF hH hEq hNF hNH hN hw0 hpw cF cFr cH cHr
  intro σ k hk hkM hne
  have hJ : k * χ.ω.period.toNat + (χ.ω.width + 1) ≤ N + 1 := by
    have hMul := Nat.mul_le_mul_right χ.ω.period.toNat (show k + 1 ≤ span χ.D by omega)
    rw [Nat.add_mul, one_mul] at hMul
    omega
  obtain ⟨Qf, hQf, -⟩ := ordinary_second_pole_actual_window_with_incidence
    (oneTailOriginalRead H hH hNH false) hN hw0 hpw (by simpa [oneTailOriginalRead] using cH)
    hk hkM (OneTailActualCap.ofCut _ χ.ω.width (by simpa [oneTailOriginalRead] using hd₀)) α hJ
  obtain ⟨Qt, hQt, -⟩ := ordinary_second_pole_actual_window_with_incidence
    (oneTailOriginalRead H hH hNH true) hN hw0 hpw (by simpa [oneTailOriginalRead] using cHr)
    hk hkM (OneTailActualCap.ofCut _ χ.ω.width (by simpa [oneTailOriginalRead] using hd₁)) α hJ
  obtain ⟨Vf, hclf, hformf⟩ := bandResidueDichotomyOneTail hω hp hD hI hH hEq hNH hN α hk hkM hd₀
    Qf hQf
  obtain ⟨Vt, hclt, hformt⟩ := bandResidueDichotomyOneTailTurned hω hp hD hI hH hEq hNH hN α hk hkM
    hd₁ Qt hQt
  have hpairBand := ordinary_one_tail_original_band_pair hF hH hEq hNF hNH hN hpw hkM
  have h := corner_value_at_pin_full hω hp hD hI hH hEq hNH hN α hk hkM rfl hd₀ hd₁
    (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF) hm Qf Qt hQf hQt Vf Vt hclf hclt hformf hformt
    S₀ hS₀ hPI pl pz hpl hpz hbl hbz L Z hL hZ
    (hLc false) (hLc true) (hZc false) (hZc true) hpairBand
  cases σ
  · exact h.1 hne
  · exact h.2 hne

end SkewRestorationBash
