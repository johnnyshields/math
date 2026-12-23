/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymAllPins
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSectorSp
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailLiveCornerBits
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpanningCalibration
import SkewRestorationBash.Exit.TwoTailSpRibbonOrdinaryAsymCornerBits
import SkewRestorationBash.Exit.TwoTailSpRibbonOrdinaryAsymCornerFull
import SkewRestorationBash.Exit.TwoTailSpRibbonOrdinaryAsymSourcePinData
import SkewRestorationBash.Exit.TwoTailSpRibbonOrdinaryAsymCornerProps
import SkewRestorationBash.OrdinaryBalancedSecondPole

/-!
TODO-COPIED: mechanical TwoTail copy of `Exit/RibbonOrdinaryAsymAllPins.lean` in the nonspanning-zero two-tail sector
(phases `(s,t)` with `s < w`, `0 < t`, bundled as `TwoTailSectorSp`); declarations are renamed with a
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
theorem tts_ordinaryLiveCornerValue_all_pins {χ : Chart} {N : ℕ} {s t : ℤ} {H : Diagram}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hEq : cellSchur (χ.ω.compose χ.D) = cellSchur H) (hph : χ.ω.IsPhases s t) (hTT : TwoTailSectorSp χ.ω s t)
    (hNF : span (χ.ω.compose χ.D) = N + 1) (hNH : span H = N + 1)
    (hSrc : ∀ (hF : IsConnectedSkew (χ.ω.compose χ.D)),
      TTSourceCornerBitsAreLive χ.ω.W (χ.ω.compose χ.D) χ.D hF hNF χ.ω.period.toNat χ.ω.width
        (span χ.D))
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hAs : ordinarySourceLiveBit χ.D j ≠ ordinarySourceLiveBit (rotate χ.D) j)
    (α : markedCapLowerField χ.ω.width)
    (hα : noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile χ.ω.W).2) :
    tts_OrdinaryLiveCornerValue χ.ω.W (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width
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
    tts_source_pin_data hχ hW hHH hI hH hEq hph hTT hNF hSrc hj hjM hAs α hα
  intro σ k hk hkM hne
  unfold ttCornerBit at hne
  have hα' : α = ttAlpha χ.ω.W χ.ω.width :=
    root_unique hw0 hα (ttAlpha_spec hω.nonemptyMark.2.1 hw0 rfl)
  rw [← hα'] at hne
  exact of_decide_eq_true hne

end SkewRestorationBash
