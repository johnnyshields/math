/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.OneTailBalancedPinWords
import SkewRestorationBash.Exit.LiveSiteCaps

/-!
# The overlap of the live site is a calibrated overlap of the mate

The overlap `U` of the live site, with the row slot `a` and the column slot `w - b`, carries the
calibrated words of the mate at both ends, and its two slots do not span.  Together with the
uniqueness of a calibrated overlap this transfers the pin words of the live site to every
calibrated overlap.
-/

open scoped Matrix

namespace SkewRestorationBash

open Polynomial SkewGluing SkewGluing.MarkedInner SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)
open SkewRibbonPeriod (betaX betaY)

/-- **The calibrated words of the live-site overlap.** -/
theorem balanced_calibrated_words {H : Diagram} {χ : Chart} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    (hH : IsConnectedSkew H) (hEq : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    {s : ℤ} (hph : χ.ω.IsPhases s 0) (hshort : s < χ.ω.widthZ)
    (hNF : span (χ.ω.compose χ.D) = N + 1) (hNH : span H = N + 1)
    (α : markedCapLowerField χ.ω.width)
    (hMono : noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile χ.ω.W).2)
    (hd₀ : HasPhysicalSquareCutBefore H (χ.ω.width + 1))
    (hd₁ : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1))
    (U : Diagram) (hU : IsConnectedSkew U) (hUw : span U = χ.ω.width)
    (a b : Fin (χ.ω.width + 1))
    (hB : (OneTailClosedFlags.ofSpan U hU hUw).OmitsRow
      (OneTailActualCap.ofCut H χ.ω.width hd₀).physicalBoard a)
    (hC : (OneTailClosedFlags.ofSpan (rotate U) (isConnectedSkew_rotate hU)
      (span_rotate.trans hUw)).OmitsRow
      (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).physicalBoard b)
    (hUm : noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile U).2) :
    ¬ OrdinaryZeroSpans U (a.val : ℤ) ((χ.ω.width : ℤ) - b.val) ∧
      OrdinaryCapCalibratedWords H U (span χ.D) χ.ω.period.toNat χ.ω.width (a.val : ℤ)
        ((χ.ω.width : ℤ) - b.val) := by
  obtain ⟨-, -, -, -, -, -, hnz, hfirst, hlast⟩ := calibrated_caps_of_mate_flags hχ hW hHH hI hH hEq
    hph hshort hNF hNH α hMono hd₀ hd₁ U hU hUw a b hB hC hUm
  exact ⟨hnz, hfirst, hlast⟩

/-- **The balanced pin words at every calibrated overlap, from the omitted-row flags.** -/
theorem balanced_pin_words_of_flags {H : Diagram} {χ : Chart} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    (hH : IsConnectedSkew H) (hEq : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    {s : ℤ} (hph : χ.ω.IsPhases s 0) (hshort : s < χ.ω.widthZ)
    (hNF : span (χ.ω.compose χ.D) = N + 1) (hNH : span H = N + 1)
    {α : markedCapLowerField χ.ω.width}
    (hMono : noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile χ.ω.W).2)
    (hd₀ : HasPhysicalSquareCutBefore H (χ.ω.width + 1))
    (hd₁ : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1))
    (U : Diagram) (hU : IsConnectedSkew U) (hUw : span U = χ.ω.width)
    (a b : Fin (χ.ω.width + 1))
    (hB : (OneTailClosedFlags.ofSpan U hU hUw).OmitsRow
      (OneTailActualCap.ofCut H χ.ω.width hd₀).physicalBoard a)
    (hC : (OneTailClosedFlags.ofSpan (rotate U) (isConnectedSkew_rotate hU)
      (span_rotate.trans hUw)).OmitsRow
      (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).physicalBoard b)
    (hUm : noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile U).2)
    (Ra Rb : OrdinaryBalancedReading (rawBeforePole χ.ω.width) (ordinaryBalancedRaw χ.ω.width α))
    (X' : ℕ → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField)
    {j₀ : ℕ} (hj₀ : 0 < j₀) (hjM₀ : j₀ < span χ.D)
    (hlf₀ : ordinarySourceLiveBit χ.D j₀ = true)
    (hwords₀ : ∀ k : ℕ, k ≤ χ.ω.width →
      Xw H ((j₀ * χ.ω.period.toNat + k : ℕ) : ℤ) = Xw U (k : ℤ) ∧
        Yw H ((j₀ * χ.ω.period.toNat + k : ℕ) : ℤ) = Yw U (k : ℤ))
    (hax : (a.val : ℤ) ∈ betaX U) (hbY : ((χ.ω.width : ℤ) - b.val) ∈ betaY U)
    (hV : ∀ i : Fin (χ.ω.width + 1), (i ∈ Ra.live.rows ↔ (i.val : ℤ) ∈ betaX U) ∧
      (i ∈ Ra.live.cols ↔ (i.val : ℤ) ∈ betaY U))
    (hZr : Ra.zero.rows = Ra.live.rows.erase a) (hZc : Ra.zero.cols = Ra.live.cols.erase b.rev)
    (hcap : Ra.cap = (OneTailActualCap.ofCut H χ.ω.width hd₀).physicalBoard)
    (hband : ∀ k, 0 < k → k < span χ.D →
      oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width k =
        (mappedReading Ra).normalized (mappedReading Ra).zero.physicalInverse -
          eloopBit (ordinarySourceLiveBit χ.D k) • liveSiteCorrection Ra Rb + X' k)
    (hX : ∀ j ≤ span χ.D, ∀ x y : Fin (χ.ω.width + 1), x ≤ y → X' j x y = 0) :
    ∀ (U' : Diagram) (x y : ℤ), IsConnectedSkew U' → span U' = χ.ω.width →
      OrdinaryCapCalibratedWords H U' (span χ.D) χ.ω.period.toNat χ.ω.width x y →
      OrdinaryPinWords H U' (span χ.D) χ.ω.period.toNat χ.ω.width x y := by
  obtain ⟨-, hfirst, hlast⟩ := balanced_calibrated_words hχ hW hHH hI hH hEq hph hshort hNF hNH α
    hMono hd₀ hd₁ U hU hUw a b hB hC hUm
  exact balanced_pin_words_calibrated hχ hW hI hH hEq hNF hNH U hU hUw a b Ra Rb X' hj₀ hjM₀ hlf₀
    hwords₀ hax hbY hV hZr hZc hd₀ hcap hband hX hfirst hlast

end SkewRestorationBash
