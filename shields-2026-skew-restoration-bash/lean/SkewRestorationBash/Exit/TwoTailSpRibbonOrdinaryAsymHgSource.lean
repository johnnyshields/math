/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymHgSource
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSectorSp
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailLiveCornerBits
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpanningCalibration
import SkewRestorationBash.Exit.TwoTailSpRibbonLiveWindowSourceTensor
import SkewRestorationBash.Exit.RibbonOrdinaryAsymCapUnique

/-!
TODO-COPIED: mechanical TwoTail copy of `Exit/RibbonOrdinaryAsymHgSource.lean` in the nonspanning-zero two-tail sector
(phases `(s,t)` with `s < w`, `0 < t`, bundled as `TwoTailSectorSp`); declarations are renamed with a
`tt_` prefix.
-/

/-!
# The cap multiplier of the source from the first-live data

The caps of the first-live data are actual caps of the source and its half-turn, so their gauge
residues are those of the canonical caps.  Hence the hypothesis on `g` in
`tts_source_hg_of_single_tensor` holds for the first-live tensor.
-/

open scoped Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction

/-- `trunc (g false) = trunc S.right` for the first-live source tensor, forward reading. -/
theorem tts_source_hg_first_live {zc : SkewCoframeRigidity.Coframe.CohField} {ω : MarkedInner} {D W : Diagram} {N j : ℕ}
    (hω : ω.IsLegalNonempty) (hp : 2 ≤ ω.period) (hD : IsConnectedSkew D)
    (hI : SkewRibbonPeriod.interior D = ∅)
    (hNF : span (ω.compose D) = N + 1) (hN : N + 1 = span D * ω.period.toNat + ω.width)
    {α : markedCapLowerField ω.width}
    (src : ∀ a : Bool, OneTailActualCap (if a then rotate (ω.compose D) else ω.compose D) ω.width)
    {hJ : j * ω.period.toNat + (ω.width + 1) ≤ N + 1}
    (S : TTSingleTensor α zc
      (fun a => liveCapGaugeResidue α (src a).lowerInverse (src a).no_zero)
      (oneTailOriginalRead (ω.compose D) (hω.1.isConnectedSkew_compose hD) hNF)
      ω.period.toNat j hJ false)
    (hj : 0 < j) (hjM : j < span D)
    (hcap : HasPhysicalSquareCutBefore (ω.compose D) (ω.width + 1))
    (hWc : IsConnectedSkew W) (hWw : span W = ω.width)
    (hwords : ∀ k : ℕ, k ≤ ω.width →
      Xw (ω.compose D) ((j * ω.period.toNat + k : ℕ) : ℤ) = Xw W (k : ℤ) ∧
      Yw (ω.compose D) ((j * ω.period.toNat + k : ℕ) : ℤ) = Yw W (k : ℤ))
    (hα : noTailTopEval ω.width (X - C α) = noTailPanelMonic (cellProfile W).2)
    (I : OneTailClosedFlags W ω.width) (s : Fin (ω.width + 1))
    (hI' : I.OmitsRow (OneTailActualCap.ofCut (ω.compose D) ω.width hcap).physicalBoard s) :
    PowerSeries.trunc (ω.width + 1)
        ((fun a => liveCapGaugeResidue α (src a).lowerInverse (src a).no_zero) false :
          PowerSeries (markedCapLowerField ω.width)) =
      PowerSeries.trunc (ω.width + 1) S.right :=
  tts_source_hg_of_single_tensor hω hp hD hI hNF hN S hj hjM hcap
    (liveCapGaugeResidue_ofCut_eq (src false) hcap α) hWc hWw hwords hα I s hI'

/-- `trunc (g true) = trunc S.right` for the first-live source tensor, turned reading. -/
theorem tts_source_hg_first_live_turned {zc : SkewCoframeRigidity.Coframe.CohField} {ω : MarkedInner} {D W : Diagram} {N j : ℕ}
    (hω : ω.IsLegalNonempty) (hp : 2 ≤ ω.period) (hD : IsConnectedSkew D)
    (hI : SkewRibbonPeriod.interior D = ∅)
    (hNF : span (ω.compose D) = N + 1) (hN : N + 1 = span D * ω.period.toNat + ω.width)
    {α : markedCapLowerField ω.width}
    (src : ∀ a : Bool, OneTailActualCap (if a then rotate (ω.compose D) else ω.compose D) ω.width)
    {hJ : j * ω.period.toNat + (ω.width + 1) ≤ N + 1}
    (S : TTSingleTensor α zc
      (fun a => liveCapGaugeResidue α (src a).lowerInverse (src a).no_zero)
      (oneTailOriginalRead (ω.compose D) (hω.1.isConnectedSkew_compose hD) hNF)
      ω.period.toNat j hJ true)
    (hj : 0 < j) (hjM : j < span D)
    (hcap : HasPhysicalSquareCutBefore (rotate (ω.compose D)) (ω.width + 1))
    (hWc : IsConnectedSkew W) (hWw : span W = ω.width)
    (hwords : ∀ k : ℕ, k ≤ ω.width →
      Xw (rotate (ω.compose D)) ((j * ω.period.toNat + k : ℕ) : ℤ) = Xw W (k : ℤ) ∧
      Yw (rotate (ω.compose D)) ((j * ω.period.toNat + k : ℕ) : ℤ) = Yw W (k : ℤ))
    (hα : noTailTopEval ω.width (X - C α) = noTailPanelMonic (cellProfile W).2)
    (I : OneTailClosedFlags W ω.width) (s : Fin (ω.width + 1))
    (hI' : I.OmitsRow (OneTailActualCap.ofCut (rotate (ω.compose D)) ω.width hcap).physicalBoard
      s) :
    PowerSeries.trunc (ω.width + 1)
        ((fun a => liveCapGaugeResidue α (src a).lowerInverse (src a).no_zero) true :
          PowerSeries (markedCapLowerField ω.width)) =
      PowerSeries.trunc (ω.width + 1) S.right :=
  tts_source_hg_of_single_tensor_turned hω hp hD hI hNF hN S hj hjM hcap
    (liveCapGaugeResidue_ofCut_eq (src true) hcap α) hWc hWw hwords hα I s hI'

end SkewRestorationBash
