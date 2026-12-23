/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonLiveWindowSourceS0
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSectorSp
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailLiveCornerBits
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpanningCalibration
import SkewRestorationBash.Exit.TwoTailSpRibbonLiveWindowSourceTensor
import SkewRestorationBash.Exit.RibbonLiveWindowResidueReflected
import SkewRestorationBash.Exit.RibbonLiveWindowRotationWords

/-!
TODO-COPIED: mechanical TwoTail copy of `Exit/RibbonLiveWindowSourceS0.lean` in the nonspanning-zero two-tail sector
(phases `(s,t)` with `s < w`, `0 < t`, bundled as `TwoTailSectorSp`); declarations are renamed with a
`tt_` prefix.
-/

/-!
# The product of the two source series at a live pin

At a live pin of the source, the product of the first series of the window residue and the series
`left` of the source tensor agrees through degree `w` with the product of the coframe of the mark
and the coframe of its half-turn.
-/

open scoped Matrix BigOperators

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction MarkedInner

local notation "Kphys" => PhysicalCoframeField

set_option maxHeartbeats 800000 in
-- The comparison runs through the exported window data.
/-- **The product of the two source series**, forward reading. -/
theorem tts_source_S0_of_single_tensor {zc : SkewCoframeRigidity.Coframe.CohField} {ω : MarkedInner} {D W : Diagram} {N j : ℕ}
    (hω : ω.IsLegalNonempty) (hp : 2 ≤ ω.period) (hD : IsConnectedSkew D)
    (hI : SkewRibbonPeriod.interior D = ∅)
    (hNF : span (ω.compose D) = N + 1) (hN : N + 1 = span D * ω.period.toNat + ω.width)
    {α : markedCapLowerField ω.width}
    {g : Bool → (PowerSeries (markedCapLowerField ω.width))ˣ}
    {hJ : j * ω.period.toNat + (ω.width + 1) ≤ N + 1}
    (S : TTSingleTensor α zc g
      (oneTailOriginalRead (ω.compose D) (hω.1.isConnectedSkew_compose hD) hNF)
      ω.period.toNat j hJ false)
    (hj : 0 < j) (hjM : j < span D)
    (hcap : HasPhysicalSquareCutBefore (ω.compose D) (ω.width + 1))
    (hg : g false = liveCapGaugeResidue α (OneTailActualCap.ofCut (ω.compose D) ω.width hcap).lowerInverse
      (OneTailActualCap.ofCut (ω.compose D) ω.width hcap).no_zero)
    (hWc : IsConnectedSkew W) (hWw : span W = ω.width)
    (hwords : ∀ k : ℕ, k ≤ ω.width →
      Xw (ω.compose D) ((j * ω.period.toNat + k : ℕ) : ℤ) = Xw W (k : ℤ) ∧
      Yw (ω.compose D) ((j * ω.period.toNat + k : ℕ) : ℤ) = Yw W (k : ℤ)) :
    ∀ i : ℕ, i ≤ ω.width → algebraMap (markedCapLowerField ω.width) PhysicalCoframeField
      (PowerSeries.coeff i (S.right * S.left)) =
      (cellPhysicalCoframe W * cellPhysicalCoframe (rotate W)).coeff i := by
  have hF := hω.1.isConnectedSkew_compose hD
  obtain ⟨hspan, cf, cfr⟩ := ordinary_ribbon_source_grid_cuts hω.1 hp hD hI
  have hw : 0 < ω.width := by
    have := hω.width_pos
    have h : (0 : ℤ) < (ω.width : ℤ) := by change 0 < ω.widthZ; omega
    exact_mod_cast h
  have hwp : ω.width < ω.period.toNat := by
    have h := hω.width_lt_period
    have h2 := hω.1.period_toNat_cast
    have : (ω.width : ℤ) < (ω.period.toNat : ℤ) := by rw [h2]; exact h
    exact_mod_cast this
  have hl := S.live
  have hi := S.input_one
  rw [hg] at hl hi
  exact sourceS0Core (H := ω.compose D) (W := W) hw hwp hF (hNF) hN cf hcap α hj hjM (S.head false)
    (S.maps_to_original false) S.corners.1 S.right S.left hi hl hWc hWw hwords

/-- The product of the two source series, turned reading. -/
theorem tts_source_S0_of_single_tensor_turned {zc : SkewCoframeRigidity.Coframe.CohField} {ω : MarkedInner} {D W : Diagram} {N j : ℕ}
    (hω : ω.IsLegalNonempty) (hp : 2 ≤ ω.period) (hD : IsConnectedSkew D)
    (hI : SkewRibbonPeriod.interior D = ∅)
    (hNF : span (ω.compose D) = N + 1) (hN : N + 1 = span D * ω.period.toNat + ω.width)
    {α : markedCapLowerField ω.width}
    {g : Bool → (PowerSeries (markedCapLowerField ω.width))ˣ}
    {hJ : j * ω.period.toNat + (ω.width + 1) ≤ N + 1}
    (S : TTSingleTensor α zc g
      (oneTailOriginalRead (ω.compose D) (hω.1.isConnectedSkew_compose hD) hNF)
      ω.period.toNat j hJ true)
    (hj : 0 < j) (hjM : j < span D)
    (hcap : HasPhysicalSquareCutBefore (rotate (ω.compose D)) (ω.width + 1))
    (hg : g true = liveCapGaugeResidue α (OneTailActualCap.ofCut (rotate (ω.compose D)) ω.width hcap).lowerInverse
      (OneTailActualCap.ofCut (rotate (ω.compose D)) ω.width hcap).no_zero)
    (hWc : IsConnectedSkew W) (hWw : span W = ω.width)
    (hwords : ∀ k : ℕ, k ≤ ω.width →
      Xw (rotate (ω.compose D)) ((j * ω.period.toNat + k : ℕ) : ℤ) = Xw W (k : ℤ) ∧
      Yw (rotate (ω.compose D)) ((j * ω.period.toNat + k : ℕ) : ℤ) = Yw W (k : ℤ)) :
    ∀ i : ℕ, i ≤ ω.width → algebraMap (markedCapLowerField ω.width) PhysicalCoframeField
      (PowerSeries.coeff i (S.right * S.left)) =
      (cellPhysicalCoframe W * cellPhysicalCoframe (rotate W)).coeff i := by
  have hF := hω.1.isConnectedSkew_compose hD
  obtain ⟨hspan, cf, cfr⟩ := ordinary_ribbon_source_grid_cuts hω.1 hp hD hI
  have hw : 0 < ω.width := by
    have := hω.width_pos
    have h : (0 : ℤ) < (ω.width : ℤ) := by change 0 < ω.widthZ; omega
    exact_mod_cast h
  have hwp : ω.width < ω.period.toNat := by
    have h := hω.width_lt_period
    have h2 := hω.1.period_toNat_cast
    have : (ω.width : ℤ) < (ω.period.toNat : ℤ) := by rw [h2]; exact h
    exact_mod_cast this
  have hl := S.live
  have hi := S.input_one
  rw [hg] at hl hi
  exact sourceS0Core (H := rotate (ω.compose D)) (W := W) hw hwp (isConnectedSkew_rotate hF) (span_rotate.trans hNF) hN cfr hcap α hj hjM (S.head true)
    (S.maps_to_original true) S.corners.1 S.right S.left hi hl hWc hWw hwords

end SkewRestorationBash
