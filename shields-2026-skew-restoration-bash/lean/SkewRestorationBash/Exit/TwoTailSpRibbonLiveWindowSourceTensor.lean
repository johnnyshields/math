/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonLiveWindowSourceTensor
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSectorSp
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailLiveCornerBits
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpanningCalibration
import SkewRestorationBash.Exit.RibbonLiveWindowSourceHg
import SkewRestorationBash.Exit.TwoTailSpRibbonOrdinaryAsymWindowInputs

/-!
TODO-COPIED: mechanical TwoTail copy of `Exit/RibbonLiveWindowSourceTensor.lean` in the nonspanning-zero two-tail sector
(phases `(s,t)` with `s < w`, `0 < t`, bundled as `TwoTailSectorSp`); declarations are renamed with a
`tt_` prefix.
-/

/-!
# The cap multiplier of the source from its single tensor

The first series of the residue of the occupied head of the source agrees through degree `w`
with the cap multiplier of the source cap, in either reading.  The occupied corner has the value
`-1/chi`, which makes the first series have constant coefficient one.
-/

open scoped Matrix BigOperators

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction MarkedInner

local notation "Kphys" => PhysicalCoframeField

set_option maxHeartbeats 800000 in
-- The comparison runs through the exported window data.
/-- **The cap multiplier of the source from its single tensor**, forward reading. -/
theorem tts_source_hg_of_single_tensor {zc : SkewCoframeRigidity.Coframe.CohField} {ω : MarkedInner} {D W : Diagram} {N j : ℕ}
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
      Yw (ω.compose D) ((j * ω.period.toNat + k : ℕ) : ℤ) = Yw W (k : ℤ))
    (hα : noTailTopEval ω.width (X - C α) = noTailPanelMonic (cellProfile W).2)
    (I : OneTailClosedFlags W ω.width) (s : Fin (ω.width + 1))
    (hI' : I.OmitsRow (OneTailActualCap.ofCut (ω.compose D) ω.width hcap).physicalBoard s) :
    PowerSeries.trunc (ω.width + 1) (g false : PowerSeries (markedCapLowerField ω.width)) =
      PowerSeries.trunc (ω.width + 1) S.right := by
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
  rw [hg] at hl hi ⊢
  exact sourceHgCore (H := ω.compose D) (W := W) hw hwp hF (hNF) hN cf hcap α hj hjM (S.head false)
    (S.maps_to_original false) S.corners.1 S.right S.left hi hl hWc hWw hwords hα I s hI'

/-- The cap multiplier of the source from its single tensor, turned reading. -/
theorem tts_source_hg_of_single_tensor_turned {zc : SkewCoframeRigidity.Coframe.CohField} {ω : MarkedInner} {D W : Diagram} {N j : ℕ}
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
      Yw (rotate (ω.compose D)) ((j * ω.period.toNat + k : ℕ) : ℤ) = Yw W (k : ℤ))
    (hα : noTailTopEval ω.width (X - C α) = noTailPanelMonic (cellProfile W).2)
    (I : OneTailClosedFlags W ω.width) (s : Fin (ω.width + 1))
    (hI' : I.OmitsRow (OneTailActualCap.ofCut (rotate (ω.compose D)) ω.width hcap).physicalBoard s) :
    PowerSeries.trunc (ω.width + 1) (g true : PowerSeries (markedCapLowerField ω.width)) =
      PowerSeries.trunc (ω.width + 1) S.right := by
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
  rw [hg] at hl hi ⊢
  exact sourceHgCore (H := rotate (ω.compose D)) (W := W) hw hwp (isConnectedSkew_rotate hF) (span_rotate.trans hNF) hN cfr hcap α hj hjM (S.head true)
    (S.maps_to_original true) S.corners.1 S.right S.left hi hl hWc hWw hwords hα I s hI'

end SkewRestorationBash
