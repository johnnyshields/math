/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsFrameNativeClosedW2
import SkewRestorationBash.Exit.CellsSettingSupplyW2b

/-!
# The pure-cell exit from the absence of bad grids split by both source bits

The integration of `Exit.CellsSettingSupplyW2` for the frames of `CellsFrameNativeW2`:
`cells_setting_supplyW2'` gives `CellsSettingSupplyW'` from `CellsNoBadSupplyW2'`, and
`topologyChartExitAt_cells_of_nobadW'` closes the pure-cell exit from it.  The inputs are the run
theorem at the grids where the source and its half-turn have bit zero and the flags of the mate's
head at the grids where one of them has bit one, in both frames.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction

/-- **The absence of bad grids split by both source bits, in both frames of each setting**: the
eight statements `NoBadZeroAt'` and `NoBadOneAt'` that the closed frame theorems take.  The phases
of the frame are those of the chart's mark. -/
def CellsNoBadSupplyW2' (n : ℕ) : Prop :=
  ∀ (F H : Diagram) (χ : Chart), CellsSetting n F H χ → ∀ s0 t0 : ℤ, χ.ω.IsPhases s0 t0 →
    ((NoBadZeroAt' χ.ω χ.D H ∧ NoBadOneAt' χ.ω s0 t0 χ.D H ∧
        NoBadZeroAt' χ.rotate.ω χ.rotate.D (rotate H) ∧
        NoBadOneAt' χ.rotate.ω (χ.ω.widthZ - t0) (χ.ω.widthZ - s0) χ.rotate.D (rotate H)) ∧
      (NoBadZeroAt' χ.rotate.ω χ.rotate.D H ∧
        NoBadOneAt' χ.rotate.ω (χ.ω.widthZ - t0) (χ.ω.widthZ - s0) χ.rotate.D H ∧
        NoBadZeroAt' χ.rotate.rotate.ω χ.rotate.rotate.D (rotate H) ∧
        NoBadOneAt' χ.rotate.rotate.ω (χ.rotate.ω.widthZ - (χ.ω.widthZ - s0))
          (χ.rotate.ω.widthZ - (χ.ω.widthZ - t0)) χ.rotate.rotate.D (rotate H)))

/-- **The setting-level supply from the absence of bad grids split by both source bits.** -/
theorem cells_setting_supplyW2' {n : ℕ} (hnobad : CellsNoBadSupplyW2' n) :
    CellsSettingSupplyW' n := by
  intro F H χ hset ω hdata hcar s0 t0 h0 hw1 s t hphω
  obtain ⟨⟨hz, ho, hzm, hom⟩, ⟨hz', ho', hzm', hom'⟩⟩ := hnobad F H χ hset s0 t0 h0
  constructor
  · rintro ⟨-, -, -, -, hwin⟩
    exact cells_frame_native_closed2W' hset hw1 h0 hwin hz ho hzm hom
  · rintro ⟨-, -, -, -, hwin⟩
    exact cells_frame_native_closed2W_rotate' hset hw1 h0 hwin hz' ho' hzm' hom'

/-- **The pure-cell exit from the absence of bad grids split by both source bits.**  The only inputs
of the pure-cell exit beyond the joint package are the run theorem at the zero grids
(`NoBadZeroAt'`) and the flags of the mate's head at the one grids (`NoBadOneAt'`), in both
frames. -/
theorem topologyChartExitAt_cells_of_nobadW' {n : ℕ} (hJ : JointPackage n)
    (hnobad : CellsNoBadSupplyW2' n) : TopologyChartExitAt (n + 1) .cells :=
  topologyChartExitAt_cells_of_supplyW' hJ (cells_setting_supplyW2' hnobad)

end SkewRestorationBash
