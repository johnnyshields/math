/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsFrameNativeHeadsClosed
import SkewRestorationBash.Exit.CellsSettingSupply

/-!
# The pure-cell exit from the absence of bad grids

With the first-grid vectors of all four reads derived (`cells_frame_native_closed2`), the supply
`CellsSettingSupply` needs only the end windows of each frame, which the carried mark gives, and the
absence of bad grids in each frame (`CellsNoBadSupply2`).  `topologyChartExitAt_cells_of_nobad` closes
the pure-cell exit from `CellsNoBadSupply2` and the joint package.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction

/-- **The absence of bad grids in both frames of each setting**: the four statements `NoBadAt` that the
closed frame theorems take.  The mirror frame (the half-turned chart with the half-turned mate) carries
its own statement. -/
def CellsNoBadSupply2 (n : ℕ) : Prop :=
  ∀ (F H : Diagram) (χ : Chart), CellsSetting n F H χ →
    (NoBadAt χ.ω χ.D H ∧ NoBadAt χ.rotate.ω χ.rotate.D (rotate H)) ∧
    (NoBadAt χ.rotate.ω χ.rotate.D H ∧ NoBadAt χ.rotate.rotate.ω χ.rotate.rotate.D (rotate H))

/-- **The setting-level supply from the absence of bad grids alone.**  The first-grid vectors of all
four reads of each frame are derived (`cells_frame_native_closed2`); the end windows of each frame come
from the carried mark. -/
theorem cells_setting_supply2 {n : ℕ} (hnobad : CellsNoBadSupply2 n) : CellsSettingSupply n := by
  intro F H χ hset ω hdata hcar s0 t0 h0 hw1 s t hphω
  obtain ⟨⟨hnb, hnbm⟩, ⟨hnb', hnbm'⟩⟩ := hnobad F H χ hset
  constructor
  · rintro ⟨-, -, -, -, hwin⟩
    exact cells_frame_native_closed2 hset hw1 h0 hwin hnb hnbm
  · rintro ⟨-, -, -, -, hwin⟩
    exact cells_frame_native_closed2_rotate hset hw1 h0 hwin hnb' hnbm'

/-- **The pure-cell exit from the absence of bad grids.**  The only input of the pure-cell exit beyond
the joint package is `CellsNoBadSupply2`, the run theorem for the maximal bad runs in both frames. -/
theorem topologyChartExitAt_cells_of_nobad {n : ℕ} (hJ : JointPackage n)
    (hnobad : CellsNoBadSupply2 n) : TopologyChartExitAt (n + 1) .cells :=
  topologyChartExitAt_cells_of_supply hJ (cells_setting_supply2 hnobad)

end SkewRestorationBash
