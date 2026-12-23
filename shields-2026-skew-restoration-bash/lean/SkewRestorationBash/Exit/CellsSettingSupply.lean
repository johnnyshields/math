/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsFrameNative
import SkewRestorationBash.Exit.CellsSinglyFreeCarried
import SkewRestorationBash.Exit.CellsDoubleFreeCarried

/-!
# The setting-level supply, from the frame theorems

`cells_setting_supply` inhabits `CellsSettingSupply` from `cells_frame_native` and
`cells_frame_native_rotate`, with the end windows of each frame taken from the carried mark
(`carried_frame_windows`).  The two inputs not proved here are the first-grid vector of each read
(`CellsFirstSupply`) and the absence of bad grids (`CellsNoBadSupply`).
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction

/-- **The first-grid vectors of the four reads of each frame**, for every setting: the inputs `hfF`,
`hfH`, `hfFr`, `hfHr` of `cells_frame_native` and of `cells_frame_native_rotate`. -/
def CellsFirstSupply (n : ℕ) : Prop :=
  ∀ (F H : Diagram) (χ : Chart), CellsSetting n F H χ → ∀ s0 t0 : ℤ, χ.ω.IsPhases s0 t0 →
    1 ≤ χ.ω.width →
    (FirstAgainst χ.ω χ.ω s0 t0 (χ.ω.compose χ.D) ∧ FirstAgainst χ.ω χ.ω s0 t0 H ∧
      FirstAgainst χ.ω χ.ω.rotate (χ.ω.widthZ - t0) (χ.ω.widthZ - s0)
        (rotate (χ.ω.compose χ.D)) ∧
      FirstAgainst χ.ω χ.ω.rotate (χ.ω.widthZ - t0) (χ.ω.widthZ - s0) (rotate H)) ∧
    (FirstAgainst χ.ω.rotate χ.ω.rotate (χ.ω.widthZ - t0) (χ.ω.widthZ - s0)
        (χ.ω.rotate.compose (rotate χ.D)) ∧
      FirstAgainst χ.ω.rotate χ.ω.rotate (χ.ω.widthZ - t0) (χ.ω.widthZ - s0) H ∧
      FirstAgainst χ.ω.rotate χ.ω.rotate.rotate
        (χ.ω.rotate.widthZ - (χ.ω.widthZ - s0)) (χ.ω.rotate.widthZ - (χ.ω.widthZ - t0))
        (rotate (χ.ω.rotate.compose (rotate χ.D))) ∧
      FirstAgainst χ.ω.rotate χ.ω.rotate.rotate
        (χ.ω.rotate.widthZ - (χ.ω.widthZ - s0)) (χ.ω.rotate.widthZ - (χ.ω.widthZ - t0))
        (rotate H))

/-- **No bad grid in each frame**, for every setting: the input `hnoBad` of `cells_frame_native` and of
`cells_frame_native_rotate`. -/
def CellsNoBadSupply (n : ℕ) : Prop :=
  ∀ (F H : Diagram) (χ : Chart), CellsSetting n F H χ →
    (∀ {k g : ℕ}
      (hFT : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((k + 1 : ℕ) : ℤ))
      (hHT : (cellProfile H).2.xi 0 = ((k + 1 : ℕ) : ℤ)), 1 ≤ g → g < span χ.D →
      FreeAt (χ.ω.compose χ.D) χ.ω.period.toNat χ.ω.width g →
      FreeAt (rotate (χ.ω.compose χ.D)) χ.ω.period.toNat χ.ω.width g →
      FreeAt H χ.ω.period.toNat χ.ω.width g → FreeAt (rotate H) χ.ω.period.toNat χ.ω.width g →
      headWin hHT χ.ω.period.toNat χ.ω.width g = headWin hFT χ.ω.period.toNat χ.ω.width g) ∧
    (∀ {k g : ℕ}
      (hFT : (cellProfile (χ.ω.rotate.compose (rotate χ.D))).2.xi 0 = ((k + 1 : ℕ) : ℤ))
      (hHT : (cellProfile H).2.xi 0 = ((k + 1 : ℕ) : ℤ)), 1 ≤ g → g < span (rotate χ.D) →
      FreeAt (χ.ω.rotate.compose (rotate χ.D)) χ.ω.rotate.period.toNat χ.ω.rotate.width g →
      FreeAt (rotate (χ.ω.rotate.compose (rotate χ.D))) χ.ω.rotate.period.toNat
        χ.ω.rotate.width g →
      FreeAt H χ.ω.rotate.period.toNat χ.ω.rotate.width g →
      FreeAt (rotate H) χ.ω.rotate.period.toNat χ.ω.rotate.width g →
      headWin hHT χ.ω.rotate.period.toNat χ.ω.rotate.width g =
        headWin hFT χ.ω.rotate.period.toNat χ.ω.rotate.width g)

/-- **The setting-level supply of native data**, from the native data of the frames
(`cells_frame_native`, `cells_frame_native_rotate`), the first-grid vectors of the four reads
(`CellsFirstSupply`) and the absence of bad grids (`CellsNoBadSupply`).  The windows hypothesis of each
frame comes from the carried mark (`carried_frame_windows`). -/
theorem cells_setting_supply {n : ℕ} (hfirst : CellsFirstSupply n) (hnobad : CellsNoBadSupply n) :
    CellsSettingSupply n := by
  intro F H χ hset ω hdata hcar s0 t0 h0 hw1 s t hphω
  obtain ⟨⟨hfF, hfH, hfFr, hfHr⟩, ⟨hfF', hfH', hfFr', hfHr'⟩⟩ := hfirst F H χ hset s0 t0 h0 hw1
  obtain ⟨hnb, hnb'⟩ := hnobad F H χ hset
  constructor
  · rintro ⟨-, -, -, -, hwin⟩
    exact cells_frame_native hset hw1 h0 hwin hfF hfH hfFr hfHr hnb
  · rintro ⟨-, -, -, -, hwin⟩
    exact cells_frame_native_rotate hset hw1 h0 hwin hfF' hfH' hfFr' hfHr' hnb'

/-- **The pure-cell exit from the first-grid vectors and the absence of bad grids.**  The remaining
inputs of the pure-cell exit are `CellsFirstSupply` (the first-grid vector of each read of each frame)
and `CellsNoBadSupply` (the run theorem for the maximal bad runs). -/
theorem topologyChartExitAt_cells_of_inputs {n : ℕ} (hJ : JointPackage n)
    (hfirst : CellsFirstSupply n) (hnobad : CellsNoBadSupply n) :
    TopologyChartExitAt (n + 1) .cells :=
  topologyChartExitAt_cells_of_supply hJ (cells_setting_supply hfirst hnobad)

end SkewRestorationBash
