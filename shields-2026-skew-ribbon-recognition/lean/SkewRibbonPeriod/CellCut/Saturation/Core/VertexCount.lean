-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/CellCut/Saturation/Core/VertexCount.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.Data.Finset.Basic

/-!
# The live window `f < g ≤ R` and `g - f = m`

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Integral cuts with a cell-only proper
interior" (`app:cell-cut`, `thm:cell-cut`), `eq:vertex-count`.

For the cut set `C` of the ribbon `β_0` of area `d = R - 1`, the vertex count of vertex saturation
reads `m + [L ∈ C] + [d ∈ C] = d + 1`.  Writing `f = [d ∈ C]` and `g = d + 1 - [L ∈ C]` (the
paper's `f = 1_{d_0 ∈ P_0}` and `g = R - 1_{d_0 ∈ Q_0'}`, a suffix sum `d` being the prefix sum
`L` of the full ribbon), the live window is `f < g ≤ R` of length `g - f = m`.

Sorry-free.
-/

namespace SkewRibbonPeriod

/-- The lower endpoint `f = [d ∈ C]`. -/
def liveLow (C : Finset ℕ) (d : ℕ) : ℕ := if d ∈ C then 1 else 0

/-- The upper endpoint `g = d + 1 - [L ∈ C]`. -/
def liveHigh (C : Finset ℕ) (L d : ℕ) : ℕ := d + 1 - (if L ∈ C then 1 else 0)

/-- **Vertex count** (`eq:vertex-count`): `g - f = m`, `f < g` and `g ≤ R = d + 1`. -/
theorem live_window {C : Finset ℕ} {L d m : ℕ} (hm : 0 < m)
    (hcount : m + (if L ∈ C then 1 else 0) + (if d ∈ C then 1 else 0) = d + 1) :
    liveLow C d < liveHigh C L d ∧ liveHigh C L d ≤ d + 1 ∧
      liveHigh C L d - liveLow C d = m := by
  unfold liveLow liveHigh
  split_ifs at hcount ⊢ <;> omega

end SkewRibbonPeriod
