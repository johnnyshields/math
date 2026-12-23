-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Empty/ZeroRemainderArith.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Empty/ZeroRemainderArith.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Empty/ZeroRemainderArith.lean (dependency closure of the cell admission)
import SkewGluing.Diagram

/-!
# The arithmetic of the zero-remainder geometry

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Empty overlaps and zero span remainder"
(`app:empty`), "The zero-remainder geometry" (`prop:zero-remainder`): the divisibility and size
facts on marks, the window length `m = N - q = (L - B) g` with `L ≥ 2 max(A, B)`, the area of the
selected ribbon, and the equality of the two flag bits at a position whose neighboring diagonal
heights are one.

Sorry-free.
-/

namespace SkewRibbonPeriod

/-- A mark whose width is a multiple `k g` of the grid length, and which is positive, has width at
least `g`: no positive mark has width strictly between `0` and `g`. -/
theorem width_ge_of_dvd {g w : ℕ} (hdvd : g ∣ w) (hw : 0 < w) : g ≤ w :=
  Nat.le_of_dvd hw hdvd

theorem not_between_of_dvd {g w : ℕ} (hdvd : g ∣ w) : ¬ (0 < w ∧ w < g) := by
  rintro ⟨h1, h2⟩
  exact absurd (Nat.le_of_dvd h1 hdvd) (by omega)

/-- The span equation `N = L g`, `q = B g` makes `g` divide `N` and `N - q`. -/
theorem window_length {L B g : ℕ} : L * g - B * g = (L - B) * g := by
  rw [Nat.sub_mul]

/-- With `L ≥ 2 max(A, B)` the window `(L - B) g` is at least `A g` and `B g`: the first and last
windows each contain a full period of either side. -/
theorem window_ge_periods {L A B : ℕ} (hLA : 2 * A ≤ L) (hLB : 2 * B ≤ L) :
    A + B ≤ L ∧ A ≤ L - B ∧ B ≤ L - A := by
  omega

theorem window_ge_periods_mul {L A B g : ℕ} (hLA : 2 * A ≤ L) (hLB : 2 * B ≤ L) :
    A * g ≤ (L - B) * g ∧ B * g ≤ (L - A) * g := by
  obtain ⟨_, h1, h2⟩ := window_ge_periods hLA hLB
  exact ⟨Nat.mul_le_mul_right g h1, Nat.mul_le_mul_right g h2⟩

/-- The selected ribbon has area `L < n` when the marks supply extra cells: `n = L g + extra` with
`extra > 0` and `g ≥ 1`. -/
theorem area_lt {L g n extra : ℕ} (hg : 1 ≤ g) (hn : n = L * g + extra) (hex : 0 < extra) :
    L < n := by
  have : L ≤ L * g := Nat.le_mul_of_pos_right L hg
  omega

/-- A position `k` whose neighboring diagonals both have height one carries equal flag bits: the
bits `A_k = diagLo (k-1) - diagLo k` and `B_k = diagHi (k-1) - diagHi k` agree. -/
theorem bits_eq_of_height_one (D : SkewGluing.Diagram) (k : ℤ)
    (h0 : SkewGluing.height D (k - 1) = 1) (h1 : SkewGluing.height D k = 1) :
    SkewGluing.bitA D k = SkewGluing.bitB D k := by
  unfold SkewGluing.bitA SkewGluing.bitB
  unfold SkewGluing.height at h0 h1
  omega

end SkewRibbonPeriod
