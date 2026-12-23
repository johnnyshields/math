/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/SourceLastSel.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.SourceLastCell
import SkewRestorationClock.Strip.WordsWindows

/-!
# `hcap` of the last border from the selections of the two windows

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`).

`hcap_of_sel`: the initial head of the child board agrees with the head of the proper board of a
profile at the window `[a, a + w]` off the first row, when the proper board has the cuts at `a` and
`a + w + 1`, the child board the cut at `w + 1`, and the selections satisfy the four finite
conditions of `Strip.initialCap_of_windows`.  The last condition set is decidable on a concrete
profile; no cap at a cell window is used.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Compensation SkewRestorationClock.Ribbon SkewRestorationClock.Strip
  Matrix PowerSeries

/-- **`hcap` from the selections.**  `LY` is a board of span `s` with selection `CY`, `IY`, and the
proper board of the profile `P` has the cuts at `a` and `a + (w + 1)`. -/
theorem hcap_of_sel {n : ℕ} (P : Profile n) {s w a : ℕ}
    {LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField} {CY IY : Finset (Fin (s + 1))}
    (hYm : IsPaddedInverse (mulMat s jtSeries) LY CY IY) (h0Y : (0 : Fin (s + 1)) ∉ CY)
    (hw₁ : a + (w + 1) ≤ Prof.span P + 1) (hw₂ : 0 + (w + 1) ≤ s + 1)
    (c1 : IsCut (Prof.properPaddedInverse P) a)
    (c2 : IsCut (Prof.properPaddedInverse P) (a + (w + 1))) (cY : IsCut LY (0 + (w + 1)))
    (hlowC : ∀ c < w + 1, c ∈ posSet (Finset.univ.image (Prof.properCol P)) ↔ c ∈ posSet CY)
    (hlowI : ∀ ρ < w + 1, ρ ∈ posSet (Finset.univ.image (Prof.properRow P)) ↔ ρ ∈ posSet IY)
    (hI : winSel 0 w hw₂ IY ⊆ winSel a w hw₁ (Finset.univ.image (Prof.properRow P)))
    (hC : winSel a w hw₁ (Finset.univ.image (Prof.properCol P)) ⊆
      insert 0 (winSel 0 w hw₂ CY)) :
    InitialCap (Operators.blk (projOp s LY jtSeries) 0 0 (w + 1))
      (Operators.blk (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries) a a (w + 1)) :=
  initialCap_of_windows (Prof.isPaddedInverse_properPaddedInverse P)
    (Prof.properPadded_zero_notMem P) hYm h0Y hw₁ hw₂ c1 c2 cY hlowC hlowI hI hC

end SkewRestorationClock.Cell
