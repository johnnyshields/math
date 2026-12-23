/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Strip.WordsPairN20

/-!
# `pairMark` and the chart figure are transposes of each other

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`).

* `pairMark_E_transpose`: the inner `(3,2,2)/(1)` of `pairMark` is the transpose of the inner of
  `chartFigureInner`, up to the translation `(2, 0)`.
* `transpose_pair_src`, `transpose_pair_mat`: the transpose of the composite `pairMark ∘ D` is the
  translate by `(-2, -1)` of the composite `chartFigureInner ∘ D'`, where `D'` is the other outer
  (`srcOuter` and `matOuter` swapped).  The marks themselves are not transposes of each other
  (the sets `W` and the displacements differ); the equality is one of the composites.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing

/-- The inner of `pairMark` is the transpose of the chart-figure inner, up to a translation. -/
theorem pairMark_E_transpose :
    SkewGluing.transpose pairMark.E = translate (2, 0) chartFigureInner.E := by
  decide +kernel

/-- `(pairMark ∘ srcOuter)ᵀ` is a translate of `chartFigureInner ∘ matOuter`. -/
theorem transpose_pair_src :
    SkewGluing.transpose (pairMark.compose srcOuter) =
      translate (-2, -1) (chartFigureInner.compose matOuter) := by
  decide +kernel

/-- `(pairMark ∘ matOuter)ᵀ` is a translate of `chartFigureInner ∘ srcOuter`. -/
theorem transpose_pair_mat :
    SkewGluing.transpose (pairMark.compose matOuter) =
      translate (-2, -1) (chartFigureInner.compose srcOuter) := by
  decide +kernel

end SkewRestorationClock.Strip
