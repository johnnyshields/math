/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Grid.FreeActionNativeEnd
import SkewRestorationClock.Grid.FreeActionT2Chain
import SkewRestorationClock.Grid.FreeActionHeightsT2

/-!
# The exchanged `T2` pair: the free head `1` opposite the end of a component of span `2`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`, second sentence).

`t2_free_native` is `lem_free_action_native_of_end` for the chart source `t2Mate` (chart
`t2SwapChart`, `p = 3`, `w = 2`, `M = 5`), the mate `t2Src`, the positive component `[6, 14]`
(`l = 2`, `B - A = 2 p + w`), the free head `1` and its mirror `4 = a₀ + l`: a covered head that is the
end of a component with `l = 2`, outside the one-cell case.  Every hypothesis is a theorem; the
positive rows of the turned head are not assumed.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Cell SkewRestorationClock.Domino

theorem t2_free_native : FreeNative t2Src t2SwapChart.ω 3 5 1 :=
  lem_free_action_native_of_end (r := 7) (p := 3) (w := 2) (M := 5) (a := 1) (a₀ := 2) (l := 2)
    (P₁ := t2Mate) (P₂ := t2Src) t2Schur t2SwapChart_proper t2SwapChart_chartOf
    t2SwapChart_facts.1 t2SwapChart_facts.2.1 t2SwapChart_facts.2.2 (A := 6) (B := 14) t2Src_comp
    (by norm_num) (Or.inl rfl) t2Src_hIH t2Src_hKwin (fun a₀ l h => t2Src_head1_free a₀ l h)
    (fun h => absurd h (by norm_num)) ⟨6, 14, t2Src_comp, by norm_num, by norm_num, by norm_num⟩
    (by norm_num)

end SkewRestorationClock.Grid
