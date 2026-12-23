/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Grid.NativeThinHead
import SkewRestorationClock.Windows.BordersWinThinLower

/-!
# Native thin heads at the thin composite

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`lem:span-head`) and «Compensated inputs and the last column» (`lem:native-pair`).

`windowRowsAgree_of_equation`: if `blk P s s - blk P 0 0 = e ⊗ (row 0 of blk P s s)`, the rows
`i ≥ 1` of the two blocks agree.  `thinParent_windowRowsAgree`: the conclusion of `NativeThinHead`
at the chart `(rowFive, thinOuter)` with the composite as the mate, at its thin heads `1` and `4`,
in both readings, from `thinParent_span_head`.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Operators PowerSeries Matrix SkewRestorationClock.Grid
  SkewRestorationClock.Windows

theorem windowRowsAgree_of_equation {m w s : ℕ}
    {LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (h : blk (projOp m LH jtSeries) s s (w + 1) - blk (projOp m LH jtSeries) 0 0 (w + 1) =
      Matrix.vecMulVec (coeffVec w (1 : LambdaField⟦X⟧))
        (blk (projOp m LH jtSeries) s s (w + 1) 0)) :
    WindowRowsAgree w s LH := by
  intro i j hi
  have e := congrFun (congrFun h i) j
  have hi0 : (i : ℕ) ≠ 0 := by omega
  simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, coeffVec, coeff_one, hi0, ite_false,
    zero_mul] at e
  exact sub_eq_zero.mp e

/-- **`NativeThinHead` at `(rowFive, thinOuter)` with the composite as the mate**, at the thin
heads `1` and `4`: the plain window `4 j` and the turned window `(4 + 1 - j) 4`. -/
theorem thinParent_windowRowsAgree {j : ℕ} (hj : j = 1 ∨ j = 4) :
    WindowRowsAgree (Chart.mk thinOuter rowFive).ω.width (j * 4)
        (Prof.properPaddedInverse thinParentProfile) ∧
      WindowRowsAgree (Chart.mk thinOuter rowFive).ω.width ((4 + 1 - j) * 4)
        (antiT (Prof.properPaddedInverse thinParentProfile)) :=
  ⟨windowRowsAgree_of_equation (thinParent_span_head hj).1,
    windowRowsAgree_of_equation (thinParent_span_head (t := 4 + 1 - j) (by omega)).2⟩

end SkewRestorationClock.Ribbon
