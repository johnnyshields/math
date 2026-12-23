/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Windows.BordersWinB20Body
import SkewRestorationClock.Windows.BordersWinCompositeSupport

/-!
# Spanning heads are neutral steps, at the pair mates

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`lem:native-pair`): "a doubly free pair with a spanning member is native in both readings".

A neutral step is a head with `x_j = y_j` in `eq:ports` (sec:heads, before `lem:include`); its
lists are one of the two neutral choices `slotHead cs s t R C 0 0`, `slotHead cs s t R C 1 1`
(`capTable_*`).  For a composite mate with outer `A`, the head `j` is `slotHead` at the outer bits
`(x_j, y_j) = (wordX A j, wordY A j)` (`blockHead_eq`), so a head is native exactly when it is a
neutral step.  `SpanningNeutral P A p w M`: every head `j < M` that is a positive component
`[j p, j p + w]` of the flags of `P` has `wordX A j = wordY A j`.  It is checked, by
`decide +kernel` on the explicit flags, at the mates of `m6`, `n6`, `p3`, `q4`, `p4`, `p4Flip`,
`b20` and the `N = 20` pair; no head fails.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Words
  SkewRestorationClock.Strip SkewRestorationClock.Cell

/-- Every head that spans (is a positive component `[j p, j p + w]` of the flags) is a neutral step
of the outer. -/
def SpanningNeutral {n : ℕ} (P : Profile n) (A : Diagram) (p w M : ℕ) : Prop :=
  ∀ j < M, PosCompB (profRows P) (profCols P) (j * p) (j * p + w) → wordX A j = wordY A j

set_option synthInstance.maxSize 1024 in
instance {n : ℕ} (P : Profile n) (A : Diagram) (p w M : ℕ) : Decidable (SpanningNeutral P A p w M) := by
  unfold SpanningNeutral; infer_instance

theorem m6_spanningNeutral : SpanningNeutral m6Mate m6MateOuter 4 1 6 := by
  unfold SpanningNeutral; rw [m6Mate_rows, m6Mate_cols]; decide +kernel

theorem n6_spanningNeutral : SpanningNeutral n6Mate m6MateOuter 4 2 6 := by
  unfold SpanningNeutral; rw [n6Mate_rows, n6Mate_cols]; decide +kernel

theorem p3_spanningNeutral : SpanningNeutral p3Mate matP3A 3 1 7 := by
  unfold SpanningNeutral; rw [p3Mate_rows, p3Mate_cols]; decide +kernel

theorem q4_spanningNeutral : SpanningNeutral q4Mate matP4 4 2 4 := by
  unfold SpanningNeutral; rw [q4Mate_rows, q4Mate_cols]; decide +kernel

theorem p4_spanningNeutral : SpanningNeutral p4Mate p4OuterM 4 1 4 := by
  unfold SpanningNeutral; rw [p4Mate_rows, p4Mate_cols]; decide +kernel

theorem p4Flip_spanningNeutral : SpanningNeutral p4Src p4OuterS 4 1 4 := by
  unfold SpanningNeutral; rw [p4Src_rows, p4Src_cols]; decide +kernel

theorem b20_spanningNeutral : SpanningNeutral b20Mate b20OuterM 3 2 6 := by
  unfold SpanningNeutral; rw [b20Mate_rows, b20Mate_cols]; decide +kernel

theorem pair20_spanningNeutral : SpanningNeutral pairMate matOuter 3 2 6 := by
  unfold SpanningNeutral; rw [pairMate_rows, pairMate_cols]; decide +kernel

end SkewRestorationClock.Windows
