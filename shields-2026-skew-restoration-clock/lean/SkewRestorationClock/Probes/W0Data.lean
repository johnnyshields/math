/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Probes.CoframeZero
import SkewRestorationClock.Probes.P4Final
import SkewRestorationClock.Strip.WordsPairP4W2Setting

/-!
# A width-zero pair: the empty mark on the row `(2)` with the outers `(3,3)/(1)` and `(3,2)`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid» (`lem:private-return`), at `w = 0`.

`w0Mark` is the horizontal empty mark on the row `(2)`: period `p = 2`, width `0`, `W = ∅`.  Its composites with the
outers `srcP4 = (3,3)/(1)` and `matP4 = (3,2)` (equal skew Schur functions, nonribbon, span `4`) are boards of span `8`;
the mate has the single large component `[2, 4]`, the source `[4, 6]`.  The chart of both is `⟨·, w0Mark⟩`; the heights of
the boards are `1,1,2,2,1,1,1,1` and `1,1,1,1,2,2,1,1`.

Here: legality, the row-strip coframe input over `skewOf [4] []`, and the facts used by the readings.

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Strip
  SkewRestorationClock.Domino PowerSeries

/-- The horizontal empty mark on the row `(2)`. -/
def w0Mark : MarkedInner where
  E := skewOf [2] []
  W := ∅
  v := (0, 2)
  case := .a

theorem w0Mark_legal : w0Mark.IsLegal := by decide +kernel
theorem w0Mark_period : w0Mark.period = ((2 : ℕ) : ℤ) := by decide +kernel
theorem w0Mark_width : w0Mark.width = 0 := by decide +kernel

/-- The mate board and its half-turn, the source board. -/
abbrev w0B : Diagram := w0Mark.compose matP4
abbrev w0B' : Diagram := w0Mark.rotate.compose (rotate matP4)
abbrev w0S : Diagram := w0Mark.compose srcP4

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem w0_row_words :
    IsConnectedSkew (skewOf [4] []) ∧ IsConnectedSkew (rotate (skewOf [4] [])) ∧
    (∀ k, 1 ≤ k → k ≤ span (w0Mark.compose (skewOf [4] [])) →
      wordY (w0Mark.compose (skewOf [4] [])) k = 0) ∧
    (∀ k, 1 ≤ k → k ≤ span (w0Mark.rotate.compose (rotate (skewOf [4] []))) →
      wordY (w0Mark.rotate.compose (rotate (skewOf [4] []))) k = 0) ∧
    span (skewOf [4] []) = 4 ∧ (∀ i, 1 ≤ i → i ≤ 4 → wordY (skewOf [4] []) i = 0) ∧
    (∀ k, 1 ≤ k → k ≤ span (w0Mark.rotate.rotate.compose (rotate (rotate (skewOf [4] [])))) →
      wordY (w0Mark.rotate.rotate.compose (rotate (rotate (skewOf [4] [])))) k = 0) ∧
    w0Mark.rotate.W = ∅ := by
  decide +kernel

theorem w0_coframe {A : Diagram} : CoframeOf w0Mark (skewOf [4] []) A 2 :=
  coframeOf_rowStrip_zero w0Mark_legal (by norm_num) w0_row_words.1 rfl rfl w0_row_words.2.2.1
    w0_row_words.2.2.2.1 rfl

theorem w0_coframe_rot {A : Diagram} : CoframeOf w0Mark.rotate (rotate (skewOf [4] [])) A 2 :=
  coframeOf_rowStrip_zero (MarkedInner.isLegal_rotate w0Mark_legal) (by norm_num) w0_row_words.2.1
    rfl rfl w0_row_words.2.2.2.1 w0_row_words.2.2.2.2.2.2.1 w0_row_words.2.2.2.2.2.2.2

end SkewRestorationClock.Probes
