/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/UniqFirstInputs.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.HiniRot
import SkewRestorationClock.Cell.UniqCellCountsNoWords
import SkewRestorationClock.Cell.UniqUnitCellNoWords

/-!
# The totals of the mate, as inputs of the chain from the initial blocks

Formalizes `shields-2026-skew-restoration-clock.tex`, «Heads» (`lem:unique-end`) and «Admitting a mark on a
single copy» (`prop:admission`): "Only the total `m + 1` need agree with the owning initial cap at this point."

* `MateTotals`, `MateTotalsUnit`: the plain and the turned initial heads of the mate start a color of span `d`
  (respectively a unit) equally often strictly between `0` and `c = w - d` (respectively `w`), under the
  premise of the branch: the first head of the source starts the color at the local position `0` in exactly one of
  its two reads (respectively the first rows of the two source heads differ at `(0, 0)`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing PowerSeries Matrix SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Windows SkewRestorationClock.Words

/-- **The totals of the mate at a color of span `d`** for board data `D` of the source and the mate: when
the first head of the source starts the color at the local position `0` in exactly one of its two reads and
the first rows of its two reads vanish above `d`, the plain and the turned initial heads of the mate start the color equally often strictly between `0` and `c`. -/
def MateTotals {m w s : ℕ} (D : EnterBoardData m w s) {eF : D.CF ≃ D.IF}
    (heF : ∀ c d : D.CF, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((eF c : Fin (m + 1)) : ℕ) < ((eF d : Fin (m + 1)) : ℕ))
    (hwF' : ∀ c : D.CF, ((c : Fin (m + 1)) : ℕ) ≤ ((eF c : Fin (m + 1)) : ℕ)) (d c : ℕ) : Prop :=
  ∀ (e : D.CH ≃ D.IH)
    (_ : ∀ c d : D.CH, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (_ : ∀ c : D.CH, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)),
    ∀ E : PoleExp, (E.b : ℕ) = d →
      (HeadBoard.ofWindow heF hwF' D.hF D.hws D.cF1 D.cF2).start E.s 0 +
        (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF')
          (board_antiT D.hF D.h0F D.hlastF).1 D.hws D.cG1 D.cG2).start E.s 0 = 1 →
      (∀ y : Fin (w + 1), d < (y : ℕ) →
        (HeadBoard.ofWindow heF hwF' D.hF D.hws D.cF1 D.cF2).L 0 y = 0 ∧
        (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF')
          (board_antiT D.hF D.h0F D.hlastF).1 D.hws D.cG1 D.cG2).L 0 y = 0) →
      ((Finset.Ioo 0 c).filter (· ∈ startsColor e E.s)).card =
        ((Finset.Ioo 0 c).filter (· ∈ startsColor (turnPair e) E.s)).card

/-- **The totals of the mate at units**: when the first rows of the two source heads vanish above `0` and differ at the entry
`(0, 0)`, the plain and the turned initial heads of the mate start a unit equally often strictly between `0`
and `w`. -/
def MateTotalsUnit {m w s : ℕ} (D : EnterBoardData m w s) {eF : D.CF ≃ D.IF}
    (heF : ∀ c d : D.CF, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((eF c : Fin (m + 1)) : ℕ) < ((eF d : Fin (m + 1)) : ℕ))
    (hwF' : ∀ c : D.CF, ((c : Fin (m + 1)) : ℕ) ≤ ((eF c : Fin (m + 1)) : ℕ)) : Prop :=
  ∀ (e : D.CH ≃ D.IH)
    (_ : ∀ c d : D.CH, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (_ : ∀ c : D.CH, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)),
    (∀ y : Fin (w + 1), 0 < (y : ℕ) →
      (HeadBoard.ofWindow heF hwF' D.hF D.hws D.cF1 D.cF2).L 0 y = 0 ∧
      (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF')
        (board_antiT D.hF D.h0F D.hlastF).1 D.hws D.cG1 D.cG2).L 0 y = 0) →
    (HeadBoard.ofWindow heF hwF' D.hF D.hws D.cF1 D.cF2).L 0 0 ≠
      (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF')
        (board_antiT D.hF D.h0F D.hlastF).1 D.hws D.cG1 D.cG2).L 0 0 →
    ((Finset.Ioo 0 w).filter (· ∈ startsColor e 1)).card =
      ((Finset.Ioo 0 w).filter (· ∈ startsColor (turnPair e) 1)).card

end SkewRestorationClock.Cell
