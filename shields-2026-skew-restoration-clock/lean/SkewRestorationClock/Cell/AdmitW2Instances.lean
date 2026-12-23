/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.Admission

/-!
# Width-two cells with and without a legal mark

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`sec:cell`, `lem:admit-test`, `prop:admission`) at pitch `p = 3`, width `w = 2` on two cells with
the private singletons `H_K(2) = 1`.

`cellYes` is the inner of a legal mark (`admits_w2_p3_yes`) and its terminal head support lies in
the initial one (`terminalInInitial_w2_p3_yes`).  `cellNo`, the hook `(3, 1, 1)`, has the same
height `H_K(2) = 1` (`heights_w2_p3`) but the support inclusion fails there
(`not_terminalInInitial_w2_p3_no`), and no candidate mark is legal (`no_candidate_w2_p3_no`): the
candidates have `W` a sublist of the cells on the two lowest diagonals and `v = ne K - x` with
`x ∈ W`, which contains every mark of width two with `sw K ∈ W` and `ne K ∈ W + v`.  This is a
finite check over the candidate list, not a proof of `¬ AdmitsLegalMark 3 2 cellNo`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Words

/-- The marks with lower copy a sublist `W` of the cells `L` and `v = ne K - x`, `x ∈ W`. -/
def candidateMarks (K : Diagram) (L : List (ℤ × ℤ)) : List MarkedInner :=
  L.sublists.flatMap fun Wl =>
    Wl.flatMap fun x => [AttachCase.a, .b, .c, .d].map fun cs =>
      MarkedInner.mk K Wl.toFinset (ne K - x) cs

/-- The skew diagram `(3, 2, 2) / (1)`. -/
def cellYes : Diagram := {(0, 1), (0, 2), (1, 0), (1, 1), (2, 0), (2, 1)}

/-- The hook `(3, 1, 1)`. -/
def cellNo : Diagram := {(0, 0), (0, 1), (0, 2), (1, 0), (2, 0)}

/-- A legal mark of pitch `3` and width `2` with inner `cellYes`. -/
def markYes : MarkedInner := ⟨cellYes, {(2, 0), (2, 1)}, (-2, 1), .b⟩

theorem admits_w2_p3_yes : AdmitsLegalMark 3 2 cellYes :=
  ⟨markYes, by decide +kernel, by decide +kernel, by decide +kernel, 0, by decide +kernel⟩

theorem terminalInInitial_w2_p3_yes : TerminalInInitial 3 2 cellYes := by
  intro ℓ r hr
  cases ℓ <;> interval_cases r <;> decide +kernel

theorem heights_w2_p3 (K : Diagram) (hK : K = cellYes ∨ K = cellNo) :
    wordHeight (wordX K) (wordY K) 2 = 1 := by
  rcases hK with rfl | rfl <;> decide +kernel

theorem no_candidate_w2_p3_no :
    ∀ ω ∈ candidateMarks cellNo [(2, 0), (1, 0)],
      ¬ (ω.width = 2 ∧ ω.period = 3 ∧ ω.IsLegal) := by
  decide +kernel

theorem not_terminalInInitial_w2_p3_no : ¬ TerminalInInitial 3 2 cellNo := by
  intro h
  have := h .X 1 (by decide)
  revert this
  decide +kernel

end SkewRestorationClock.Cell
