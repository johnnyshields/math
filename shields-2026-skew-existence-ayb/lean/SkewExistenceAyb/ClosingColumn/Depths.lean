/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# The two depths

`eq:two-depths`, inside `subsec:column-law`: a discrepancy at a retained interior of the free head
has its row at depth at least `J` below the opening and its column at depth at least `J` before
the closing.

`Δ i j` is the difference of the individual entries at relative position `(i, j)` and `Δ'` the
same on the turned words.  The two inputs are: a row which vanishes on the closing column `c`
vanishes on the whole retained rectangle (the retained rank at the column is one), and turning
takes a nonzero entry at `(i, j)` to a nonzero entry at `(c - j, c - i)`.
-/

namespace SkewExistenceAyb.ClosingColumn

variable {K : Type*} [Zero K] {Δ Δ' : ℤ → ℤ → K} {c J : ℤ}

/-- The row bound: if the closing column vanishes on the rows `0 < y < J` and controls each row,
a nonzero entry has row at least `J`. -/
theorem le_row_of_column (row : ∀ i j, 0 < i → j < c → Δ i c = 0 → Δ i j = 0)
    (least : ∀ y, 0 < y → y < J → Δ y c = 0) {i j : ℤ} (hi : 0 < i) (hj : j < c)
    (h : Δ i j ≠ 0) : J ≤ i :=
  not_lt.1 fun hlt => h (row i j hi hj (least i hi hlt))

/-- **`eq:two-depths`.**  With `J` below every nonzero row of the closing column in both
orientations, a discrepancy at `0 < i`, `j < c` has `J ≤ i` and `J ≤ c - j`. -/
theorem two_depths (row : ∀ i j, 0 < i → j < c → Δ i c = 0 → Δ i j = 0)
    (row' : ∀ i j, 0 < i → j < c → Δ' i c = 0 → Δ' i j = 0)
    (least : ∀ y, 0 < y → y < J → Δ y c = 0) (least' : ∀ y, 0 < y → y < J → Δ' y c = 0)
    (turn : ∀ i j, 0 < i → j < c → Δ i j ≠ 0 → Δ' (c - j) (c - i) ≠ 0) :
    ∀ i j, 0 < i → j < c → Δ i j ≠ 0 → J ≤ i ∧ J ≤ c - j := by
  intro i j hi hj h
  exact ⟨le_row_of_column row least hi hj h,
    le_row_of_column row' least' (by omega) (by omega) (turn i j hi hj h)⟩

end SkewExistenceAyb.ClosingColumn
