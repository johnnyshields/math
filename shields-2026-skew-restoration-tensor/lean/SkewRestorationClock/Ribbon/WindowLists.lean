/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/WindowLists.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Operators.WindowProfile
import SkewRestorationClock.Ribbon.CapTable
import SkewRestorationClock.Domino.WordCut

/-!
# Window selections of a board and the head lists of its words

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`sec:ribbon-outer`, `eq:cap-table`, `eq:suffix`): the row and column lists of the head
`[j p, j p + w]` of the pair of words, and the selected rows and columns of the proper padded
inverse of the diagram in that window.

For the profile `P` (words `X = wordX P.cells`, `Y = wordY P.cells`) the selected rows of the proper
square are the positions `i ≠ span P` with `X_i = 1` and the selected columns the positions `i ≠ 0`
with `Y_i = 1` (`Domino.mem_properRow_iff`, `Domino.mem_properCol_iff`).  Hence, in a window
`[a, a + w]` that avoids the omitted positions, `winSel a w hw (rows)` is `(headLists X Y p w j).1`
and `winSel a w hw (cols)` is `(headLists X Y p w j).2`, as subsets of `ℕ` (`winSel_rows_map`,
`winSel_cols_map`).  The turned board's window is the reflected window of the board
(`mem_winSel_rev`).

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Words

theorem mem_winSel_iff {m : ℕ} {a w : ℕ} (hw : a + (w + 1) ≤ m + 1) (C : Finset (Fin (m + 1)))
    (x : Fin (w + 1)) : x ∈ winSel a w hw C ↔ winEmb a w hw x ∈ C := by
  simp [winSel]

section Profile

variable {n : ℕ} (P : Profile n)

/-- A position of the window is a selected row of the proper square iff its bit in `X` is `1` and
it is not the last position. -/
theorem mem_winSel_rows {a w : ℕ} (hw : a + (w + 1) ≤ Prof.span P + 1) (x : Fin (w + 1)) :
    x ∈ winSel a w hw (Finset.univ.image (Prof.properRow P)) ↔
      wordX P.cells (a + x) = 1 ∧ a + (x : ℕ) ≠ Prof.span P := by
  rw [mem_winSel_iff, Domino.mem_properRow_iff]
  simp only [winEmb, ne_eq, Fin.ext_iff, Fin.val_last]

/-- A position of the window is a selected column of the proper square iff its bit in `Y` is `1`
and it is not position `0`. -/
theorem mem_winSel_cols {a w : ℕ} (hw : a + (w + 1) ≤ Prof.span P + 1) (x : Fin (w + 1)) :
    x ∈ winSel a w hw (Finset.univ.image (Prof.properCol P)) ↔
      wordY P.cells (a + x) = 1 ∧ a + (x : ℕ) ≠ 0 := by
  rw [mem_winSel_iff, Domino.mem_properCol_iff]
  simp only [winEmb, ne_eq, Fin.ext_iff, Fin.val_zero]

/-- **The selected rows of a window are the row list of the head** (window before the last
position). -/
theorem winSel_rows_map {j p w : ℕ} (hw : j * p + (w + 1) ≤ Prof.span P + 1)
    (hlt : j * p + w < Prof.span P) :
    (winSel (j * p) w hw (Finset.univ.image (Prof.properRow P))).map Fin.valEmbedding =
      (headLists (wordX P.cells) (wordY P.cells) p w j).1 := by
  ext r
  simp only [Finset.mem_map, Fin.valEmbedding_apply, headLists, Finset.mem_filter,
    Finset.mem_range]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨h1, -⟩ := (mem_winSel_rows P hw x).mp hx
    exact ⟨x.2, h1⟩
  · rintro ⟨hr, h1⟩
    refine ⟨⟨r, hr⟩, (mem_winSel_rows P hw _).mpr ⟨h1, by simp only; omega⟩, rfl⟩

/-- **The selected columns of a window are the column list of the head** (window after position
`0`). -/
theorem winSel_cols_map {j p w : ℕ} (hw : j * p + (w + 1) ≤ Prof.span P + 1)
    (hpos : 0 < j * p) :
    (winSel (j * p) w hw (Finset.univ.image (Prof.properCol P))).map Fin.valEmbedding =
      (headLists (wordX P.cells) (wordY P.cells) p w j).2 := by
  ext r
  simp only [Finset.mem_map, Fin.valEmbedding_apply, headLists, Finset.mem_filter,
    Finset.mem_range]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨h1, -⟩ := (mem_winSel_cols P hw x).mp hx
    exact ⟨x.2, h1⟩
  · rintro ⟨hr, h1⟩
    refine ⟨⟨r, hr⟩, (mem_winSel_cols P hw _).mpr ⟨h1, by simp only; omega⟩, rfl⟩

/-- **The initial head.**  In the window `[0, w]` the selected columns are the column list of the
head without position `0`. -/
theorem winSel_cols_map_zero {p w : ℕ} (hw : 0 + (w + 1) ≤ Prof.span P + 1) :
    (winSel 0 w hw (Finset.univ.image (Prof.properCol P))).map Fin.valEmbedding =
      ((headLists (wordX P.cells) (wordY P.cells) p w 0).2).erase 0 := by
  ext r
  simp only [Finset.mem_map, Fin.valEmbedding_apply, headLists, Finset.mem_filter,
    Finset.mem_range, Finset.mem_erase, zero_mul, zero_add]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨h1, h2⟩ := (mem_winSel_cols P hw x).mp hx
    exact ⟨by simpa using h2, x.2, by simpa using h1⟩
  · rintro ⟨hr0, hr, h1⟩
    refine ⟨⟨r, hr⟩, (mem_winSel_cols P hw _).mpr ⟨by simpa using h1, by simpa using hr0⟩, rfl⟩

end Profile

/-- The window of the turned selection is the reflected window of the selection. -/
theorem mem_winSel_rev {m : ℕ} {a w : ℕ} (hw : a + (w + 1) ≤ m + 1)
    (hw' : (m + 1 - (a + (w + 1))) + (w + 1) ≤ m + 1) (S : Finset (Fin (m + 1)))
    (x : Fin (w + 1)) :
    x ∈ winSel a w hw (S.map Fin.revPerm.toEmbedding) ↔
      Fin.rev x ∈ winSel (m + 1 - (a + (w + 1))) w hw' S := by
  rw [mem_winSel_iff, mem_winSel_iff, Finset.mem_map_equiv]
  have : (Fin.revPerm.symm (winEmb a w hw x) : Fin (m + 1)) =
      winEmb (m + 1 - (a + (w + 1))) w hw' (Fin.rev x) := by
    apply Fin.ext
    simp only [Fin.revPerm_symm, Fin.revPerm_apply, winEmb, Fin.val_rev]
    omega
  rw [this]

end SkewRestorationClock.Ribbon
