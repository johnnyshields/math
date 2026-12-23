/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinThinCorner.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Windows.BordersWinThinComposite
import SkewRestorationClock.Operators.HeadBlocks
import SkewRestorationClock.Operators.HeadsPairChart

/-!
# The corners of the heads `1` and `4` of the thin composite are nonzero

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`lem:span-head`): a cut head whose window has the selected column `0` and the selected row `w`
spans, and its upper corner is nonzero.

`window_corner_ne_zero`: for a padded inverse with cuts at `a` and `a + (w + 1)`, if the window
selects only the column `0` and only the row `w`, then `blk L a a (w + 1) 0 w ≠ 0` (the left
identity at the column `0` of the window reads `B[0, w] j_w = 1`).

At the composite `thinParentProfile` of `rowFive` over `thinOuter` (`p = 4`, `w = 1`, `M = 5`,
proper columns `{4, 8, 16}`, rows `{5, 13, 17}`), the windows `[4, 5]` and `[16, 17]` select the
column `a` and the row `a + 1` only:

* `thinParent_corner_one`, `thinParent_corner_four`: the plain corners at the heads `1`, `4`;
* `thinParent_turned_corner_one`, `thinParent_turned_corner_four`: the turned corners (the plain
  corner at the reflected head, `corner_blk_antiT`).

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  Matrix PowerSeries

theorem window_corner_ne_zero {m a w : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {C I : Finset (Fin (m + 1))} (hL : IsPaddedInverse (mulMat m jtSeries) L C I)
    (hw : a + (w + 1) ≤ m + 1) (hc1 : IsCut L a) (hc2 : IsCut L (a + (w + 1)))
    (hC : winSel a w hw C = {0}) (hI : winSel a w hw I = {Fin.last w}) :
    blk L a a (w + 1) 0 (Fin.last w) ≠ 0 := by
  have hB := isPaddedInverse_blk hL hw hc1 hc2
  have hB' : IsPaddedInverse (mulMat w jtSeries) (blk L a a (w + 1)) {0} {Fin.last w} := by
    rw [← hC, ← hI]; exact hB
  have e1 := hB'.left 0 (by simp) 0 (by simp)
  intro h
  simp [mulMat, h] at e1

theorem thinParent_win_sel (a : ℕ) (hw : a + (1 + 1) ≤ Prof.span thinParentProfile + 1)
    (hc : a ∈ profCols thinParentProfile) (hr : a + 1 ∈ profRows thinParentProfile)
    (hc' : a + 1 ∉ profCols thinParentProfile) (hr' : a ∉ profRows thinParentProfile) :
    winSel a 1 hw (Finset.univ.image (Prof.properCol thinParentProfile)) = {0} ∧
    winSel a 1 hw (Finset.univ.image (Prof.properRow thinParentProfile)) = {Fin.last 1} := by
  have memC : ∀ k : Fin (Prof.span thinParentProfile + 1),
      k ∈ Finset.univ.image (Prof.properCol thinParentProfile) ↔
        (k : ℕ) ∈ profCols thinParentProfile := fun k =>
    (mem_image_col thinParentProfile k).trans (mem_profCols_iff thinParentProfile k).symm
  have memR : ∀ k : Fin (Prof.span thinParentProfile + 1),
      k ∈ Finset.univ.image (Prof.properRow thinParentProfile) ↔
        (k : ℕ) ∈ profRows thinParentProfile := fun k =>
    (mem_image_row thinParentProfile k).trans (mem_profRows_iff thinParentProfile k).symm
  constructor
  · ext x
    fin_cases x
    · simp [winSel, winEmb, memC, hc]
    · simp [winSel, winEmb, memC, hc']
  · ext x
    fin_cases x
    · simp [winSel, winEmb, memR, hr']
    · simp [winSel, winEmb, memR, hr]

theorem thinParent_corner_one :
    blk (Prof.properPaddedInverse thinParentProfile) 4 4 (1 + 1) 0 (Fin.last 1) ≠ 0 := by
  obtain ⟨PF, u, hm, -, -, hcuts⟩ := Grid.thin_cuts_rowFive
  have c4 := (hcuts 4 (Or.inl rfl)).2.2.1
  have c6 := (hcuts 6 (Or.inr (Or.inl rfl))).2.2.1
  obtain ⟨s1, s2⟩ := thinParent_win_sel 4 (by decide) (by decide) (by decide) (by decide)
    (by decide)
  exact window_corner_ne_zero (Prof.isPaddedInverse_properPaddedInverse thinParentProfile)
    (by decide) c4 c6 s1 s2

theorem thinParent_corner_four :
    blk (Prof.properPaddedInverse thinParentProfile) 16 16 (1 + 1) 0 (Fin.last 1) ≠ 0 := by
  obtain ⟨PF, u, hm, -, -, hcuts⟩ := Grid.thin_cuts_rowFive
  have c16 := (hcuts 16 (Or.inr (Or.inr (Or.inl rfl)))).2.2.1
  have c18 := (hcuts 18 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).2.2.1
  obtain ⟨s1, s2⟩ := thinParent_win_sel 16 (by decide) (by decide) (by decide) (by decide)
    (by decide)
  exact window_corner_ne_zero (Prof.isPaddedInverse_properPaddedInverse thinParentProfile)
    (by decide) c16 c18 s1 s2

/-- The turned corner at the window `16` is the plain corner at the window `4`. -/
theorem thinParent_turned_corner_four :
    blk (antiT (Prof.properPaddedInverse thinParentProfile)) 16 16 (1 + 1) 0 (Fin.last 1) ≠ 0 := by
  rw [corner_blk_antiT (a := 4) (by decide)]
  exact thinParent_corner_one

/-- The turned corner at the window `4` is the plain corner at the window `16`. -/
theorem thinParent_turned_corner_one :
    blk (antiT (Prof.properPaddedInverse thinParentProfile)) 4 4 (1 + 1) 0 (Fin.last 1) ≠ 0 := by
  rw [corner_blk_antiT (a := 16) (by decide)]
  exact thinParent_corner_four

end SkewRestorationClock.Windows
