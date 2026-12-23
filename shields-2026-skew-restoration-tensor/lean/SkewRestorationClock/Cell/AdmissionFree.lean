/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/AdmissionFree.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Compensation.Comp2HeadToCell
import SkewRestorationClock.Cell.AdmitMate

/-!
# `prop:admission`, the case of two free first heads, from `FirstHeadBetween` of the mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`sec:cell`, `prop:admission`): "It suffices that the first internal head in one read lie between
its actual caps. [...] `lem:admit-test` constructs the mark."

`admission_of_firstHeadBetween`: for a mate profile `Pm` and the cell `K = Q.cells` (span `p + w`)
with the proper cuts of `K` after `w` and before `p`, the two windows of `lem:windows` (the first
`w + 1` words of the mate are those of `K`; the last `w + 1` words of the mate are the last `w + 1`
of `K`) and `FirstHeadBetween` of the proper selections of the mate at the head `a` and the
terminal window `b`, the diagram `K` is the inner of a legal mark of pitch `p` and width `w`.  The
translation `FirstHeadBetween → TerminalInInitial` is `terminalInInitial_of_firstHeadBetween`
(proved, `Compensation/Comp2HeadToCell`), and `lem:admit-test` is `admit_test`; neither is an input.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Words

theorem admission_of_firstHeadBetween {n k : ℕ} (Pm : Profile n) (Q : Profile k) (hk : 1 ≤ k)
    {a b p w : ℕ} (hp : 2 ≤ p) (hw : w < p) (hb1 : 1 ≤ b) (hbm : b + w = Prof.span Pm)
    (hw0 : 0 + (w + 1) ≤ Prof.span Pm + 1) (hws : a + (w + 1) ≤ Prof.span Pm + 1)
    (hFH : FirstHeadBetween (Finset.univ.image (Prof.properCol Pm))
      (Finset.univ.image (Prof.properRow Pm)) a b w hbm hw0 hws)
    (hconn : IsConnectedSkew Q.cells) (hspan : Prof.span Q = p + w)
    (c0 : IsCut (Prof.properPaddedInverse Q) (w + 1)) (cp : IsCut (Prof.properPaddedInverse Q) p)
    (hini : ∀ j, j ≤ w → wordX Pm.cells j = wordX Q.cells j ∧ wordY Pm.cells j = wordY Q.cells j)
    (hterm : ∀ j, j ≤ w →
      wordX Pm.cells (b + j) = wordX Q.cells (p + j) ∧
        wordY Pm.cells (b + j) = wordY Q.cells (p + j)) :
    AdmitsLegalMark p w Q.cells := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
  have hHw : heightB Q.cells w = 1 := by
    simpa using Operators.height_of_isCut Q (q := w + 1) (by omega) (by omega) c0
  have hHp : heightB Q.cells (p - 1) = 1 :=
    Operators.height_of_isCut Q (q := p) (by omega) (by omega) cp
  exact admitsLegalMark_of_inclusion hconn hp hw (by rw [← hspan]; exact Prof.span_cells (P := Q))
    hHw hHp (terminalInInitial_of_firstHeadBetween Pm Q hb1 hbm hw0 hws hFH hspan hini hterm)

open SkewRestorationClock.Windows SkewRestorationClock.Ribbon SkewRestorationClock.Strip in
/-- **Instance: the cell of the `N = 20` pair**, from `FirstHeadBetween` of the mate at the head `1`
(`pairMate_firstHeadBetween_one`), the two windows of the cell `[6, 11]` and the cut at `3`. -/
theorem pairCell_admits_of_firstHead : AdmitsLegalMark 3 2 pairCell.cells := by
  have hsp : Prof.span pairMate = 20 := pairMate_span
  have hbm : 6 * 3 + 2 = Prof.span pairMate := by omega
  have hw0 : 0 + (2 + 1) ≤ Prof.span pairMate + 1 := by omega
  have hws : 1 * 3 + (2 + 1) ≤ Prof.span pairMate + 1 := by omega
  have hFH := Ribbon.pairMate_firstHeadBetween_one pairMate 0 (by simp [translate_zero]) hw0 hws hbm
  obtain ⟨hF, -, -, -⟩ := Ribbon.pairMate_words_checks
  have tw : ∀ j, j ≤ 5 → wordX pairMate.cells (6 + j) = wordX pairCell.cells j ∧
      wordY pairMate.cells (6 + j) = wordY pairCell.cells j := fun j hj =>
    trailing_window_words pairMate pairMate_comp1 (j := j) (by norm_num; omega)
  have c3 : IsCut (Prof.properPaddedInverse pairCell) 3 :=
    isCut_properPadded_generic pairCell (by norm_num) (by rw [pairCell_span]; norm_num)
      (by simpa using pairCell_heights)
  refine admission_of_firstHeadBetween pairMate pairCell (by rw [pairMate_cols]; decide +kernel) (a := 1 * 3) (b := 6 * 3) (p := 3) (w := 2)
    (by norm_num) (by norm_num) (by norm_num) hbm.symm hw0 hws hFH
    pairCell.isConnectedSkew_cells pairCell_span c3 c3 ?_ ?_
  · intro j hj
    interval_cases j
    · rw [wordX_zero, wordX_zero, wordY_zero, wordY_zero]; exact ⟨rfl, rfl⟩
    · have h := hF 1 (by norm_num) (by norm_num)
      have h2 := tw 1 (by norm_num)
      exact ⟨h.1.symm.trans h2.1, h.2.symm.trans h2.2⟩
    · have h := hF 2 (by norm_num) (by norm_num)
      have h2 := tw 2 (by norm_num)
      exact ⟨h.1.symm.trans h2.1, h.2.symm.trans h2.2⟩
  · intro j hj
    have h2 := tw (3 + j) (by omega)
    have e : 6 + (3 + j) = 9 + j := by omega
    rw [e] at h2
    rw [← h2.1, ← h2.2]
    interval_cases j
    · simp (disch := omega) only [Ribbon.pairMate_wordX_eq, Ribbon.pairMate_wordY_eq, pairMate_rows,
        pairMate_cols]
      decide
    · simp (disch := omega) only [Ribbon.pairMate_wordX_eq, Ribbon.pairMate_wordY_eq, pairMate_rows,
        pairMate_cols]
      decide
    · obtain ⟨h20x, h20y⟩ := pairMate_word20
      have e1 : 6 * 3 + 2 = 20 := by norm_num
      rw [e1, h20x, h20y]
      simp (disch := omega) only [Ribbon.pairMate_wordX_eq, Ribbon.pairMate_wordY_eq, pairMate_rows,
        pairMate_cols]
      decide

end SkewRestorationClock.Cell
