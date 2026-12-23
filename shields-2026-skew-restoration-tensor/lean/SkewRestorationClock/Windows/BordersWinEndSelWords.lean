/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinEndSelWords.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Windows.BordersWinInnerHeights

/-!
# The end selections from the words of the first and last windows

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`): "Their supports give the actual directed windows by the coframe coordinates."

`endSelAgree_of_words` is the converse of `EndSelAgree.words_first`/`words_last`: the selected
columns and rows of the proper boards of two profiles agree in the first and last `w` positions
(and in those of the half-turn) as soon as the words of their diagrams do
(`wordY_cells_of_colAt`, `wordX_cells_of_rowAt`, `colAt_span_sub`, `rowAt_span_sub`).
`endSelAgree_comp_of_words` is the form for a positive component `[d, b]` of the mate against the
mate: the words of the mate at `d + k` and `b - k` against those at `k` and `span - k`.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Words
  SkewRestorationClock.Domino SkewRestorationClock.Strip

open scoped Classical

variable {n n' : ℕ}

/-- **`EndSelAgree` from the words of the first and last `w` positions.** -/
theorem endSelAgree_of_words (Q : Profile n) (P : Profile n') {w : ℕ}
    (hwQ : w < Prof.span Q) (hwP : w < Prof.span P)
    (hf : ∀ k, 1 ≤ k → k ≤ w →
      wordX Q.cells k = wordX P.cells k ∧ wordY Q.cells k = wordY P.cells k)
    (hl : ∀ k, 1 ≤ k → k ≤ w →
      wordX Q.cells (Prof.span Q - k) = wordX P.cells (Prof.span P - k) ∧
        wordY Q.cells (Prof.span Q - k) = wordY P.cells (Prof.span P - k)) :
    EndSelAgree Q P w where
  col k h1 h2 := by
    have hy := (hf k h1 h2).2
    rw [wordY_cells_of_colAt Q h1, wordY_cells_of_colAt P h1] at hy
    exact iff_of_ite_eq hy
  row k h1 h2 := by
    have hx := (hf k h1 h2).1
    rw [wordX_cells_of_rowAt Q h1 (by omega), wordX_cells_of_rowAt P h1 (by omega)] at hx
    exact iff_of_ite_eq hx
  colR k h1 h2 := by
    have hx := (hl k h1 h2).1
    rw [wordX_cells_of_rowAt Q (by omega) (by omega),
      wordX_cells_of_rowAt P (by omega) (by omega)] at hx
    exact (rowAt_span_sub (by omega)).symm.trans ((iff_of_ite_eq hx).trans (rowAt_span_sub (by omega)))
  rowR k h1 h2 := by
    have hy := (hl k h1 h2).2
    rw [wordY_cells_of_colAt Q (by omega), wordY_cells_of_colAt P (by omega)] at hy
    exact (colAt_span_sub (by omega)).symm.trans ((iff_of_ite_eq hy).trans (colAt_span_sub (by omega)))

/-- **A positive component of the mate against the mate**, from the words: if the words of the
mate at `d + k` and `b - k` are those at `k` and `span - k` for `1 ≤ k ≤ w`, `w < p ≤ b - d`, then
the component `compProfile h` has the end selections of the mate. -/
theorem endSelAgree_comp_of_words (P : Profile n) {d b p w : ℕ}
    (h : IsPosComp (profRows P, profCols P) d b) (hwp : w < p) (hpb : p ≤ b - d)
    (hwP : w < Prof.span P)
    (hF : ∀ k, 1 ≤ k → k ≤ w →
      wordX P.cells (d + k) = wordX P.cells k ∧ wordY P.cells (d + k) = wordY P.cells k)
    (hL : ∀ k, 1 ≤ k → k ≤ w →
      wordX P.cells (b - k) = wordX P.cells (Prof.span P - k) ∧
        wordY P.cells (b - k) = wordY P.cells (Prof.span P - k)) :
    EndSelAgree (compProfile h) P w := by
  have hsp : Prof.span (compProfile h) = b - d := span_compProfile h
  refine endSelAgree_of_words (compProfile h) P (by omega) hwP (fun k h1 h2 => ?_)
    (fun k h1 h2 => ?_)
  · have a := wordsComp_eq P h (j := k) h1 (by omega)
    have b' := hF k h1 h2
    exact ⟨a.1.trans b'.1, a.2.trans b'.2⟩
  · rw [hsp]
    have a := wordsComp_eq P h (j := b - d - k) (by omega) (by omega)
    have e : d + (b - d - k) = b - k := by omega
    rw [e] at a
    have b' := hL k h1 h2
    exact ⟨a.1.trans b'.1, a.2.trans b'.2⟩

end SkewRestorationClock.Windows
