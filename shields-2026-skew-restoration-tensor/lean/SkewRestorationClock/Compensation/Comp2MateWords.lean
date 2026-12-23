/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2MateWords.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Compensation.Comp2FlagLayout
import SkewRestorationClock.Windows.BordersWinFinal
import SkewRestorationClock.Windows.BordersWinEndSelWords
import SkewRestorationClock.Windows.BordersWinUAgreeCell
import SkewRestorationClock.Cell.CopyTerminal

/-!
# The word conditions of a component from `lem:windows`, and the terminal blocks from them

`lem:windows`, `lem:cell-blocks`, `eq:free-first`: the word conditions `hF`, `hL` of a component
`[d, b]` of the mate `P` (the words of `P` at `d + k` and `b - k` against those at `k` and
`span P - k`, `1 ≤ k < p`) are the hypotheses of `endSelAgree_comp_of_words`, and the content of
`lem:windows` for a `Setting`.

* `mate_words_of_setting`: for a `Setting` of the mate with `ParentCuts` and `ChainSource` (the
  content of `lem:windows`), every component of the occurrence satisfies `hF` and `hL`.
* `terminal_blocks_of_mate_words`: the conclusions of `terminal_blocks_of_endSel` (equal initial
  heads, multipliers and terminal blocks of the proper board of the mate and of the child board)
  with the hypothesis `EndSelAgree` replaced by the word conditions.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Compensation SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Domino SkewRestorationClock.Words Matrix PowerSeries

/-- **The word conditions `hF`, `hL` of every component of a `Setting`'s mate occurrence**, from the
content of `lem:windows` (`ParentCuts`, `ChainSource`). -/
theorem mate_words_of_setting {n₁ n₂ : ℕ} {p w s : ℕ} {f : Lambda} {P₁ : Profile n₁}
    {P₂ : Profile n₂} (S : Setting p w s f P₁ P₂) (hcuts : S.ParentCuts) (hsrc : S.ChainSource)
    {i : ℕ} (hi : i < S.O₂.r) :
    (∀ k, 1 ≤ k → k < p →
      wordX P₂.cells (S.O₂.a (i + 1) + k) = wordX P₂.cells k ∧
        wordY P₂.cells (S.O₂.a (i + 1) + k) = wordY P₂.cells k) ∧
    (∀ k, 1 ≤ k → k < p →
      wordX P₂.cells (S.O₂.e i - k) = wordX P₂.cells (Prof.span P₂ - k) ∧
        wordY P₂.cells (S.O₂.e i - k) = wordY P₂.cells (Prof.span P₂ - k)) := by
  have hI := S.inputsC_of_parentCuts hcuts hsrc
  have U := S.uAgreeBelow_cell hI hi
  have hc := S.O₂.flags.comp i hi
  have hsY : Prof.span (compProfile hc) = S.O₂.e i - S.O₂.a (i + 1) := span_compProfile hc
  have he := S.O₂.e_eq i hi
  have hps : p ≤ s := hcuts.1
  have hpP : p ≤ Prof.span P₂ := hcuts.2.1
  have hpY : p ≤ Prof.span (compProfile hc) := by omega
  have hbP : S.O₂.e i ≤ Prof.span P₂ := by
    have := (posComp_b hc).1
    exact (rows_lt_span P₂ (by simpa [profRows] using this)).le
  refine ⟨fun k hk1 hk2 => ?_, fun k hk1 hk2 => ?_⟩
  · have a := U.words hpY hpP k hk1 hk2
    have t := trailing_window_words P₂ hc (j := k) (by omega)
    exact ⟨t.1.trans a.1, t.2.trans a.2⟩
  · have hpr : p ≤ Prof.span (compProfile hc).rotate := by rw [span_rotate_eq]; exact hpY
    have hpPr : p ≤ Prof.span P₂.rotate := by rw [span_rotate_eq]; exact hpP
    have W := words_eq_of_coeffs (compProfile hc).rotate P₂.rotate hpr hpPr (fun m hm => by
      rw [unitU_rotate, unitU_rotate]; exact U.2 m hm) k hk1 hk2
    rw [wordX_rotate_cells (compProfile hc) (by omega),
      wordX_rotate_cells P₂ (by omega)] at W
    have W2 := W.2
    have W1 := W.1
    rw [wordY_rotate_cells (compProfile hc) (by omega), wordY_rotate_cells P₂ (by omega)] at W2
    have t := trailing_window_words P₂ hc (j := S.O₂.e i - S.O₂.a (i + 1) - k) (by omega)
    have e : S.O₂.a (i + 1) + (S.O₂.e i - S.O₂.a (i + 1) - k) = S.O₂.e i - k := by omega
    rw [e] at t
    rw [hsY] at W1 W2
    exact ⟨t.1.trans W2, t.2.trans W1⟩

/-- **The terminal blocks of the proper board of the mate and of the child board, from the word
conditions** on the first component of the occurrence: `terminal_blocks_of_endSel` with
`EndSelAgree` replaced by `hF`, `hL`. -/
theorem terminal_blocks_of_mate_words {n : ℕ} {P : Profile n} {f : Lambda} {s p w : ℕ}
    (O : ProfileOcc P f s) (hr : 0 < O.r) (hs : p + w = s) (hwp : w < p)
    (hpP : p ≤ Prof.span P) (hH : heightB P.cells w = 1) (hbal : Bal (profRows P) (profCols P) p)
    (hF : ∀ k, 1 ≤ k → k < p →
      wordX P.cells (O.a 1 + k) = wordX P.cells k ∧ wordY P.cells (O.a 1 + k) = wordY P.cells k)
    (hL : ∀ k, 1 ≤ k → k < p →
      wordX P.cells (O.e 0 - k) = wordX P.cells (Prof.span P - k) ∧
        wordY P.cells (O.e 0 - k) = wordY P.cells (Prof.span P - k))
    (cM : IsCut (Prof.properPaddedInverse P) (w + 1))
    (cMT : IsCut (antiT (Prof.properPaddedInverse P)) (w + 1))
    {LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField} {CY IY : Finset (Fin (s + 1))}
    (hY : IsChildBoard O.mate 0 LY CY IY) :
    Operators.blk (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries) 0 0 (w + 1) =
        Operators.blk (projOp s LY jtSeries) 0 0 (w + 1) ∧
      (∀ i, i ≤ w → coeff i (boardW s LY jtSeries) =
        coeff i (boardW (Prof.span P) (Prof.properPaddedInverse P) jtSeries)) ∧
      Operators.blk (projOp (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries) 0 0
          (w + 1) = Operators.blk (projOp s (antiT LY) jtSeries) 0 0 (w + 1) ∧
      Operators.blk (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries)
          (Prof.span P - w) (Prof.span P - w) (w + 1) =
        Operators.blk (projOp s LY jtSeries) p p (w + 1) ∧
      Operators.blk (projOp (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries)
          (Prof.span P - w) (Prof.span P - w) (w + 1) =
        Operators.blk (projOp s (antiT LY) jtSeries) p p (w + 1) := by
  have hc : IsPosComp (profRows P, profCols P) (O.a 1) (O.e 0) := O.flags.comp 0 hr
  have he : O.e 0 = O.a 1 + s := O.e_eq 0 hr
  refine terminal_blocks_of_endSel O hr hs hwp hpP hH hbal ?_ cM cMT hY
  exact endSelAgree_comp_of_words P hc (p := p) (w := p - 1) (by omega) (by omega) (by omega)
    (fun k h1 h2 => hF k h1 (by omega)) (fun k h1 h2 => hL k h1 (by omega))

end SkewRestorationClock.Cell
