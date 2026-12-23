/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinTrailing.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Windows.BordersWinWordsComp
import SkewRestorationClock.Windows.BordersWinInnerHeights
import SkewRestorationClock.Grid.ComponentLocalization

/-!
# The window after a cut

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`): the words of the mate on the window that follows a cut.

* `exists_posComp_of_column_cut`: a cut at `d` (`hAt d = 0`) with a column and no row at `d` starts a
  positive component `[d, b]` of the flags of the mate.  So the "trailing component" always exists
  once the position after the cut carries a column; no positivity hypothesis is needed.
* `trailing_window_words`: the words of the mate at `d + j`, `0 ≤ j ≤ b - d`, are those of the
  diagram of the component (`wordsComp_eq` for `j ≥ 1`; the bits at `d` are `(X, Y) = (0, 1)`).
  Hence, if the component carries the private words of `K` (`hK`), the window
  `i p + r`, `w < r < p`, with `d = i p + w + 1`, carries them: the body of `PrivateWindowWords`.

The hypothesis `hK` (the words of `compProfile h` at `j` are those of `K` at `w + 1 + j`) is the
named input for a window after a large interval; it is not derived from the chain.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Words
  SkewRestorationClock.Grid

variable {n : ℕ}

/-- **A cut followed by a column starts a positive component.** -/
theorem exists_posComp_of_column_cut (P : Profile n) {d : ℕ}
    (hd : hAt (profRows P, profCols P) d = 0) (hcol : d ∈ profCols P) (hrow : d ∉ profRows P)
    (hdN : d + 1 ≤ Prof.span P) :
    ∃ b, IsPosComp (profRows P, profCols P) d b ∧ d + 1 ≤ b := by
  have hstep : hAt (profRows P, profCols P) (d + 1) = 1 := by
    rw [hAt_succ, hd]
    simp [step, hcol, hrow]
  obtain ⟨A, B, hAB, hAle, hB⟩ := exists_posComp_of_noCut P (a := d) (b := d + 1) (by omega) hdN
    (fun d' h1 h2 => by
      have : d' = d + 1 := by omega
      rw [this, hstep]; exact one_ne_zero)
  have hA : A = d := by
    by_contra hne
    have hlt : A < d := by omega
    have := hAB.2.2.1 (d - 1) (by omega) (by omega)
    rw [show d - 1 + 1 = d by omega, hd] at this
    exact lt_irrefl _ this
  subst hA
  exact ⟨B, hAB, hB⟩

/-- **The words of the mate on the window after a cut are those of the component that starts
there.** -/
theorem trailing_window_words (P : Profile n) {d b : ℕ}
    (h : IsPosComp (profRows P, profCols P) d b) {j : ℕ} (hj : j ≤ b - d) :
    wordX P.cells (d + j) = wordX (compProfile h).cells j ∧
      wordY P.cells (d + j) = wordY (compProfile h).cells j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · have hb := (posComp_b h).1
    have hbs := rows_lt_span P hb
    have ha := posComp_a h
    have hab := h.1
    have hdpos := cols_pos P ha.1
    rw [Nat.add_zero, wordX_zero, wordY_zero]
    constructor
    · rw [wordX_cells_of_rowAt P hdpos (by omega)]
      have : ¬ RowAt P d := fun hr => ha.2 ((mem_profRows_iff P d).2 hr)
      simp [this]
    · rw [wordY_cells_of_colAt P hdpos]
      have : ColAt P d := (mem_profCols_iff P d).1 ha.1
      simp [this]
  · exact ⟨(wordsComp_eq P h hj1 hj).1.symm, (wordsComp_eq P h hj1 hj).2.symm⟩

/-- **The private words of the window after a cut**, from the words of the trailing component:
if the component `[d, b]`, `d = i p + w + 1`, has the words of `K` at `r - w - 1` for the private
phases `w < r < p` (and `b - d ≥ p - w - 2`), then the mate has the words of `K` at `i p + r`. -/
theorem private_words_of_trailing (P : Profile n) {d b i p w : ℕ}
    (h : IsPosComp (profRows P, profCols P) d b) (hd : d = i * p + w + 1)
    (hbd : p - w - 2 ≤ b - d) {K : Diagram}
    (hK : ∀ r, w < r → r < p →
      wordX (compProfile h).cells (r - w - 1) = wordX K r ∧
        wordY (compProfile h).cells (r - w - 1) = wordY K r) :
    ∀ r, w < r → r < p → wordX P.cells (i * p + r) = wordX K r ∧
      wordY P.cells (i * p + r) = wordY K r := by
  intro r h1 h2
  have e : i * p + r = d + (r - w - 1) := by omega
  rw [e]
  obtain ⟨a, b'⟩ := trailing_window_words P h (j := r - w - 1) (by omega)
  obtain ⟨c, d'⟩ := hK r h1 h2
  exact ⟨a.trans c, b'.trans d'⟩

end SkewRestorationClock.Windows
