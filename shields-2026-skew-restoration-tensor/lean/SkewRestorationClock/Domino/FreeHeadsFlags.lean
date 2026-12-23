/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/FreeHeadsFlags.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Domino.CellSandwichNoncell
import SkewRestorationClock.Domino.WordCut
import SkewRestorationClock.Ribbon.WindowLists
import SkewRestorationClock.Strip.WordsGrid
import SkewRestorationClock.Windows.BordersWinMateEnds

/-!
# `Cell.FirstHeadBetween` from the proper flags of a profile

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`eq:free-first`) and «Whole components and the two end windows» (`lem:windows`, the free heads).

`Cell.FirstHeadBetween C I a b w` for the proper selections `(C, I)` of a profile reads only the
words of the board at the positions `0, …, span`, hence only the proper flags `(R, Cs)`
(`profRows`, `profCols`).  `FlagsBetween R Cs a b w` is the statement on the flags:

* `x ∈ R → a + x ∈ R` for `x ≤ w` (the initial rows are among the rows of the head);
* `a + x ∈ Cs → x = 0 ∨ x ∈ Cs` for `x ≤ w` (the columns of the head are among the initial
  columns with `0`);
* `b + i ∈ Cs → a + i ∈ Cs` for `i ≤ w` and `b + i ∉ R → a + i ∉ R` for `i < w` (the two caps).

`firstHeadBetween_of_flags` is `Cell.FirstHeadBetween` for every profile `PH` of a translate of `Q`
from `FlagsBetween (profRows Q) (profCols Q) a b w`; at an explicit `Q` the hypothesis is a finite
check.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock SkewRestorationClock.Operators SkewRestorationClock.Words
  SkewRestorationClock.Windows SkewRestorationClock.Ribbon SkewRestorationClock.Strip

/-- **The head `(a, b, w)` lies between its caps, on the flags.** -/
def FlagsBetween (R Cs : Finset ℕ) (a b w : ℕ) : Prop :=
  (∀ x ≤ w, x ∈ R → a + x ∈ R) ∧ (∀ x ≤ w, a + x ∈ Cs → x = 0 ∨ x ∈ Cs) ∧
    (∀ i ≤ w, b + i ∈ Cs → a + i ∈ Cs) ∧ ∀ i < w, b + i ∉ R → a + i ∉ R

instance (R Cs : Finset ℕ) (a b w : ℕ) : Decidable (FlagsBetween R Cs a b w) := by
  unfold FlagsBetween; infer_instance

/-- The words of a profile at the positions `0, …, span` read the proper rows. -/
theorem word_row_iff_mem {n : ℕ} (P : Profile n) {k : ℕ} (hk : k ≤ Prof.span P) :
    (wordX P.cells k = 1 ∧ k ≠ Prof.span P) ↔ k ∈ profRows P := by
  rcases Nat.eq_zero_or_pos k with rfl | h0
  · simp [wordX_zero, profRows_zero_notMem]
  · by_cases hs : k = Prof.span P
    · subst hs
      exact ⟨fun h => absurd rfl h.2, fun h => absurd (rows_lt_span P h) (lt_irrefl _)⟩
    · rw [mem_profRows_iff_word P h0 (by omega)]
      exact ⟨fun h => h.1, fun h => ⟨h, hs⟩⟩

/-- The words of a profile at the positions `0, …, span` read the proper columns. -/
theorem word_col_iff_mem {n : ℕ} (P : Profile n) {k : ℕ} (hk : k ≤ Prof.span P) :
    (wordY P.cells k = 1 ∧ k ≠ 0) ↔ k ∈ profCols P := by
  rcases Nat.eq_zero_or_pos k with rfl | h0
  · exact ⟨fun h => absurd rfl h.2, fun h => absurd (cols_pos P h) (lt_irrefl _)⟩
  · rw [mem_profCols_iff_word P h0]
    exact ⟨fun h => h.1, fun h => ⟨h, by omega⟩⟩

/-- **`Cell.FirstHeadBetween` from the flags of a profile of a translate of `Q`.** -/
theorem firstHeadBetween_of_flags {n r : ℕ} (Q : Profile n) (PH : Profile (r + 1)) (v : ℤ × ℤ)
    (hH : Q.cells = translate v PH.cells) (hsp : Prof.span PH = Prof.span Q) {a b w : ℕ}
    (hbm : b + w = Prof.span PH) (hw0 : 0 + (w + 1) ≤ Prof.span PH + 1)
    (hws : a + (w + 1) ≤ Prof.span PH + 1) (hF : FlagsBetween (profRows Q) (profCols Q) a b w) :
    Cell.FirstHeadBetween (Finset.univ.image (Prof.properCol PH))
      (Finset.univ.image (Prof.properRow PH)) a b w hbm hw0 hws := by
  have hc := Profile.isConnectedSkew_cells PH
  have key : ∀ k, k ≤ Prof.span PH → wordX PH.cells k = wordX Q.cells k ∧
      wordY PH.cells k = wordY Q.cells k := fun k hk => by
    rw [hH]
    have hs : k ≤ span PH.cells := by rw [Prof.span_cells]; exact hk
    exact ⟨(wordX_translate hc v hs).symm, (wordY_translate hc v hs).symm⟩
  have hR : ∀ k, k ≤ Prof.span PH →
      ((wordX PH.cells k = 1 ∧ k ≠ Prof.span PH) ↔ k ∈ profRows Q) := fun k hk => by
    rw [(key k hk).1, hsp]
    exact word_row_iff_mem Q (by omega)
  have hC : ∀ k, k ≤ Prof.span PH → ((wordY PH.cells k = 1 ∧ k ≠ 0) ↔ k ∈ profCols Q) :=
    fun k hk => by
      rw [(key k hk).2]
      exact word_col_iff_mem Q (by omega)
  obtain ⟨f1, f2, f3, f4⟩ := hF
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro x hx
    rw [mem_winSel_rows PH hw0] at hx
    rw [mem_winSel_rows PH hws]
    have hxw := x.isLt
    have h1 := (hR (0 + x) (by omega)).1 hx
    exact (hR (a + x) (by omega)).2 (f1 x (by omega) (by simpa using h1))
  · intro x hx
    rw [mem_winSel_cols PH hws] at hx
    rw [Finset.mem_insert, mem_winSel_cols PH hw0]
    have hxw := x.isLt
    have h1 := (hC (a + x) (by omega)).1 hx
    by_cases hx0 : (x : ℕ) = 0
    · left; exact Fin.ext hx0
    · right
      rcases f2 x (by omega) h1 with h | h
      · exact absurd h hx0
      · exact (hC (0 + x) (by omega)).2 (by simpa using h)
  · intro i hi hmem
    rw [Domino.mem_properCol_iff] at hmem ⊢
    obtain ⟨hy, hne⟩ := hmem
    have hne' : b + i ≠ 0 := fun h => hne (Fin.ext (by simpa using h))
    have h1 := (hC (b + i) (by omega)).1 ⟨by simpa using hy, hne'⟩
    have h2 := (hC (a + i) (by omega)).2 (f3 i (by omega) h1)
    exact ⟨by simpa using h2.1, fun h => h2.2 (by simpa [Fin.ext_iff] using h)⟩
  · intro i hi hmem
    rw [Domino.mem_properRow_iff] at hmem ⊢
    have hb : b + i ∉ profRows Q := by
      intro h
      apply hmem
      have := (hR (b + i) (by omega)).2 h
      exact ⟨by simpa using this.1, fun e => this.2 (by simpa [Fin.ext_iff] using e)⟩
    have ha := f4 i hi hb
    intro h
    apply ha
    exact (hR (a + i) (by omega)).1 ⟨by simpa using h.1, fun e => h.2 (Fin.ext (by simp; omega))⟩

end SkewRestorationClock.Domino
