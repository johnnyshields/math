/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/FreeStopIni.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.FreeStopCorner
import SkewRestorationClock.Cell.TwoStartsPaperAux
import SkewRestorationClock.Operators.HeadsInitBlock
import SkewRestorationClock.Cell.TwoStartsKFlags

/-!
# The initial heads of the source and of the mate agree, from the end windows

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`lem:free-stop`: "On the source only first-row modifications occur"; the references `A_±` are the
initial heads of the mate, and those of the source differ from them only in the first row), with
`lem:windows` (the first and last `p`-diagonal windows of the mate are those of `K`, and the source
begins and ends with copies of the inner).

`hini_of_window_words`: if the first `w + 1` words of the source and of the mate agree, and so do
the
last `w + 1`, the initial blocks of the projections of the proper boards agree in the plain read
(`hiniP`: the first window) and in the turned read (`hiniM`: the last window, reflected).  This is
the
orientation the paper uses: the mate begins and ends as the source does.  For a mate that is the
half-turn of the source the first window of the mate is the reflected last window of the source, and
`hiniP` is false in general.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing PowerSeries Matrix SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Windows SkewRestorationClock.Words

theorem hini_of_window_words {n n' : ℕ} (P₁ : Profile n) (P₂ : Profile n') {w : ℕ}
    (hspan : Prof.span P₂ = Prof.span P₁) (hw : w ≤ Prof.span P₁)
    (cF : IsCut (Prof.properPaddedInverse P₁) (w + 1))
    (cFT : IsCut (antiT (Prof.properPaddedInverse P₁)) (w + 1))
    (cH : IsCut (castBoard P₂ hspan) (w + 1))
    (cHT : IsCut (antiT (castBoard P₂ hspan)) (w + 1))
    (hwF : ∀ j, j ≤ w → wordX P₁.cells j = wordX P₂.cells j ∧ wordY P₁.cells j = wordY P₂.cells j)
    (hwL : ∀ j, j ≤ w → wordX P₁.cells (Prof.span P₁ - j) = wordX P₂.cells (Prof.span P₂ - j) ∧
      wordY P₁.cells (Prof.span P₁ - j) = wordY P₂.cells (Prof.span P₂ - j)) :
    Operators.blk (projOp (Prof.span P₁) (Prof.properPaddedInverse P₁) jtSeries) 0 0 (w + 1) =
      Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) 0 0 (w + 1) ∧
    Operators.blk (projOp (Prof.span P₁) (antiT (Prof.properPaddedInverse P₁)) jtSeries) 0 0
        (w + 1) =
      Operators.blk (projOp (Prof.span P₁) (antiT (castBoard P₂ hspan)) jtSeries) 0 0 (w + 1) := by
  have hw0 : 0 + (w + 1) ≤ Prof.span P₁ + 1 := by omega
  have hF := Prof.isPaddedInverse_properPaddedInverse P₁
  have hH := castBoard_padded P₂ hspan
  have hF' := Windows.isPaddedInverse_antiT (H := (jtSeries : LambdaField⟦X⟧)) hF
  have hH' := Windows.isPaddedInverse_antiT (H := (jtSeries : LambdaField⟦X⟧)) hH
  have colsF : ∀ x, x ≤ w → (x ∈ profCols P₁ ↔ x ∈ profCols P₂) := fun x hx =>
    col_flag_of_word P₁ P₂ x x (by omega) (by omega) (hwF x hx).2 Iff.rfl
  have rowsF : ∀ x, x ≤ w → (x ∈ profRows P₁ ↔ x ∈ profRows P₂) := fun x hx =>
    row_flag_of_word P₁ P₂ x x (by omega) (by omega) (hwF x hx).1
      ⟨fun h => by omega, fun h => by omega⟩
  have colsL : ∀ x, x ≤ w → (Prof.span P₁ - x ∈ profCols P₁ ↔ Prof.span P₁ - x ∈ profCols P₂) :=
    fun x hx => by
      have := col_flag_of_word P₁ P₂ (Prof.span P₁ - x) (Prof.span P₂ - x) (by omega) (by omega)
        (hwL x hx).2 ⟨fun h => by omega, fun h => by omega⟩
      rwa [hspan] at this
  have rowsL : ∀ x, x ≤ w → (Prof.span P₁ - x ∈ profRows P₁ ↔ Prof.span P₁ - x ∈ profRows P₂) :=
    fun x hx => by
      have := row_flag_of_word P₁ P₂ (Prof.span P₁ - x) (Prof.span P₂ - x) (by omega) (by omega)
        (hwL x hx).1 ⟨fun h => by omega, fun h => by omega⟩
      rwa [hspan] at this
  obtain ⟨h0H, hlH⟩ := n17_cast_sel P₂ hspan hH
  have hrev0 : ∀ {S : Finset (Fin (Prof.span P₁ + 1))}, Fin.last (Prof.span P₁) ∉ S →
      (0 : Fin (Prof.span P₁ + 1)) ∉ S.map Fin.revPerm.toEmbedding := fun {S} h h' => by
    rw [mem_map_rev_iff, Fin.rev_zero] at h'; exact h h'
  refine ⟨?_, ?_⟩
  · refine blk_projOp_zero_eq_of_winSel hF hH (Prof.properPadded_zero_notMem P₁) h0H hw0
      (by simpa using cF) (by simpa using cH) ?_ ?_
    · ext x
      rw [Ribbon.mem_winSel_iff, Ribbon.mem_winSel_iff, Finset.mem_filter, mem_imageCol_iff]
      simp only [winEmb, Finset.mem_univ, true_and]
      rw [zero_add]; exact colsF x (by have := x.2; omega)
    · ext x
      rw [Ribbon.mem_winSel_iff, Ribbon.mem_winSel_iff, Finset.mem_filter, mem_imageRow_iff]
      simp only [winEmb, Finset.mem_univ, true_and]
      rw [zero_add]; exact rowsF x (by have := x.2; omega)
  · refine blk_projOp_zero_eq_of_winSel hF' hH' (hrev0 (Prof.properPadded_last_notMem P₁))
      (hrev0 hlH) hw0 (by simpa using cFT) (by simpa using cHT) ?_ ?_
    · ext x
      rw [Ribbon.mem_winSel_iff, Ribbon.mem_winSel_iff, mem_map_rev_iff, mem_map_rev_iff,
        Finset.mem_filter,
        mem_imageRow_iff]
      simp only [winEmb, Finset.mem_univ, true_and, Fin.val_rev]
      have := rowsL x (by have := x.2; omega)
      have e : Prof.span P₁ + 1 - (0 + (x : ℕ) + 1) = Prof.span P₁ - x := by omega
      rw [e]; exact this
    · ext x
      rw [Ribbon.mem_winSel_iff, Ribbon.mem_winSel_iff, mem_map_rev_iff, mem_map_rev_iff,
        Finset.mem_filter,
        mem_imageCol_iff]
      simp only [winEmb, Finset.mem_univ, true_and, Fin.val_rev]
      have := colsL x (by have := x.2; omega)
      have e : Prof.span P₁ + 1 - (0 + (x : ℕ) + 1) = Prof.span P₁ - x := by omega
      rw [e]; exact this

end SkewRestorationClock.Cell
