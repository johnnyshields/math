/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/HiniFirst.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.HiniEither

/-!
# The initial blocks of the two reads from the first window alone

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`lem:free-stop`: "On the source only first-row modifications occur"), with `lem:paired` (the paired
sum of the heads of the source and of the mate is common).

`hiniM_iff_hiniP`: for Schur-equal profiles the plain initial blocks of the source and of the mate
agree if and only if the turned ones do, because the sum of the plain and turned initial blocks is
common (`hsum_of_profiles'` at the window `0`).  `hini_of_first_words` therefore asks the agreement
of the first `w + 1` words only, where `hini_of_window_words` also asks the last `w + 1`;
`hini_either_first` is the version for the source or its half-turn.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing PowerSeries Matrix SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Windows SkewRestorationClock.Words

/-- The initial blocks of the plain reads agree if and only if those of the turned reads do. -/
theorem hiniM_iff_hiniP {n n' : ℕ} (P₁ : Profile n) (P₂ : Profile n') {w : ℕ}
    (hS : P₁.schur = P₂.schur) (hspan : Prof.span P₂ = Prof.span P₁) (hw0 : 0 < Prof.span P₁) :
    Operators.blk (projOp (Prof.span P₁) (Prof.properPaddedInverse P₁) jtSeries) 0 0 (w + 1) =
        Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) 0 0 (w + 1) ↔
      Operators.blk (projOp (Prof.span P₁) (antiT (Prof.properPaddedInverse P₁)) jtSeries) 0 0
          (w + 1) =
        Operators.blk (projOp (Prof.span P₁) (antiT (castBoard P₂ hspan)) jtSeries) 0 0
          (w + 1) := by
  have h := Compensation.hsum_of_profiles' P₁ P₂ hspan hS hw0 0 (w + 1)
  change _ + _ = Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) 0 0 (w + 1) +
    Operators.blk (projOp (Prof.span P₁) (antiT (castBoard P₂ hspan)) jtSeries) 0 0 (w + 1) at h
  constructor
  · intro hP
    rw [hP] at h
    exact add_left_cancel h
  · intro hM
    rw [hM] at h
    exact add_right_cancel h

theorem hiniM_of_hiniP {n n' : ℕ} (P₁ : Profile n) (P₂ : Profile n') {w : ℕ}
    (hS : P₁.schur = P₂.schur) (hspan : Prof.span P₂ = Prof.span P₁) (hw0 : 0 < Prof.span P₁)
    (hP : Operators.blk (projOp (Prof.span P₁) (Prof.properPaddedInverse P₁) jtSeries) 0 0 (w + 1) =
        Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) 0 0 (w + 1)) :
    Operators.blk (projOp (Prof.span P₁) (antiT (Prof.properPaddedInverse P₁)) jtSeries) 0 0
          (w + 1) =
        Operators.blk (projOp (Prof.span P₁) (antiT (castBoard P₂ hspan)) jtSeries) 0 0 (w + 1) :=
  (hiniM_iff_hiniP P₁ P₂ hS hspan hw0).1 hP

/-- The first `w + 1` words of a source and a mate agree. -/
def FirstWords (w : ℕ) {n n' : ℕ} (P₁ : Profile n) (P₂ : Profile n') : Prop :=
  ∀ j, j ≤ w → wordX P₁.cells j = wordX P₂.cells j ∧ wordY P₁.cells j = wordY P₂.cells j

/-- **The plain initial blocks agree when the first `w + 1` words do.** -/
theorem hiniP_of_first_words {n n' : ℕ} (P₁ : Profile n) (P₂ : Profile n') {w : ℕ}
    (hspan : Prof.span P₂ = Prof.span P₁) (hw : w ≤ Prof.span P₁)
    (cF : IsCut (Prof.properPaddedInverse P₁) (w + 1))
    (cH : IsCut (castBoard P₂ hspan) (w + 1)) (hwF : FirstWords w P₁ P₂) :
    Operators.blk (projOp (Prof.span P₁) (Prof.properPaddedInverse P₁) jtSeries) 0 0 (w + 1) =
      Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) 0 0 (w + 1) := by
  have hw0 : 0 + (w + 1) ≤ Prof.span P₁ + 1 := by omega
  have hF := Prof.isPaddedInverse_properPaddedInverse P₁
  have hH := castBoard_padded P₂ hspan
  have colsF : ∀ x, x ≤ w → (x ∈ profCols P₁ ↔ x ∈ profCols P₂) := fun x hx =>
    col_flag_of_word P₁ P₂ x x (by omega) (by omega) (hwF x hx).2 Iff.rfl
  have rowsF : ∀ x, x ≤ w → (x ∈ profRows P₁ ↔ x ∈ profRows P₂) := fun x hx =>
    row_flag_of_word P₁ P₂ x x (by omega) (by omega) (hwF x hx).1
      ⟨fun h => by omega, fun h => by omega⟩
  obtain ⟨h0H, hlH⟩ := n17_cast_sel P₂ hspan hH
  refine blk_projOp_zero_eq_of_winSel hF hH (Prof.properPadded_zero_notMem P₁) h0H hw0
    (by simpa using cF) (by simpa using cH) ?_ ?_
  · ext x
    rw [Ribbon.mem_winSel_iff, Ribbon.mem_winSel_iff, Finset.mem_filter, mem_imageCol_iff]
    simp only [winEmb, Finset.mem_univ, true_and]
    rw [zero_add]; exact colsF x (by have := x.2; omega)
  · ext x
    rw [Ribbon.mem_winSel_iff, Ribbon.mem_winSel_iff, Finset.mem_filter, mem_imageRow_iff]
    simp only [winEmb, Finset.mem_univ, true_and]
    rw [zero_add]; exact rowsF x (by have := x.2; omega)

/-- **Both initial blocks agree when the first `w + 1` words do**: the turned block follows from the
plain one by the common paired sum. -/
theorem hini_of_first_words {r : ℕ} (P₁ P₂ : Profile (r + 1)) {w : ℕ}
    (hS : P₁.schur = P₂.schur) (hspan : Prof.span P₂ = Prof.span P₁) (hw0 : 0 < Prof.span P₁)
    (hw : w ≤ Prof.span P₁)
    (cF : IsCut (Prof.properPaddedInverse P₁) (w + 1))
    (cH : IsCut (castBoard P₂ hspan) (w + 1)) (hwF : FirstWords w P₁ P₂) :
    Operators.blk (projOp (Prof.span P₁) (Prof.properPaddedInverse P₁) jtSeries) 0 0 (w + 1) =
        Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) 0 0 (w + 1) ∧
      Operators.blk (projOp (Prof.span P₁) (antiT (Prof.properPaddedInverse P₁)) jtSeries) 0 0
          (w + 1) =
        Operators.blk (projOp (Prof.span P₁) (antiT (castBoard P₂ hspan)) jtSeries) 0 0 (w + 1) :=
  have hP := hiniP_of_first_words P₁ P₂ hspan hw cF cH hwF
  ⟨hP, hiniM_of_hiniP P₁ P₂ hS hspan hw0 hP⟩

/-- **`hini_either` from the first words of the source or of the half-turned source alone.** -/
theorem hini_either_first {r : ℕ} (P₁ P₂ : Profile (r + 1)) {w : ℕ}
    (hS : P₁.schur = P₂.schur)
    (hspan : Prof.span P₂ = Prof.span P₁) (hw0 : 0 < Prof.span P₁) (hw : w ≤ Prof.span P₁)
    (cF : IsCut (Prof.properPaddedInverse P₁) (w + 1))
    (cFR : IsCut (Prof.properPaddedInverse P₁.rotate) (w + 1))
    (cH : IsCut (castBoard P₂ hspan) (w + 1))
    (cHR : IsCut (castBoard P₂ (hspan.trans (Domino.span_rotate_eq (P := P₁)).symm)) (w + 1))
    (hW : FirstWords w P₁ P₂ ∨ FirstWords w P₁.rotate P₂) :
    (Operators.blk (projOp (Prof.span P₁) (Prof.properPaddedInverse P₁) jtSeries) 0 0 (w + 1) =
        Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) 0 0 (w + 1) ∧
      Operators.blk (projOp (Prof.span P₁) (antiT (Prof.properPaddedInverse P₁)) jtSeries) 0 0
          (w + 1) =
        Operators.blk (projOp (Prof.span P₁) (antiT (castBoard P₂ hspan)) jtSeries) 0 0 (w + 1)) ∨
    (Operators.blk (projOp (Prof.span P₁.rotate) (Prof.properPaddedInverse P₁.rotate) jtSeries)
          0 0 (w + 1) =
        Operators.blk (projOp (Prof.span P₁.rotate) (castBoard P₂ (hspan.trans
          (Domino.span_rotate_eq (P := P₁)).symm)) jtSeries) 0 0 (w + 1) ∧
      Operators.blk (projOp (Prof.span P₁.rotate) (antiT (Prof.properPaddedInverse P₁.rotate))
          jtSeries) 0 0 (w + 1) =
        Operators.blk (projOp (Prof.span P₁.rotate) (antiT (castBoard P₂ (hspan.trans
          (Domino.span_rotate_eq (P := P₁)).symm))) jtSeries) 0 0 (w + 1)) := by
  rcases hW with h | h
  · exact Or.inl (hini_of_first_words P₁ P₂ hS hspan hw0 hw cF cH h)
  · have hsR : Prof.span P₂ = Prof.span P₁.rotate :=
      hspan.trans (Domino.span_rotate_eq (P := P₁)).symm
    have hSR : P₁.rotate.schur = P₂.schur := by rw [Profile.schur_rotate]; exact hS
    exact Or.inr (hini_of_first_words P₁.rotate P₂ hSR hsR
      (by rw [Domino.span_rotate_eq]; exact hw0) (by rw [Domino.span_rotate_eq]; exact hw) cFR cHR
      h)

end SkewRestorationClock.Cell
