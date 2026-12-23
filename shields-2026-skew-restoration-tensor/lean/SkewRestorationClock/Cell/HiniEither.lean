/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/HiniEither.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.PropAdmissionEither
import SkewRestorationClock.Cell.FreeStopIni

/-!
# The initial blocks of the source or of the half-turned source are those of the mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`lem:free-stop`: "On the source only first-row modifications occur").

`hini_either`: if the mate begins and ends as the source or as the half-turned source (`WordsFL`), the
initial blocks of the projections of the plain and turned proper boards (of the source, resp. of its
half-turn) are those of the mate.  The block identification `Z = 0` of `hsrc_of_data_offRow` therefore holds
for `P₁` or for `P₁.rotate`; it fails for `P₁` when the mate is the half-turn of `P₁`
(`scripts-n1/z_census.py`), so the choice between the two cannot be dropped.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing PowerSeries Matrix SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Windows SkewRestorationClock.Words

theorem hini_either {n : ℕ} (P₁ P₂ : Profile n) {w : ℕ}
    (hspan : Prof.span P₂ = Prof.span P₁) (hw : w ≤ Prof.span P₁)
    (cF : IsCut (Prof.properPaddedInverse P₁) (w + 1))
    (cFT : IsCut (antiT (Prof.properPaddedInverse P₁)) (w + 1))
    (cFR : IsCut (Prof.properPaddedInverse P₁.rotate) (w + 1))
    (cFTR : IsCut (antiT (Prof.properPaddedInverse P₁.rotate)) (w + 1))
    (cH : IsCut (castBoard P₂ hspan) (w + 1))
    (cHT : IsCut (antiT (castBoard P₂ hspan)) (w + 1))
    (cHR : IsCut (castBoard P₂ (hspan.trans (Domino.span_rotate_eq (P := P₁)).symm)) (w + 1))
    (cHTR : IsCut (antiT (castBoard P₂ (hspan.trans (Domino.span_rotate_eq (P := P₁)).symm))) (w + 1))
    (hW : WordsFL w P₁ P₂ ∨ WordsFL w P₁.rotate P₂) :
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
  · exact Or.inl (hini_of_window_words P₁ P₂ hspan hw cF cFT cH cHT h.1 h.2)
  · exact Or.inr (hini_of_window_words P₁.rotate P₂ (hspan.trans (Domino.span_rotate_eq (P := P₁)).symm)
      (by rw [Domino.span_rotate_eq]; exact hw) cFR cFTR cHR cHTR h.1 h.2)

end SkewRestorationClock.Cell
