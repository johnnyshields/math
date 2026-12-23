/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/N6Source.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Probes.N6Reading
import SkewRestorationClock.Probes.P4Source

/-!
# The source board of the `p = 4`, `w = 2`, `N = 26` pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «Private return» (`lem:private-return`).

The source `n6Src` is a translate of the composite `markP4W2 ∘ m6SrcOuter`.  As for the `w = 1` pair, the strip data of its
proper board on the mate's index set (`n6_source_data`), the board with the same value `χ` at the span
(`n6_board`) and the head end at `0` (`n6_hsrcE`) are produced from `n6_coframe`.

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Strip
  SkewRestorationClock.Windows SkewRestorationClock.Ribbon SkewRestorationClock.Domino
  SkewRestorationClock.Grid PowerSeries

theorem n6_hm : Prof.span n6Src = Prof.span n6Mate := n6Src_span.trans n6Mate_span.symm

/-- The proper board of the source, transported to the span of the mate. -/
noncomputable abbrev n6LF : Matrix (Fin (Prof.span n6Mate + 1)) (Fin (Prof.span n6Mate + 1))
    LambdaField := bcast n6_hm (Prof.properPaddedInverse n6Src)

theorem n6_cellProfile_src : cellProfile (markP4W2.compose m6SrcOuter) = ⟨16, n6Src⟩ := by
  obtain ⟨v, hv⟩ := n6Src_hv
  rw [hv]; exact cellProfile_translate_cells n6Src v

theorem n6_cellProfile_mate : cellProfile n6B = ⟨16, n6Mate⟩ := by
  obtain ⟨v, hv⟩ := n6Mate_hv
  show cellProfile (markP4W2.compose m6MateOuter) = _
  rw [hv]; exact cellProfile_translate_cells n6Mate v

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem n6_outer_facts :
    IsConnectedSkew m6SrcOuter ∧ span m6SrcOuter = 6 ∧ heightB m6SrcOuter 0 = 1 ∧
      heightB m6SrcOuter 5 = 1 := by
  decide +kernel

/-- The strip data of a board, as one property of the board. -/
def n6SrcQ (m : ℕ) (X : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) : Prop :=
  StripHyp (projOp m X jtSeries) (compN X) 4 2 6 ∧
  StripHyp (projOp m (antiT X) jtSeries) (compN (antiT X)) 4 2 6 ∧
  (∀ i ≤ 6 - 1, blk (projOp m X jtSeries) ((2 + 1) + i * 4) ((2 + 1) + i * 4) (4 - 2 - 2 + 1) =
    blk (projOp m X jtSeries) (2 + 1) (2 + 1) (4 - 2 - 2 + 1)) ∧
  (∀ i ≤ 6 - 1, blk (projOp m (antiT X) jtSeries) ((2 + 1) + i * 4) ((2 + 1) + i * 4)
      (4 - 2 - 2 + 1) =
    blk (projOp m (antiT X) jtSeries) (2 + 1) (2 + 1) (4 - 2 - 2 + 1)) ∧
  (∀ i ≤ 6, SourceCrossZero (projOp m X jtSeries) (projOp m (antiT X) jtSeries) (i * 4) 4)

set_option maxHeartbeats 1600000 in
/-- **The source data on the mate's index set.** -/
theorem n6_source_data : n6SrcQ (Prof.span n6Mate) n6LF := by
  obtain ⟨hS, hs, -, -⟩ := n6_outer_facts
  have hcR : IsConnectedSkew (skewOf [7] []) := (n6_row_words).1
  have base : n6SrcQ (Prof.span (cellProfile (markP4W2.compose m6SrcOuter)).2)
      (bdL (markP4W2.compose m6SrcOuter)) :=
    composite_data_of_coframe (ω := markP4W2) (p := 4) (M := 6) (N := 7) (A := m6SrcOuter)
      (Rrow := skewOf [7] []) (w := 2) markP4W2_legal markP4W2_period (by norm_num)
      markP4W2_width (by norm_num) hS hs (by omega) hcR (by decide +kernel) (by omega)
      (by decide +kernel) (n6_coframe hS (by omega))
  exact cast_family n6_hm (Prof.properPaddedInverse n6Src) n6SrcQ
    (q_of_cellProfile n6SrcQ n6_cellProfile_src base)

/-- **The source board on the mate's index set**: a padded inverse with the same value `χ`. -/
theorem n6_board : ∃ CF IF : Finset (Fin (Prof.span n6Mate + 1)),
    IsPaddedInverse (mulMat (Prof.span n6Mate) jtSeries) n6LF CF IF ∧
      (0 : Fin (Prof.span n6Mate + 1)) ∉ CF ∧ Fin.last (Prof.span n6Mate) ∉ IF ∧
      coeff (Prof.span n6Mate) (valueV (Prof.span n6Mate) n6LF jtSeries) =
        coeff (Prof.span n6Mate) (valueV (Prof.span n6Mate) (Prof.properPaddedInverse n6Mate)
          jtSeries) := by
  have hs1 : SkewGluing.span n6Src.cells = 26 := by
    have h := Prof.span_cells (P := n6Src)
    have h2 := n6Src_span
    unfold Prof.span at h2
    omega
  have hs2 : SkewGluing.span n6Mate.cells = 26 := by
    have h := Prof.span_cells (P := n6Mate)
    have h2 := n6Mate_span
    unfold Prof.span at h2
    omega
  have hpos : 0 < SkewGluing.span n6Src.cells := by omega
  obtain ⟨CF, IF, hF, h0, hl, hχF⟩ := board_of_profile_bcast n6Src
    (⟨SkewGluing.span n6Src.cells, hpos⟩ : ℕ+) rfl (Prof.span n6Mate) n6_hm
  obtain ⟨CH, IH, hH, h0H, hlH, hχH⟩ := board_of_profile n6Mate
    (⟨SkewGluing.span n6Src.cells, hpos⟩ : ℕ+) (hs1.trans hs2.symm) (Prof.span n6Mate) rfl
  refine ⟨CF, IF, hF, h0, hl, ?_⟩
  have hχH' : coeff (Prof.span n6Mate) (valueV (Prof.span n6Mate) (Prof.properPaddedInverse n6Mate)
      jtSeries) = algebraMap Lambda LambdaField n6Mate.schur /
        algebraMap Lambda LambdaField (MvPolynomial.pderiv (⟨SkewGluing.span n6Src.cells, hpos⟩ : ℕ+)
          n6Mate.schur) := hχH
  rw [hχH', ← n6Schur]
  exact hχF

end SkewRestorationClock.Probes
