/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/Q4Source.lean (private return on a chart source (privateReturnFinal_chart_source), N3 adapter)
import SkewRestorationClock.Probes.Q4Reading
import SkewRestorationClock.Probes.P4Source

/-!
# The source board of the `p = 4`, `w = 2` pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «Private return» (`lem:private-return`).

The source `q4Src` is a translate of the composite `markP4W2 ∘ srcP4`.  As for the `w = 1` pair, the strip data of its
proper board on the mate's index set (`q4_source_data`), the board with the same value `χ` at the span
(`q4_board`) and the head end at `0` (`q4_hsrcE`) are produced from `p4w2_coframe`.

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Strip
  SkewRestorationClock.Windows SkewRestorationClock.Ribbon SkewRestorationClock.Domino
  SkewRestorationClock.Grid PowerSeries

theorem q4_hm : Prof.span q4Src = Prof.span q4Mate := q4Src_span.trans q4Mate_span.symm

/-- The proper board of the source, transported to the span of the mate. -/
noncomputable abbrev q4LF : Matrix (Fin (Prof.span q4Mate + 1)) (Fin (Prof.span q4Mate + 1))
    LambdaField := bcast q4_hm (Prof.properPaddedInverse q4Src)

theorem q4_cellProfile_src : cellProfile (markP4W2.compose srcP4) = ⟨11, q4Src⟩ := by
  obtain ⟨v, hv⟩ := q4Src_hv
  rw [hv]; exact cellProfile_translate_cells q4Src v

theorem q4_cellProfile_mate : cellProfile q4B = ⟨11, q4Mate⟩ := by
  obtain ⟨v, hv⟩ := q4Mate_hv
  show cellProfile (markP4W2.compose matP4) = _
  rw [hv]; exact cellProfile_translate_cells q4Mate v

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem q4_outer_facts :
    IsConnectedSkew srcP4 ∧ span srcP4 = 4 ∧ heightB srcP4 0 = 1 ∧ heightB srcP4 3 = 1 := by
  decide +kernel

/-- The strip data of a board, as one property of the board. -/
def q4SrcQ (m : ℕ) (X : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) : Prop :=
  StripHyp (projOp m X jtSeries) (compN X) 4 2 4 ∧
  StripHyp (projOp m (antiT X) jtSeries) (compN (antiT X)) 4 2 4 ∧
  (∀ i ≤ 4 - 1, blk (projOp m X jtSeries) ((2 + 1) + i * 4) ((2 + 1) + i * 4) (4 - 2 - 2 + 1) =
    blk (projOp m X jtSeries) (2 + 1) (2 + 1) (4 - 2 - 2 + 1)) ∧
  (∀ i ≤ 4 - 1, blk (projOp m (antiT X) jtSeries) ((2 + 1) + i * 4) ((2 + 1) + i * 4)
      (4 - 2 - 2 + 1) =
    blk (projOp m (antiT X) jtSeries) (2 + 1) (2 + 1) (4 - 2 - 2 + 1)) ∧
  (∀ i ≤ 4, SourceCrossZero (projOp m X jtSeries) (projOp m (antiT X) jtSeries) (i * 4) 4)

/-- **The source data on the mate's index set.** -/
theorem q4_source_data : q4SrcQ (Prof.span q4Mate) q4LF := by
  obtain ⟨hS, hs, -, -⟩ := q4_outer_facts
  have hcR : IsConnectedSkew (skewOf [5] []) := p4w2_row_words.1
  have base : q4SrcQ (Prof.span (cellProfile (markP4W2.compose srcP4)).2)
      (bdL (markP4W2.compose srcP4)) :=
    composite_data_of_coframe (ω := markP4W2) (p := 4) (M := 4) (N := 5) (A := srcP4)
      (Rrow := skewOf [5] []) (w := 2) markP4W2_legal markP4W2_period (by norm_num)
      markP4W2_width (by norm_num) hS hs (by omega) hcR (by decide +kernel) (by omega)
      (by decide +kernel) (p4w2_coframe hS (by omega))
  exact cast_family q4_hm (Prof.properPaddedInverse q4Src) q4SrcQ
    (q_of_cellProfile q4SrcQ q4_cellProfile_src base)

/-- **The source board on the mate's index set**: a padded inverse with the same value `χ`. -/
theorem q4_board : ∃ CF IF : Finset (Fin (Prof.span q4Mate + 1)),
    IsPaddedInverse (mulMat (Prof.span q4Mate) jtSeries) q4LF CF IF ∧
      (0 : Fin (Prof.span q4Mate + 1)) ∉ CF ∧ Fin.last (Prof.span q4Mate) ∉ IF ∧
      coeff (Prof.span q4Mate) (valueV (Prof.span q4Mate) q4LF jtSeries) =
        coeff (Prof.span q4Mate) (valueV (Prof.span q4Mate) (Prof.properPaddedInverse q4Mate)
          jtSeries) := by
  have hs1 : SkewGluing.span q4Src.cells = 18 := by
    have h := Prof.span_cells (P := q4Src)
    have h2 := q4Src_span
    unfold Prof.span at h2
    omega
  have hs2 : SkewGluing.span q4Mate.cells = 18 := by
    have h := Prof.span_cells (P := q4Mate)
    have h2 := q4Mate_span
    unfold Prof.span at h2
    omega
  have hpos : 0 < SkewGluing.span q4Src.cells := by omega
  obtain ⟨CF, IF, hF, h0, hl, hχF⟩ := board_of_profile_bcast q4Src
    (⟨SkewGluing.span q4Src.cells, hpos⟩ : ℕ+) rfl (Prof.span q4Mate) q4_hm
  obtain ⟨CH, IH, hH, h0H, hlH, hχH⟩ := board_of_profile q4Mate
    (⟨SkewGluing.span q4Src.cells, hpos⟩ : ℕ+) (hs1.trans hs2.symm) (Prof.span q4Mate) rfl
  refine ⟨CF, IF, hF, h0, hl, ?_⟩
  have hχH' : coeff (Prof.span q4Mate) (valueV (Prof.span q4Mate) (Prof.properPaddedInverse q4Mate)
      jtSeries) = algebraMap Lambda LambdaField q4Mate.schur /
        algebraMap Lambda LambdaField (MvPolynomial.pderiv (⟨SkewGluing.span q4Src.cells, hpos⟩ : ℕ+)
          q4Mate.schur) := hχH
  rw [hχH', ← q4Schur]
  exact hχF

end SkewRestorationClock.Probes
