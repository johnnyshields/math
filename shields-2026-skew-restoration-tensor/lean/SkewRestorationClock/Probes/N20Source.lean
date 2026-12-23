/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/N20Source.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Probes.N20Reading
import SkewRestorationClock.Probes.P4Source
import SkewRestorationClock.Cell.Pair20Schur

/-!
# The source board of the `N = 20` pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «Private return» (`lem:private-return`), at `w = p - 1`.

The source `pairSrc` is the composite `pairMark' ∘ srcOuter`.  The strip data of its proper board on the mate's
index set (`pr_source_data`: `StripHyp` of both readings and `SourceCrossZero` at the head starts, no private
blocks) and the board with the same value `χ` at the span (`pr_board`) are produced from `pair_coframe`.

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Strip
  SkewRestorationClock.Windows SkewRestorationClock.Ribbon SkewRestorationClock.Domino
  SkewRestorationClock.Grid SkewRestorationClock.Cell PowerSeries

theorem pr_hm : Prof.span pairSrc = Prof.span pairMate := pairSrc_span.trans pairMate_span.symm

/-- The proper board of the source, transported to the span of the mate. -/
noncomputable abbrev prLF : Matrix (Fin (Prof.span pairMate + 1)) (Fin (Prof.span pairMate + 1))
    LambdaField := bcast pr_hm (Prof.properPaddedInverse pairSrc)

theorem pr_cellProfile_src : cellProfile (pairMark'.compose srcOuter) = ⟨9, pairSrc⟩ := by
  rw [← pairSrc_cells]; exact cellProfile_cells pairSrc

theorem pr_cellProfile_mate : cellProfile prB = ⟨9, pairMate⟩ := by
  show cellProfile (pairMark'.compose matOuter) = _
  rw [← pairMate_cells]; exact cellProfile_cells pairMate

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem pr_outer_facts :
    IsConnectedSkew srcOuter ∧ span srcOuter = 6 ∧ heightB srcOuter 0 = 1 ∧ heightB srcOuter 5 = 1 := by
  decide +kernel

/-- The strip data of a board, as one property of the board. -/
def prSrcQ (m : ℕ) (X : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) : Prop :=
  StripHyp (projOp m X jtSeries) (compN X) 3 2 6 ∧
  StripHyp (projOp m (antiT X) jtSeries) (compN (antiT X)) 3 2 6 ∧
  (∀ i ≤ 6, SourceCrossZero (projOp m X jtSeries) (projOp m (antiT X) jtSeries) (i * 3) 3)

set_option maxHeartbeats 1600000 in
/-- **The source data on the mate's index set.** -/
theorem pr_source_data : prSrcQ (Prof.span pairMate) prLF := by
  obtain ⟨hS, hs, -, -⟩ := pr_outer_facts
  have hcR : IsConnectedSkew (skewOf [7] []) := (pair_row_words).1
  have base : prSrcQ (Prof.span (cellProfile (pairMark'.compose srcOuter)).2)
      (bdL (pairMark'.compose srcOuter)) :=
    composite_data_of_coframe_wp1 (ω := pairMark') (p := 3) (M := 6) (N := 7) (A := srcOuter)
      (Rrow := skewOf [7] []) (w := 2) pairMark'_legal pairMark'_period (by norm_num)
      pairMark'_width (by norm_num) hS hs (by omega) hcR (by decide +kernel) (by omega)
      (by decide +kernel) (pair_coframe hS (by omega))
  exact cast_family pr_hm (Prof.properPaddedInverse pairSrc) prSrcQ
    (q_of_cellProfile prSrcQ pr_cellProfile_src base)

/-- **The source board on the mate's index set**: a padded inverse with the same value `χ`. -/
theorem pr_board : ∃ CF IF : Finset (Fin (Prof.span pairMate + 1)),
    IsPaddedInverse (mulMat (Prof.span pairMate) jtSeries) prLF CF IF ∧
      (0 : Fin (Prof.span pairMate + 1)) ∉ CF ∧ Fin.last (Prof.span pairMate) ∉ IF ∧
      coeff (Prof.span pairMate) (valueV (Prof.span pairMate) prLF jtSeries) =
        coeff (Prof.span pairMate) (valueV (Prof.span pairMate) (Prof.properPaddedInverse pairMate)
          jtSeries) := by
  have hs1 : SkewGluing.span pairSrc.cells = 20 := by
    have h := Prof.span_cells (P := pairSrc)
    have h2 := pairSrc_span
    unfold Prof.span at h2
    omega
  have hs2 : SkewGluing.span pairMate.cells = 20 := by
    have h := Prof.span_cells (P := pairMate)
    have h2 := pairMate_span
    unfold Prof.span at h2
    omega
  have hpos : 0 < SkewGluing.span pairSrc.cells := by omega
  obtain ⟨CF, IF, hF, h0, hl, hχF⟩ := board_of_profile_bcast pairSrc
    (⟨SkewGluing.span pairSrc.cells, hpos⟩ : ℕ+) rfl (Prof.span pairMate) pr_hm
  obtain ⟨CH, IH, hH, h0H, hlH, hχH⟩ := board_of_profile pairMate
    (⟨SkewGluing.span pairSrc.cells, hpos⟩ : ℕ+) (hs1.trans hs2.symm) (Prof.span pairMate) rfl
  refine ⟨CF, IF, hF, h0, hl, ?_⟩
  have hχH' : coeff (Prof.span pairMate) (valueV (Prof.span pairMate)
      (Prof.properPaddedInverse pairMate) jtSeries) = algebraMap Lambda LambdaField pairMate.schur /
        algebraMap Lambda LambdaField (MvPolynomial.pderiv (⟨SkewGluing.span pairSrc.cells, hpos⟩ : ℕ+)
          pairMate.schur) := hχH
  rw [hχH', ← pairSchur]
  exact hχF

end SkewRestorationClock.Probes
