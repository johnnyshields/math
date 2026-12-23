/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/WordsEndSel.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Strip.WordsPrivP3Child
import SkewRestorationClock.Strip.WordsPrivP3Reading
import SkewRestorationClock.Cell.CopyTerminal

/-!
# `EndSelAgree` of the cell and of the mate: instance at the `p = 3`, `w = 1`, `N = 22` pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`) and «The whole cell and the first internal head» (`lem:cell-blocks`).

`endSelAgree_of_composite_words`: two profiles whose diagrams are translates of composites with the
same first `p` and last `p` closed words have equal end selections `EndSelAgree PH Q w`, `w < p`
(through `endSelAgree_of_innerWordsSym`).  At the pair of span `22` the cell `markP3W1 ∘ cellD` and
the mate `markP3W1 ∘ matP3A` have the same first and last `3` words (`p3_endWords`, by evaluation),
so `p3_endSel : EndSelAgree (compProfile (S.O₂.flags.comp 0 hr)) p3Mate 2` for the `Setting`
`p3_setting`.  All other hypotheses of `terminal_blocks_of_endSel` and `hWag_of_endSel` hold there
too: `p3_terminal` and `p3_hWag` are their conclusions with no remaining hypothesis.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Ribbon SkewRestorationClock.Windows SkewRestorationClock.Grid
  SkewRestorationClock.Probes SkewRestorationClock.Cell PowerSeries

/-- **Equal end selections from equal first and last words of the two composites.** -/
theorem endSelAgree_of_composite_words {n n' : ℕ} {PH : Profile n} {Q : Profile n'}
    {B C : Diagram} {t t' : ℤ × ℤ} {p w : ℕ} (hPH : PH.cells = translate t B)
    (hQ : Q.cells = translate t' C) (hB : IsConnectedSkew B) (hC : IsConnectedSkew C)
    (hwp : w < p) (hwP : w < Prof.span PH) (hwQ : w < Prof.span Q)
    (h : ∀ k < p, wordX B k = wordX C k ∧ wordY B k = wordY C k ∧
      wordX B (span B - k) = wordX C (span C - k) ∧ wordY B (span B - k) = wordY C (span C - k))
    (hp1 : p ≤ Prof.span PH + 1) (hp2 : p ≤ Prof.span Q + 1) :
    EndSelAgree PH Q w := by
  have hvB : ∃ v, B = translate v PH.cells := ⟨-t, eq_translate_symm hPH⟩
  have hvC : ∃ v, C = translate v Q.cells := ⟨-t', eq_translate_symm hQ⟩
  have sB : span B = Prof.span PH := span_cells_of_translate hvB
  have sC : span C = Prof.span Q := span_cells_of_translate hvC
  refine endSelAgree_of_innerWordsSym (K := Q.cells) hwp hwP hwQ ⟨?_, ?_⟩
    ⟨fun k _ => ⟨rfl, rfl⟩, fun k _ => ⟨rfl, rfl⟩⟩
  · intro k hk
    obtain ⟨a, b, -, -⟩ := h k hk
    have e1 := word_cells_of_translate hvB (k := k) (by omega)
    have e2 := word_cells_of_translate hvC (k := k) (by omega)
    exact ⟨e1.1.trans (a.trans e2.1.symm), e1.2.trans (b.trans e2.2.symm)⟩
  · intro k hk
    obtain ⟨-, -, a, b⟩ := h k hk
    have hsP : span PH.cells = Prof.span PH := Prof.span_cells
    have hsQ : span Q.cells = Prof.span Q := Prof.span_cells
    rw [hsP, hsQ]
    rw [sB, sC] at a b
    have e1 := word_cells_of_translate hvB (k := Prof.span PH - k) (by omega)
    have e2 := word_cells_of_translate hvC (k := Prof.span Q - k) (by omega)
    exact ⟨e1.1.trans (a.trans e2.1.symm), e1.2.trans (b.trans e2.2.symm)⟩

theorem p3_endWords : ∀ k < 3,
    wordX (markP3W1.compose cellD) k = wordX (markP3W1.compose matP3A) k ∧
    wordY (markP3W1.compose cellD) k = wordY (markP3W1.compose matP3A) k ∧
    wordX (markP3W1.compose cellD) (span (markP3W1.compose cellD) - k) =
      wordX (markP3W1.compose matP3A) (span (markP3W1.compose matP3A) - k) ∧
    wordY (markP3W1.compose cellD) (span (markP3W1.compose cellD) - k) =
      wordY (markP3W1.compose matP3A) (span (markP3W1.compose matP3A) - k) := by
  decide +kernel

/-- The cell of an occurrence of the `Setting` is a translate of `markP3W1 ∘ cellD`. -/
theorem p3_cell_translate {f : Lambda} (S : Windows.Setting 3 1 4 f p3Src p3Mate) {k : ℕ}
    (hk : k < S.O₂.r) :
    ∃ v, (compProfile (S.O₂.flags.comp k hk)).cells = translate v (markP3W1.compose cellD) := by
  have hLH : LargeHeights (markP3W1.compose matP3A) 3 markP3W1.width (Prof.span p3Mate) := by
    rw [p3Mate_span, markP3W1_width]; exact p3w1_matA_largeHeights
  obtain ⟨v, hv⟩ := p3Mate_hv
  obtain ⟨D, hD, hsD, u, hu⟩ := exists_composite_occ p3Mate S.O₂ markP3W1_legal markP3W1_period
    (by norm_num) (t := 1) outers_connected.2.2.2.1 (eq_translate_symm hv) hLH le_rfl
    (by rw [markP3W1_width]) hk
  obtain ⟨w0, hw0⟩ := eq_translate_of_bits cellD_connected hD (by rw [hsD, cellD_span])
    (fun k hk1 hk2 => by rw [cellD_span] at hk2; omega)
    (fun k hk1 hk2 => by rw [cellD_span] at hk2; omega)
  exact ⟨u + markP3W1.outerShift w0, by
    rw [hu, hw0, MarkedInner.compose_translate_outer w0 cellD_nonempty markP3W1,
      translate_translate]⟩

/-- **`EndSelAgree` of the cell of the first occurrence and of the mate at the `p = 3` pair.** -/
theorem p3_endSel {f : Lambda} (S : Windows.Setting 3 1 4 f p3Src p3Mate) (hr : 0 < S.O₂.r) :
    EndSelAgree (compProfile (S.O₂.flags.comp 0 hr)) p3Mate (3 - 1) := by
  obtain ⟨v, hv⟩ := p3_cell_translate S hr
  obtain ⟨w, hw⟩ := p3Mate_hv
  have hs := S.span_comp₂ hr
  have hC := markP3W1_legal.isConnectedSkew_compose cellD_connected
  have hC' := markP3W1_legal.isConnectedSkew_compose outers_connected.2.2.2.1
  refine endSelAgree_of_composite_words (B := markP3W1.compose cellD)
    (C := markP3W1.compose matP3A) hv (eq_translate_symm hw) hC hC' (by norm_num)
    (by rw [hs]; norm_num) (by rw [p3Mate_span]; norm_num) p3_endWords (by rw [hs]; norm_num)
    (by rw [p3Mate_span]; norm_num)

/-- **`hWag_of_endSel` at the `p = 3` pair with no remaining hypothesis.** -/
theorem p3_hWag :
    ∃ (S : Windows.Setting 3 1 4 (compProfile p3Mate_comp).schur p3Src p3Mate)
      (hr : 0 < S.O₂.r), ∀ i, i ≤ 1 →
      coeff i (boardW (Prof.span (compProfile (S.O₂.flags.comp 0 hr)))
        (Prof.properPaddedInverse (compProfile (S.O₂.flags.comp 0 hr))) jtSeries) =
      coeff i (boardW (Prof.span p3Mate) (Prof.properPaddedInverse p3Mate) jtSeries) := by
  obtain ⟨S, -⟩ := p3_setting
  have hr := S.O₂.r_pos
  obtain ⟨LY, CY, IY, hY, hC, hI⟩ := child_board_sel S.O₂.mate (by norm_num : 0 < 4) (k := 0)
    (show 0 < S.O₂.r from hr) S.hd (S.O₂.mate_occ_eq (show 0 < S.O₂.r from hr))
  have hY' : IsChildBoard S.O₂.mate 0 LY CY IY := ⟨hY, hC, hI⟩
  refine ⟨S, hr, ?_⟩
  have hH : heightB p3Mate.cells 1 = 1 :=
    (heightB_cells_of_translate p3Mate_hv (k := 1) (by rw [p3Mate_span]; norm_num)).trans
      (by decide +kernel)
  have hbal : Bal (profRows p3Mate) (profCols p3Mate) 3 := by
    unfold Bal below; decide +kernel
  exact hWag_of_endSel S.O₂ hr (by norm_num) (by norm_num) (by rw [p3Mate_span]; norm_num) hH hbal
    (p3_endSel S hr) (p3_isCut 2 (by omega)) (p3_isCut_antiT 2 (by omega) (by omega)) hY'

/-- **`terminal_blocks_of_endSel` at the `p = 3` pair with no remaining hypothesis.** -/
theorem p3_terminal :
    ∃ (S : Windows.Setting 3 1 4 (compProfile p3Mate_comp).schur p3Src p3Mate)
      (LY : Matrix (Fin (4 + 1)) (Fin (4 + 1)) LambdaField) (CY IY : Finset (Fin (4 + 1)))
      (_ : IsChildBoard S.O₂.mate 0 LY CY IY),
    Operators.blk (projOp (Prof.span p3Mate) (Prof.properPaddedInverse p3Mate) jtSeries) 0 0
          (1 + 1) = Operators.blk (projOp 4 LY jtSeries) 0 0 (1 + 1) ∧
      (∀ i, i ≤ 1 → coeff i (boardW 4 LY jtSeries) =
        coeff i (boardW (Prof.span p3Mate) (Prof.properPaddedInverse p3Mate) jtSeries)) ∧
      Operators.blk (projOp (Prof.span p3Mate) (antiT (Prof.properPaddedInverse p3Mate)) jtSeries)
          0 0 (1 + 1) = Operators.blk (projOp 4 (antiT LY) jtSeries) 0 0 (1 + 1) ∧
      Operators.blk (projOp (Prof.span p3Mate) (Prof.properPaddedInverse p3Mate) jtSeries)
          (Prof.span p3Mate - 1) (Prof.span p3Mate - 1) (1 + 1) =
        Operators.blk (projOp 4 LY jtSeries) 3 3 (1 + 1) ∧
      Operators.blk (projOp (Prof.span p3Mate) (antiT (Prof.properPaddedInverse p3Mate)) jtSeries)
          (Prof.span p3Mate - 1) (Prof.span p3Mate - 1) (1 + 1) =
        Operators.blk (projOp 4 (antiT LY) jtSeries) 3 3 (1 + 1) := by
  obtain ⟨S, -⟩ := p3_setting
  have hr := S.O₂.r_pos
  obtain ⟨LY, CY, IY, hY, hC, hI⟩ := child_board_sel S.O₂.mate (by norm_num : 0 < 4) (k := 0)
    (show 0 < S.O₂.r from hr) S.hd (S.O₂.mate_occ_eq (show 0 < S.O₂.r from hr))
  have hY' : IsChildBoard S.O₂.mate 0 LY CY IY := ⟨hY, hC, hI⟩
  have hH : heightB p3Mate.cells 1 = 1 :=
    (heightB_cells_of_translate p3Mate_hv (k := 1) (by rw [p3Mate_span]; norm_num)).trans
      (by decide +kernel)
  have hbal : Bal (profRows p3Mate) (profCols p3Mate) 3 := by
    unfold Bal below; decide +kernel
  exact ⟨S, LY, CY, IY, hY', terminal_blocks_of_endSel S.O₂ hr (by norm_num) (by norm_num)
    (by rw [p3Mate_span]; norm_num) hH hbal (p3_endSel S hr) (p3_isCut 2 (by omega))
    (p3_isCut_antiT 2 (by omega) (by omega)) hY'⟩

end SkewRestorationClock.Strip
