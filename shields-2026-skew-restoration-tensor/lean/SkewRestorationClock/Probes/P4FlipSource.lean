/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/P4FlipSource.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Probes.P4FlipReading
import SkewRestorationClock.Probes.P4Setting

/-!
# The source board and the `Setting` of the flipped `p = 4`, `w = 1` pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «Private return» (`lem:private-return`) and
«Whole components and the two end windows» (`lem:windows`).

The mate is `p4Src` and the source `p4Mate`; the `Setting` is `p4Flip_setting`, with one occurrence `[8, 13]` of the
prime in the mate.  The strip data of the source board on the mate's index set (`pf_source_data`), the board with
the same value `χ` (`pf_board`), the classification of the large components (`pf_classify`, `pf_hocc`) and the
chart of the occurrence cell (`pf_chart`) are produced from `p4'_coframe`.

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Strip
  SkewRestorationClock.Windows SkewRestorationClock.Ribbon SkewRestorationClock.Domino
  SkewRestorationClock.Grid SkewRestorationClock.Cell PowerSeries

theorem pf_hm : Prof.span p4Mate = Prof.span p4Src := p4Mate_span.trans p4Src_span.symm

/-- The proper board of the source `p4Mate`, transported to the span of the mate `p4Src`. -/
noncomputable abbrev pfLF : Matrix (Fin (Prof.span p4Src + 1)) (Fin (Prof.span p4Src + 1))
    LambdaField := bcast pf_hm (Prof.properPaddedInverse p4Mate)

/-- **The source data on the mate's index set.** -/
theorem pf_source_data : p4SrcQ (Prof.span p4Src) pfLF := by
  obtain ⟨hA, hsA, -⟩ := p4_facts
  have hcR : IsConnectedSkew (skewOf [5] []) := p4'_row_words.1
  have base : p4SrcQ (Prof.span (cellProfile p4B).2) (bdL p4B) :=
    composite_data_of_coframe (ω := p4Mark') (p := 4) (M := 4) (N := 5) (A := p4OuterM)
      (Rrow := skewOf [5] []) (w := 1) p4Mark'_legal p4Mark'_period (by norm_num)
      p4Mark'_width (by norm_num) hA hsA (by omega) hcR (by decide +kernel) (by omega)
      (by decide +kernel) (p4'_coframe hA (by omega))
  exact cast_family pf_hm (Prof.properPaddedInverse p4Mate) p4SrcQ
    (q_of_cellProfile p4SrcQ p4_cellProfile_mate base)

/-- **The source board on the mate's index set**: a padded inverse with the same value `χ`. -/
theorem pf_board : ∃ CF IF : Finset (Fin (Prof.span p4Src + 1)),
    IsPaddedInverse (mulMat (Prof.span p4Src) jtSeries) pfLF CF IF ∧
      (0 : Fin (Prof.span p4Src + 1)) ∉ CF ∧ Fin.last (Prof.span p4Src) ∉ IF ∧
      coeff (Prof.span p4Src) (valueV (Prof.span p4Src) pfLF jtSeries) =
        coeff (Prof.span p4Src) (valueV (Prof.span p4Src) (Prof.properPaddedInverse p4Src)
          jtSeries) := by
  have hs1 : SkewGluing.span p4Mate.cells = 17 := by
    have h := Prof.span_cells (P := p4Mate)
    have h2 := p4Mate_span
    unfold Prof.span at h2
    omega
  have hs2 : SkewGluing.span p4Src.cells = 17 := by
    have h := Prof.span_cells (P := p4Src)
    have h2 := p4Src_span
    unfold Prof.span at h2
    omega
  have hpos : 0 < SkewGluing.span p4Mate.cells := by omega
  obtain ⟨CF, IF, hF, h0, hl, hχF⟩ := board_of_profile_bcast p4Mate
    (⟨SkewGluing.span p4Mate.cells, hpos⟩ : ℕ+) rfl (Prof.span p4Src) pf_hm
  obtain ⟨CH, IH, hH, h0H, hlH, hχH⟩ := board_of_profile p4Src
    (⟨SkewGluing.span p4Mate.cells, hpos⟩ : ℕ+) (hs1.trans hs2.symm) (Prof.span p4Src) rfl
  refine ⟨CF, IF, hF, h0, hl, ?_⟩
  have hχH' : coeff (Prof.span p4Src) (valueV (Prof.span p4Src) (Prof.properPaddedInverse p4Src)
      jtSeries) = algebraMap Lambda LambdaField p4Src.schur /
        algebraMap Lambda LambdaField (MvPolynomial.pderiv (⟨SkewGluing.span p4Mate.cells, hpos⟩ : ℕ+)
          p4Src.schur) := hχH
  rw [hχH', p4Schur]
  exact hχF

/-- The occurrence list of the flipped `Setting`: one occurrence, at `8`. -/
theorem pf_setting_facts (S : Windows.Setting 4 1 5 (compProfile p4Src_comp).schur p4Mate p4Src)
    (h : ∃ i, i < S.O₂.r ∧ S.O₂.a (i + 1) = 8) : S.O₂.r = 1 ∧ S.O₂.a 1 = 8 := by
  have hs : ∀ k, 1 ≤ k → k ≤ S.O₂.r → S.O₂.a k = 8 := by
    intro k hk1 hk2
    obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    have hc := S.O₂.flags.comp i (by omega)
    rw [S.O₂.e_eq i (by omega)] at hc
    exact p4Src_span5 _ hc
  obtain ⟨i0, hi0, -⟩ := h
  have hr1 : 1 ≤ S.O₂.r := by omega
  have hr : S.O₂.r = 1 := by
    by_contra hne
    have l := S.O₂.flags.a_lt (i := 1) (j := 2) (by omega) (by omega)
    have h1 := hs 1 le_rfl hr1
    have h2 := hs 2 (by omega) (by omega)
    omega
  exact ⟨hr, hs 1 le_rfl hr1⟩

set_option synthInstance.maxSize 16384 in
set_option synthInstance.maxHeartbeats 1600000 in
theorem pf_classify_heights :
    ∀ a < 17, ∀ b < 17, 1 ≤ a → a < b → 4 ≤ b - a → heightB pfB (a - 1) = 1 →
      (∀ j < 17, a ≤ j → j < b → 2 ≤ heightB pfB j) → heightB pfB b = 1 → a = 8 ∧ b = 13 := by
  decide +kernel

/-- **The positive components of span at least `p = 4` of the flipped mate** reduce to `[8, 13]`. -/
theorem pf_classify {A B : ℕ}
    (hc : IsPosComp (profRows p4Src, profCols p4Src) A B) (hspan : 4 ≤ B - A) :
    A = 8 ∧ B = 13 := by
  have hA : 1 ≤ A := cols_pos _ (posComp_a hc).1
  have hB : B < Prof.span p4Src := rows_lt_span _ (posComp_b hc).1
  obtain ⟨h0, hpos, hend⟩ := heights_of_isPosComp p4Src (B := pfB)
    ⟨0, by rw [translate_zero]; exact p4Src_cells.symm⟩ hA hB hc
  have hs := p4Src_span
  exact pf_classify_heights A (by omega) B (by omega) hA hc.1 hspan h0
    (fun j hj hAj hjB => hpos j hAj hjB) hend

/-- **`hocc`**: every positive component of span at least `4` of the flipped mate is an occurrence. -/
theorem pf_hocc (S : Windows.Setting 4 1 5 (compProfile p4Src_comp).schur p4Mate p4Src)
    (hr : S.O₂.r = 1) (h1 : S.O₂.a 1 = 8) : LargeAreOccurrences S := by
  intro A B hc hspan
  have he0 := S.O₂.e_eq 0 (by omega)
  simp only [zero_add] at he0
  obtain ⟨rfl, rfl⟩ := pf_classify hc hspan
  exact ⟨0, by omega, h1.symm, by omega⟩

/-- **The occurrence cell is the composite of the child**: `hchart`. -/
theorem pf_chart (S : Windows.Setting 4 1 5 (compProfile p4Src_comp).schur p4Mate p4Src)
    (hr : S.O₂.r = 1) (h1 : S.O₂.a 1 = 8) :
    ∀ i, i < 1 → ∃ v, S.cellOf (i + 1) = translate v (p4Mark'.compose cellD) := by
  intro i hi
  obtain rfl : i = 0 := by omega
  have hir : 0 < S.O₂.r := by omega
  have hC := p4Mark'_legal.isConnectedSkew_compose cellD_connected
  have hcell : S.cellOf (0 + 1) = (compProfile (S.O₂.flags.comp 0 hir)).cells := by
    simp only [Windows.Setting.cellOf, dif_pos hir]
  have hK' : IsConnectedSkew (S.cellOf (0 + 1)) := by
    rw [hcell]; exact Profile.isConnectedSkew_cells _
  have hsK : span (p4Mark'.compose cellD) = 4 + 1 := by
    rw [Strip.span_compose_nat p4Mark'_legal p4Mark'_period cellD_connected, cellD_span,
      p4Mark'_width]
  have hsK' : span (S.cellOf (0 + 1)) = 4 + 1 := by
    have := S.span_cellOf (0 + 1) (by omega)
    rw [if_neg (by omega)] at this
    rw [this]
  obtain ⟨-, -, -, -, hw, -⟩ := pf_facts
  have hw' : ∀ k, 1 ≤ k → k < 4 + 1 →
      wordX (p4Mark'.compose cellD) k = wordX (S.cellOf (0 + 1)) k ∧
        wordY (p4Mark'.compose cellD) k = wordY (S.cellOf (0 + 1)) k := by
    intro k hk1 hk
    obtain ⟨c1, c2⟩ := S.words_cellOf_eq hir hk1 (by omega : k ≤ 5)
    rw [h1, p4Src_cells] at c1 c2
    obtain ⟨m1, m2⟩ := hw k (by omega)
    exact ⟨m1.symm.trans (by simpa using c1.symm), m2.symm.trans (by simpa using c2.symm)⟩
  obtain ⟨v, hv⟩ := eq_translate_of_window_words hC hK' (p := 4) (w := 1) (by norm_num) hsK hsK'
    (fun k hk1 hk => hw' k hk1 (by omega)) (fun k hk1 hk => hw' k (by omega) hk)
  exact ⟨v, hv⟩

end SkewRestorationClock.Probes
