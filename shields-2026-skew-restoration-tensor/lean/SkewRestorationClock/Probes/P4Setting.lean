/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/P4Setting.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Probes.P4Source
import SkewRestorationClock.Grid.LargeOnGridOcc
import SkewRestorationClock.Strip.WordsGridWitness

/-!
# The `Setting` of the `p = 4`, `w = 1` pair against its trial

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`) and «Private return» (`lem:private-return`).

The `Setting` of `Cell/PairP4W1` has one occurrence of the prime in the mate, at `[4, 9]`
(`p4_setting_facts`): every occurrence starts at `4` (the unique positive component of span `5`), so
`S.O₂.r = 1` and `S.O₂.a 1 = 4`.  The occurrence cell has the words of `p4Mark' ∘ cellD` (`p4_chart`), and
the positive components of span at least `p = 4` of the mate are exactly this occurrence
(`p4_hocc`).

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Strip
  SkewRestorationClock.Windows SkewRestorationClock.Ribbon SkewRestorationClock.Domino
  SkewRestorationClock.Grid SkewRestorationClock.Cell PowerSeries

/-- **The occurrence list of the `Setting` of the pair**: one occurrence, at `4`. -/
theorem p4_setting_facts (S : Windows.Setting 4 1 (9 - 4) (compProfile p4Mate_comp).schur p4Src p4Mate)
    (h : ∃ i, i < S.O₂.r ∧ S.O₂.a (i + 1) = 4) : S.O₂.r = 1 ∧ S.O₂.a 1 = 4 := by
  have hs : ∀ k, 1 ≤ k → k ≤ S.O₂.r → S.O₂.a k = 4 := by
    intro k hk1 hk2
    obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    have hc := S.O₂.flags.comp i (by omega)
    rw [S.O₂.e_eq i (by omega)] at hc
    exact p4Mate_span5 _ hc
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
theorem p4_classify_heights :
    ∀ a < 17, ∀ b < 17, 1 ≤ a → a < b → 4 ≤ b - a → heightB p4B (a - 1) = 1 →
      (∀ j < 17, a ≤ j → j < b → 2 ≤ heightB p4B j) → heightB p4B b = 1 → a = 4 ∧ b = 9 := by
  decide +kernel

/-- **The positive components of span at least `p = 4` of the mate** reduce to `[4, 9]`. -/
theorem p4_classify {A B : ℕ}
    (hc : IsPosComp (profRows p4Mate, profCols p4Mate) A B) (hspan : 4 ≤ B - A) :
    A = 4 ∧ B = 9 := by
  have hA : 1 ≤ A := cols_pos _ (posComp_a hc).1
  have hB : B < Prof.span p4Mate := rows_lt_span _ (posComp_b hc).1
  obtain ⟨h0, hpos, hend⟩ := heights_of_isPosComp p4Mate (B := p4B)
    ⟨0, by rw [translate_zero]; exact p4Mate_cells.symm⟩ hA hB hc
  have hs := p4Mate_span
  exact p4_classify_heights A (by omega) B (by omega) hA hc.1 hspan h0
    (fun j hj hAj hjB => hpos j hAj hjB) hend

/-- **`hocc`**: every positive component of span at least `4` of the mate is an occurrence. -/
theorem p4_hocc (S : Windows.Setting 4 1 (9 - 4) (compProfile p4Mate_comp).schur p4Src p4Mate)
    (hr : S.O₂.r = 1) (h1 : S.O₂.a 1 = 4) : LargeAreOccurrences S := by
  intro A B hc hspan
  have he0 := S.O₂.e_eq 0 (by omega)
  simp only [zero_add] at he0
  obtain ⟨rfl, rfl⟩ := p4_classify hc hspan
  exact ⟨0, by omega, h1.symm, by omega⟩

/-- **The occurrence cell is the composite of the child**: `hchart`. -/
theorem p4_chart (S : Windows.Setting 4 1 (9 - 4) (compProfile p4Mate_comp).schur p4Src p4Mate)
    (hr : S.O₂.r = 1) (h1 : S.O₂.a 1 = 4) :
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
  obtain ⟨-, -, -, -, hw, -⟩ := p4_facts
  have hw' : ∀ k, 1 ≤ k → k < 4 + 1 →
      wordX (p4Mark'.compose cellD) k = wordX (S.cellOf (0 + 1)) k ∧
        wordY (p4Mark'.compose cellD) k = wordY (S.cellOf (0 + 1)) k := by
    intro k hk1 hk
    obtain ⟨c1, c2⟩ := S.words_cellOf_eq hir hk1 (by omega : k ≤ 9 - 4)
    rw [h1, p4Mate_cells] at c1 c2
    obtain ⟨m1, m2⟩ := hw k (by omega)
    exact ⟨(m1.symm.trans (by simpa using c1.symm)), (m2.symm.trans (by simpa using c2.symm))⟩
  obtain ⟨v, hv⟩ := eq_translate_of_window_words hC hK' (p := 4) (w := 1) (by norm_num) hsK hsK'
    (fun k hk1 hk => hw' k hk1 (by omega)) (fun k hk1 hk => hw' k (by omega) hk)
  exact ⟨v, hv⟩

end SkewRestorationClock.Probes
