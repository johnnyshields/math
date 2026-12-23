/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/Q4Setting.lean (private return on a chart source (privateReturnFinal_chart_source), N3 adapter)
import SkewRestorationClock.Probes.Q4Source
import SkewRestorationClock.Grid.LargeOnGridOcc
import SkewRestorationClock.Strip.WordsGridWitness

/-!
# The `Setting` of the `p = 4`, `w = 2` pair against its trial

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`) and «Private return» (`lem:private-return`).

`q4_setting` has one occurrence of the prime in the mate, at `[4, 10]` (`q4_setting_facts`), the only positive
component of span at least `p = 4` of the mate (`q4_classify`, `q4_hocc`); its cell has the words of
`markP4W2 ∘ cell` (`q4_chart`).

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Strip
  SkewRestorationClock.Windows SkewRestorationClock.Ribbon SkewRestorationClock.Domino
  SkewRestorationClock.Grid SkewRestorationClock.Cell PowerSeries

/-- The words of the cell diagram of the profile of a connected board are those of the board. -/
theorem words_of_cellProfile {B : Diagram} (hB : IsConnectedSkew B) {n : ℕ} {P : Profile n}
    (h : cellProfile B = ⟨n, P⟩) (k : ℕ) :
    wordX P.cells k = wordX B k ∧ wordY P.cells k = wordY B k := by
  have h1 := wordX_cellProfile hB (k := k)
  have h2 := wordY_cellProfile hB (k := k)
  generalize cellProfile B = c at h1 h2 h
  subst h
  exact ⟨h1.symm, h2.symm⟩

/-- **The occurrence list of the `Setting` of the pair**: one occurrence, at `4`. -/
theorem q4_setting_facts (S : Windows.Setting 4 2 6 (compProfile q4Mate_comp).schur q4Src q4Mate)
    (h : ∃ i, i < S.O₂.r ∧ S.O₂.a (i + 1) = 4) : S.O₂.r = 1 ∧ S.O₂.a 1 = 4 := by
  have hr1 := q4_mate_occ_r S.O₂
  have hr : S.O₂.r = 1 := by have := S.O₂.r_pos; omega
  obtain ⟨i, hi, hai⟩ := h
  obtain rfl : i = 0 := by omega
  exact ⟨hr, hai⟩

set_option synthInstance.maxSize 16384 in
set_option synthInstance.maxHeartbeats 1600000 in
theorem q4_classify_heights :
    ∀ a < 18, ∀ b < 18, 1 ≤ a → a < b → 4 ≤ b - a → heightB q4B (a - 1) = 1 →
      (∀ j < 18, a ≤ j → j < b → 2 ≤ heightB q4B j) → heightB q4B b = 1 → a = 4 ∧ b = 10 := by
  decide +kernel

/-- **The positive components of span at least `p = 4` of the mate** reduce to `[4, 10]`. -/
theorem q4_classify {A B : ℕ}
    (hc : IsPosComp (profRows q4Mate, profCols q4Mate) A B) (hspan : 4 ≤ B - A) :
    A = 4 ∧ B = 10 := by
  have hA : 1 ≤ A := cols_pos _ (posComp_a hc).1
  have hB : B < Prof.span q4Mate := rows_lt_span _ (posComp_b hc).1
  obtain ⟨h0, hpos, hend⟩ := heights_of_isPosComp q4Mate (B := q4B) q4Mate_hv hA hB hc
  have hs := q4Mate_span
  exact q4_classify_heights A (by omega) B (by omega) hA hc.1 hspan h0
    (fun j hj hAj hjB => hpos j hAj hjB) hend

/-- **`hocc`**: every positive component of span at least `4` of the mate is an occurrence. -/
theorem q4_hocc (S : Windows.Setting 4 2 6 (compProfile q4Mate_comp).schur q4Src q4Mate)
    (hr : S.O₂.r = 1) (h1 : S.O₂.a 1 = 4) : LargeAreOccurrences S := by
  intro A B hc hspan
  have he0 := S.O₂.e_eq 0 (by omega)
  simp only [zero_add] at he0
  obtain ⟨rfl, rfl⟩ := q4_classify hc hspan
  exact ⟨0, by omega, h1.symm, by omega⟩

/-- **The occurrence cell is the composite of the child**: `hchart`. -/
theorem q4_chart (S : Windows.Setting 4 2 6 (compProfile q4Mate_comp).schur q4Src q4Mate)
    (hr : S.O₂.r = 1) (h1 : S.O₂.a 1 = 4) :
    ∀ i, i < 1 → ∃ v, S.cellOf (i + 1) = translate v (markP4W2.compose cellD) := by
  intro i hi
  obtain rfl : i = 0 := by omega
  have hir : 0 < S.O₂.r := by omega
  have hC := markP4W2_legal.isConnectedSkew_compose cellD_connected
  have hcell : S.cellOf (0 + 1) = (compProfile (S.O₂.flags.comp 0 hir)).cells := by
    simp only [Windows.Setting.cellOf, dif_pos hir]
  have hK' : IsConnectedSkew (S.cellOf (0 + 1)) := by
    rw [hcell]; exact Profile.isConnectedSkew_cells _
  have hsK : span (markP4W2.compose cellD) = 4 + 2 := by
    rw [Strip.span_compose_nat markP4W2_legal markP4W2_period cellD_connected, cellD_span,
      markP4W2_width]
  have hsK' : span (S.cellOf (0 + 1)) = 4 + 2 := by
    have := S.span_cellOf (0 + 1) (by omega)
    rw [if_neg (by omega)] at this
    rw [this]
  obtain ⟨-, -, -, -, hw, -⟩ := q4_facts
  have hw' : ∀ k, 1 ≤ k → k < 4 + 2 →
      wordX (markP4W2.compose cellD) k = wordX (S.cellOf (0 + 1)) k ∧
        wordY (markP4W2.compose cellD) k = wordY (S.cellOf (0 + 1)) k := by
    intro k hk1 hk
    obtain ⟨c1, c2⟩ := S.words_cellOf_eq hir hk1 (by omega : k ≤ 6)
    obtain ⟨d1, d2⟩ := words_of_cellProfile q4_B_connected q4_cellProfile_mate (4 + k)
    rw [h1] at c1 c2
    obtain ⟨m1, m2⟩ := hw k (by omega)
    exact ⟨m1.symm.trans (d1.symm.trans c1.symm), m2.symm.trans (d2.symm.trans c2.symm)⟩
  obtain ⟨v, hv⟩ := eq_translate_of_window_words hC hK' (p := 4) (w := 2) (by norm_num) hsK hsK'
    (fun k hk1 hk => hw' k hk1 (by omega)) (fun k hk1 hk => hw' k (by omega) hk)
  exact ⟨v, hv⟩

end SkewRestorationClock.Probes
