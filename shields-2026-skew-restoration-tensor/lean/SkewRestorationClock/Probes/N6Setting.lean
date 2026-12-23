/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/N6Setting.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Probes.N6Source
import SkewRestorationClock.Probes.Q4Setting
import SkewRestorationClock.Grid.MixedTrialChildren

/-!
# The two children of the `p = 4`, `w = 2`, `N = 26` pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`) and «Private return» (`lem:private-return`).

The `Setting` `n6_setting` has the two occurrences `[4, 10]`, `[12, 18]` of one prime in the mate
(`n6_occ`).  Each is a child of the trial: `n6_childSettings` (`ChildSetting` at the coarse positions `1` and
`3`, the cell with the words of `markP4W2 ∘ cell`), and the positive components of span at least `p` of the mate
are exactly these two (`n6_kids`, `LargeAreChildren`).

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Strip
  SkewRestorationClock.Windows SkewRestorationClock.Ribbon SkewRestorationClock.Domino
  SkewRestorationClock.Grid SkewRestorationClock.Cell PowerSeries

set_option synthInstance.maxSize 16384 in
set_option synthInstance.maxHeartbeats 3200000 in
theorem n6_classify_heights :
    ∀ a < 26, ∀ b < 26, 1 ≤ a → a < b → 4 ≤ b - a → heightB n6B (a - 1) = 1 →
      (∀ j < 26, a ≤ j → j < b → 2 ≤ heightB n6B j) → heightB n6B b = 1 →
      (a = 4 ∧ b = 10) ∨ (a = 12 ∧ b = 18) := by
  decide +kernel

/-- **The positive components of span at least `p = 4` of the mate** are `[4, 10]`, `[12, 18]`. -/
theorem n6_classify {A B : ℕ}
    (hc : IsPosComp (profRows n6Mate, profCols n6Mate) A B) (hspan : 4 ≤ B - A) :
    (A = 4 ∧ B = 10) ∨ (A = 12 ∧ B = 18) := by
  have hA : 1 ≤ A := cols_pos _ (posComp_a hc).1
  have hB : B < Prof.span n6Mate := rows_lt_span _ (posComp_b hc).1
  obtain ⟨h0, hpos, hend⟩ := heights_of_isPosComp n6Mate (B := n6B) n6Mate_hv hA hB hc
  have hs := n6Mate_span
  exact n6_classify_heights A (by omega) B (by omega) hA hc.1 hspan h0
    (fun j hj hAj hjB => hpos j hAj hjB) hend

/-- **`LargeAreChildren` of the mate.** -/
theorem n6_kids : LargeAreChildren n6Mate 4 markP4W2.width 2 n6A (fun i => span ((fun _ => cellD) i)) := by
  intro A B hc hs
  rw [markP4W2_width]
  rcases n6_classify hc hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨0, by omega, by simp [n6A], by simp [n6A, cellD_span]⟩
  · exact ⟨1, by omega, by simp [n6A], by simp [n6A, cellD_span]⟩

/-- **The occurrences of the `Setting`**: `r = 2`, at `4` and `12`. -/
theorem n6_occ (S : Windows.Setting 4 2 6 (compProfile n6Mate_comp2).schur n6Src n6Mate)
    (h2 : ∃ i, i < S.O₂.r ∧ S.O₂.a (i + 1) = 12) (h1 : ∃ i, i < S.O₂.r ∧ S.O₂.a (i + 1) = 4) :
    S.O₂.r = 2 ∧ S.O₂.a 1 = 4 ∧ S.O₂.a 2 = 12 := by
  have hr := n6_mate_occ_two S.O₂ h2 h1
  obtain ⟨i2, hi2, ha2⟩ := h2
  obtain ⟨i1, hi1, ha1⟩ := h1
  have l1 : S.O₂.a 1 < S.O₂.a 2 := S.O₂.flags.a_inc 0 (by omega)
  have hc : i2 = 0 ∨ i2 = 1 := by omega
  have hd : i1 = 0 ∨ i1 = 1 := by omega
  rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> simp_all

/-- The cell of an occurrence has the words of `markP4W2 ∘ cell`. -/
theorem n6_chart (S : Windows.Setting 4 2 6 (compProfile n6Mate_comp2).schur n6Src n6Mate)
    {k a0 : ℕ} (hk : k < S.O₂.r) (ha : S.O₂.a (k + 1) = a0)
    (hw : ∀ j, j ≤ 6 → wordX n6B (a0 + j) = wordX (markP4W2.compose cellD) j ∧
      wordY n6B (a0 + j) = wordY (markP4W2.compose cellD) j) :
    ∃ v, S.cellOf (k + 1) = translate v (markP4W2.compose cellD) := by
  have hC := markP4W2_legal.isConnectedSkew_compose cellD_connected
  have hcell : S.cellOf (k + 1) = (compProfile (S.O₂.flags.comp k hk)).cells := by
    simp only [Windows.Setting.cellOf, dif_pos hk]
  have hK' : IsConnectedSkew (S.cellOf (k + 1)) := by
    rw [hcell]; exact Profile.isConnectedSkew_cells _
  have hsK : span (markP4W2.compose cellD) = 4 + 2 := by
    rw [Strip.span_compose_nat markP4W2_legal markP4W2_period cellD_connected, cellD_span,
      markP4W2_width]
  have hsK' : span (S.cellOf (k + 1)) = 4 + 2 := by
    have := S.span_cellOf (k + 1) (by omega)
    rw [if_neg (by omega)] at this
    rw [this]
  have hw' : ∀ j, 1 ≤ j → j < 4 + 2 →
      wordX (markP4W2.compose cellD) j = wordX (S.cellOf (k + 1)) j ∧
        wordY (markP4W2.compose cellD) j = wordY (S.cellOf (k + 1)) j := by
    intro j hj1 hj
    obtain ⟨c1, c2⟩ := S.words_cellOf_eq hk hj1 (by omega : j ≤ 6)
    obtain ⟨d1, d2⟩ := words_of_cellProfile n6_B_connected n6_cellProfile_mate (S.O₂.a (k + 1) + j)
    rw [ha] at c1 c2 d1 d2
    obtain ⟨m1, m2⟩ := hw j (by omega)
    exact ⟨m1.symm.trans (d1.symm.trans c1.symm), m2.symm.trans (d2.symm.trans c2.symm)⟩
  obtain ⟨v, hv⟩ := eq_translate_of_window_words hC hK' (p := 4) (w := 2) (by norm_num) hsK hsK'
    (fun j hj1 hj => hw' j hj1 (by omega)) (fun j hj1 hj => hw' j (by omega) hj)
  exact ⟨v, hv⟩

/-- **The two children** of the trial of the pair. -/
theorem n6_childSettings :
    ChildSetting n6Mate markP4W2 4 cellD 1 ∧ ChildSetting n6Mate markP4W2 4 cellD 3 := by
  obtain ⟨S, h2, hmax⟩ := n6_setting
  have h1 := hmax 4 n6Mate_comp1 n6_minor_eq
  obtain ⟨hr, ha1, ha2⟩ := n6_occ S h2 h1
  obtain ⟨-, -, -, -, hw1, hw2, -⟩ := n6_facts
  obtain ⟨v1, hv1⟩ := n6_chart S (k := 0) (a0 := 4) (by omega) ha1 hw1
  obtain ⟨v2, hv2⟩ := n6_chart S (k := 1) (a0 := 12) (by omega) ha2 hw2
  refine ⟨⟨16, 6, _, n6Src, S, 0, v1, by omega, by rw [ha1], hv1, by rw [cellD_span, markP4W2_width]⟩,
    ⟨16, 6, _, n6Src, S, 1, v2, by omega, by rw [ha2], hv2, by rw [cellD_span, markP4W2_width]⟩⟩

end SkewRestorationClock.Probes
