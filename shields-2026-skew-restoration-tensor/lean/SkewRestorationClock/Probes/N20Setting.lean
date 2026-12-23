/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/N20Setting.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Probes.N20Source
import SkewRestorationClock.Probes.Q4Setting
import SkewRestorationClock.Grid.PairLayout20
import SkewRestorationClock.Grid.MixedTrialChildren

/-!
# The two children of the `N = 20` pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`) and «Private return» (`lem:private-return`).

The `Setting` `pair_setting_unconditional` has the two occurrences `[6, 11]`, `[12, 17]` of one prime in the mate
(`pr_occ`).  Each is a child of the trial (`pr_childSettings`, the cell with the words of `pairMark' ∘ cell`), and
the positive components of span at least `p = 3` of the mate are exactly these two (`pr_kids`).

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Strip
  SkewRestorationClock.Windows SkewRestorationClock.Ribbon SkewRestorationClock.Domino
  SkewRestorationClock.Grid SkewRestorationClock.Cell PowerSeries

/-- **The occurrences of the `Setting`**: `r = 2`, at `6` and `12`, and every large component is one. -/
theorem pr_occ (S : Windows.Setting 3 2 (11 - 6) (compProfile pairMate_comp1).schur pairSrc pairMate)
    (hocc : LargeAreOccurrences S) :
    S.O₂.r = 2 ∧ S.O₂.a 1 = 6 ∧ S.O₂.a 2 = 12 := by
  obtain ⟨i1, hi1, h1, -⟩ := hocc 6 11 pairMate_comp1 (by norm_num)
  obtain ⟨i2, hi2, h2, -⟩ := hocc 12 17 pairMate_comp2 (by norm_num)
  have key : ∀ i, i < S.O₂.r → S.O₂.a (i + 1) = 6 ∨ S.O₂.a (i + 1) = 12 := by
    intro i hi
    have hc := S.O₂.flags.comp i hi
    rw [S.O₂.e_eq i hi] at hc
    exact pairMate_span5 _ hc
  have hr : S.O₂.r = 2 := by
    by_contra hne
    have hr' : S.O₂.r ≤ 1 ∨ 3 ≤ S.O₂.r := by omega
    rcases hr' with hr' | hr'
    · have e1 : i1 = 0 := by omega
      have e2 : i2 = 0 := by omega
      subst e1; subst e2; omega
    · have l1 : S.O₂.a 1 < S.O₂.a 2 := S.O₂.flags.a_inc 0 (by omega)
      have l2 : S.O₂.a 2 < S.O₂.a 3 := S.O₂.flags.a_inc 1 (by omega)
      have k1 : S.O₂.a 1 = 6 ∨ S.O₂.a 1 = 12 := key 0 (by omega)
      have k2 : S.O₂.a 2 = 6 ∨ S.O₂.a 2 = 12 := key 1 (by omega)
      have k3 : S.O₂.a 3 = 6 ∨ S.O₂.a 3 = 12 := key 2 (by omega)
      omega
  have l1 : S.O₂.a 1 < S.O₂.a 2 := S.O₂.flags.a_inc 0 (by omega)
  have hc : i2 = 0 ∨ i2 = 1 := by omega
  have hd : i1 = 0 ∨ i1 = 1 := by omega
  rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;>
    simp only [zero_add, Nat.reduceAdd] at h1 h2 <;> omega

/-- **`LargeAreChildren` of the mate.** -/
theorem pr_kids (S : Windows.Setting 3 2 (11 - 6) (compProfile pairMate_comp1).schur pairSrc pairMate)
    (hocc : LargeAreOccurrences S) (hr : S.O₂.r = 2) (h1 : S.O₂.a 1 = 6) (h2 : S.O₂.a 2 = 12) :
    LargeAreChildren pairMate 3 pairMark'.width 2 prA (fun i => span ((fun _ => cellD) i)) := by
  intro A B hc hs
  rw [pairMark'_width]
  obtain ⟨i, hi, hA, hB⟩ := hocc A B hc hs
  have e := S.O₂.e_eq i hi
  have hi2 : i < 2 := by omega
  interval_cases i
  · simp only [zero_add] at e hA
    exact ⟨0, by omega, by simp [prA]; omega, by simp [prA, cellD_span]; omega⟩
  · simp only [Nat.reduceAdd] at e hA
    exact ⟨1, by omega, by simp [prA]; omega, by simp [prA, cellD_span]; omega⟩

/-- The cell of an occurrence has the words of `pairMark' ∘ cell`. -/
theorem pr_chart (S : Windows.Setting 3 2 (11 - 6) (compProfile pairMate_comp1).schur pairSrc pairMate)
    {k a0 : ℕ} (hk : k < S.O₂.r) (ha : S.O₂.a (k + 1) = a0)
    (hw : ∀ j, j ≤ 5 → wordX prB (a0 + j) = wordX (pairMark'.compose cellD) j ∧
      wordY prB (a0 + j) = wordY (pairMark'.compose cellD) j) :
    ∃ v, S.cellOf (k + 1) = translate v (pairMark'.compose cellD) := by
  have hC := pairMark'_legal.isConnectedSkew_compose cellD_connected
  have hcell : S.cellOf (k + 1) = (compProfile (S.O₂.flags.comp k hk)).cells := by
    simp only [Windows.Setting.cellOf, dif_pos hk]
  have hK' : IsConnectedSkew (S.cellOf (k + 1)) := by
    rw [hcell]; exact Profile.isConnectedSkew_cells _
  have hsK : span (pairMark'.compose cellD) = 3 + 2 := by
    rw [Strip.span_compose_nat pairMark'_legal pairMark'_period cellD_connected, cellD_span,
      pairMark'_width]
  have hsK' : span (S.cellOf (k + 1)) = 3 + 2 := by
    have := S.span_cellOf (k + 1) (by omega)
    rw [if_neg (by omega)] at this
    rw [this]
  have hw' : ∀ j, 1 ≤ j → j < 3 + 2 →
      wordX (pairMark'.compose cellD) j = wordX (S.cellOf (k + 1)) j ∧
        wordY (pairMark'.compose cellD) j = wordY (S.cellOf (k + 1)) j := by
    intro j hj1 hj
    obtain ⟨c1, c2⟩ := S.words_cellOf_eq hk hj1 (by omega : j ≤ 11 - 6)
    rw [ha, pairMate_cells] at c1 c2
    obtain ⟨m1, m2⟩ := hw j (by omega)
    exact ⟨m1.symm.trans c1.symm, m2.symm.trans c2.symm⟩
  obtain ⟨v, hv⟩ := eq_translate_of_window_words hC hK' (p := 3) (w := 2) (by norm_num) hsK hsK'
    (fun j hj1 hj => hw' j hj1 (by omega)) (fun j hj1 hj => hw' j (by omega) hj)
  exact ⟨v, hv⟩

/-- **The two children** of the trial of the pair. -/
theorem pr_childSettings
    (S : Windows.Setting 3 2 (11 - 6) (compProfile pairMate_comp1).schur pairSrc pairMate)
    (hr : S.O₂.r = 2) (h1 : S.O₂.a 1 = 6) (h2 : S.O₂.a 2 = 12) :
    ChildSetting pairMate pairMark' 3 cellD 2 ∧ ChildSetting pairMate pairMark' 3 cellD 4 := by
  obtain ⟨-, -, -, -, hw1, hw2, -⟩ := pr_facts
  obtain ⟨v1, hv1⟩ := pr_chart S (k := 0) (a0 := 6) (by omega) h1 hw1
  obtain ⟨v2, hv2⟩ := pr_chart S (k := 1) (a0 := 12) (by omega) h2 hw2
  refine ⟨⟨9, 5, _, pairSrc, S, 0, v1, by omega, by rw [h1], hv1,
      by rw [cellD_span, pairMark'_width]⟩,
    ⟨9, 5, _, pairSrc, S, 1, v2, by omega, by rw [h2], hv2, by rw [cellD_span, pairMark'_width]⟩⟩

end SkewRestorationClock.Probes
