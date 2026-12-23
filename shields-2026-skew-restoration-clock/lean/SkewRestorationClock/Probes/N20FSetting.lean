/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Probes.N20FReading
import SkewRestorationClock.Probes.N20Setting

/-!
# The `Setting`, the source board and the children of the flipped `N = 20` pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`) and «Private return» (`lem:private-return`), at `w = p - 1`.

With the roles exchanged the mate is `pairSrc` and the source `pairMate`; `pairFlip_setting` is the `Setting`
for the prime of the component `[3, 8]` of `pairSrc`.  Its occurrences are `[3, 8]`, `[9, 14]` (`pg_occ`), the
positive components of span at least `p = 3` of the mate are exactly these (`pg_classify`, `pg_kids`), and the
source board (`pg_source_data`, `pg_board`) comes from `pair_coframe`.

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Strip
  SkewRestorationClock.Windows SkewRestorationClock.Ribbon SkewRestorationClock.Domino
  SkewRestorationClock.Grid SkewRestorationClock.Cell PowerSeries

/-- Every occurrence of span `5` of `pairMate` satisfies the divisibility of a `Setting` for `p = 3`, `w = 2`. -/
theorem pairMate_hsrc (O : ProfileOcc pairMate (compProfile pairSrc_comp1).schur 5) :
    ∀ j, j ≤ O.r → ((3 : ℕ) : ℤ) ∣ ((O.e j : ℤ) - O.a j - 2) := by
  have hs : ∀ k, 1 ≤ k → k ≤ O.r → O.a k = 6 ∨ O.a k = 12 := by
    intro k hk1 hk2
    obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    have hc := O.flags.comp i (by omega)
    rw [O.e_eq i (by omega)] at hc
    exact pairMate_span5 _ hc
  intro j hj
  change (3 : ℤ) ∣ _
  have hN : O.e O.r = 20 := by rw [O.flags.e_last]; exact pairMate_span
  rcases Nat.eq_zero_or_pos j with h0 | hj0
  · subst h0
    have e0 : O.e 0 = O.a 1 + 5 := O.e_eq 0 O.r_pos
    have a0 : O.a 0 = 0 := O.flags.a_zero
    have h1 := hs 1 le_rfl O.r_pos
    omega
  · rcases hj.lt_or_eq with hlt | heq
    · have e1 : O.e j = O.a (j + 1) + 5 := O.e_eq j hlt
      have h1 := hs j hj0 hj
      have h2 := hs (j + 1) (by omega) hlt
      omega
    · subst heq
      have h1 := hs O.r hj0 le_rfl
      omega

/-- **The `Setting` of the flipped pair**: mate `pairSrc`, source `pairMate`, prime of `[3, 8]`. -/
theorem pairFlip_setting :
    ∃ S : Windows.Setting 3 2 (8 - 3) (compProfile pairSrc_comp1).schur pairMate pairSrc,
      (∃ i, i < S.O₂.r ∧ S.O₂.a (i + 1) = 3) ∧
      ∀ A', IsPosComp (profRows pairSrc, profCols pairSrc) A' (A' + (8 - 3)) →
        bd toep (window (profRows pairSrc) A' (A' + (8 - 3) + 1))
          (window (profCols pairSrc) A' (A' + (8 - 3) + 1)) = (compProfile pairSrc_comp1).schur →
        ∃ i, i < S.O₂.r ∧ S.O₂.a (i + 1) = A' :=
  Grid.setting_of_component (by norm_num) pairSchur.symm
    (properDet_eq_of_schur_eq pairSchur.symm pair_xi_zero.symm) pairSrc_comp1 (by norm_num)
    (by norm_num) pairMate_hsrc

theorem pg_hm : Prof.span pairMate = Prof.span pairSrc := pairMate_span.trans pairSrc_span.symm

/-- The proper board of the source `pairMate`, transported to the span of the mate `pairSrc`. -/
noncomputable abbrev pgLF : Matrix (Fin (Prof.span pairSrc + 1)) (Fin (Prof.span pairSrc + 1))
    LambdaField := bcast pg_hm (Prof.properPaddedInverse pairMate)

theorem pg_cellProfile_mate : cellProfile gB = ⟨9, pairSrc⟩ := pr_cellProfile_src

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem pg_outer_facts :
    IsConnectedSkew matOuter ∧ span matOuter = 6 ∧ heightB matOuter 0 = 1 ∧ heightB matOuter 5 = 1 := by
  decide +kernel

set_option maxHeartbeats 1600000 in
/-- **The source data on the mate's index set.** -/
theorem pg_source_data : prSrcQ (Prof.span pairSrc) pgLF := by
  obtain ⟨hS, hs, -, -⟩ := pg_outer_facts
  have hcR : IsConnectedSkew (skewOf [7] []) := (pair_row_words).1
  have base : prSrcQ (Prof.span (cellProfile (pairMark'.compose matOuter)).2)
      (bdL (pairMark'.compose matOuter)) :=
    composite_data_of_coframe_wp1 (ω := pairMark') (p := 3) (M := 6) (N := 7) (A := matOuter)
      (Rrow := skewOf [7] []) (w := 2) pairMark'_legal pairMark'_period (by norm_num)
      pairMark'_width (by norm_num) hS hs (by omega) hcR (by decide +kernel) (by omega)
      (by decide +kernel) (pair_coframe hS (by omega))
  exact cast_family pg_hm (Prof.properPaddedInverse pairMate) prSrcQ
    (q_of_cellProfile prSrcQ pr_cellProfile_mate base)

/-- **The source board on the mate's index set**: a padded inverse with the same value `χ`. -/
theorem pg_board : ∃ CF IF : Finset (Fin (Prof.span pairSrc + 1)),
    IsPaddedInverse (mulMat (Prof.span pairSrc) jtSeries) pgLF CF IF ∧
      (0 : Fin (Prof.span pairSrc + 1)) ∉ CF ∧ Fin.last (Prof.span pairSrc) ∉ IF ∧
      coeff (Prof.span pairSrc) (valueV (Prof.span pairSrc) pgLF jtSeries) =
        coeff (Prof.span pairSrc) (valueV (Prof.span pairSrc) (Prof.properPaddedInverse pairSrc)
          jtSeries) := by
  have hs1 : SkewGluing.span pairMate.cells = 20 := by
    have h := Prof.span_cells (P := pairMate)
    have h2 := pairMate_span
    unfold Prof.span at h2
    omega
  have hs2 : SkewGluing.span pairSrc.cells = 20 := by
    have h := Prof.span_cells (P := pairSrc)
    have h2 := pairSrc_span
    unfold Prof.span at h2
    omega
  have hpos : 0 < SkewGluing.span pairMate.cells := by omega
  obtain ⟨CF, IF, hF, h0, hl, hχF⟩ := board_of_profile_bcast pairMate
    (⟨SkewGluing.span pairMate.cells, hpos⟩ : ℕ+) rfl (Prof.span pairSrc) pg_hm
  obtain ⟨CH, IH, hH, h0H, hlH, hχH⟩ := board_of_profile pairSrc
    (⟨SkewGluing.span pairMate.cells, hpos⟩ : ℕ+) (hs1.trans hs2.symm) (Prof.span pairSrc) rfl
  refine ⟨CF, IF, hF, h0, hl, ?_⟩
  have hχH' : coeff (Prof.span pairSrc) (valueV (Prof.span pairSrc)
      (Prof.properPaddedInverse pairSrc) jtSeries) = algebraMap Lambda LambdaField pairSrc.schur /
        algebraMap Lambda LambdaField (MvPolynomial.pderiv (⟨SkewGluing.span pairMate.cells, hpos⟩ : ℕ+)
          pairSrc.schur) := hχH
  rw [hχH', pairSchur]
  exact hχF

set_option synthInstance.maxSize 16384 in
set_option synthInstance.maxHeartbeats 3200000 in
theorem pg_classify_heights :
    ∀ a < 20, ∀ b < 20, 1 ≤ a → a < b → 3 ≤ b - a → heightB gB (a - 1) = 1 →
      (∀ j < 20, a ≤ j → j < b → 2 ≤ heightB gB j) → heightB gB b = 1 →
      (a = 3 ∧ b = 8) ∨ (a = 9 ∧ b = 14) := by
  decide +kernel

/-- **The positive components of span at least `p = 3` of the flipped mate** are `[3, 8]`, `[9, 14]`. -/
theorem pg_classify {A B : ℕ}
    (hc : IsPosComp (profRows pairSrc, profCols pairSrc) A B) (hspan : 3 ≤ B - A) :
    (A = 3 ∧ B = 8) ∨ (A = 9 ∧ B = 14) := by
  have hA : 1 ≤ A := cols_pos _ (posComp_a hc).1
  have hB : B < Prof.span pairSrc := rows_lt_span _ (posComp_b hc).1
  obtain ⟨h0, hpos, hend⟩ := heights_of_isPosComp pairSrc (B := gB)
    ⟨0, by rw [translate_zero]; exact pairSrc_cells.symm⟩ hA hB hc
  have hs := pairSrc_span
  exact pg_classify_heights A (by omega) B (by omega) hA hc.1 hspan h0
    (fun j hj hAj hjB => hpos j hAj hjB) hend

/-- **`LargeAreChildren` of the flipped mate.** -/
theorem pg_kids : LargeAreChildren pairSrc 3 pairMark'.width 2 gA (fun i => span ((fun _ => cellD) i)) := by
  intro A B hc hs
  rw [pairMark'_width]
  rcases pg_classify hc hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨0, by omega, by simp [gA], by simp [gA, cellD_span]⟩
  · exact ⟨1, by omega, by simp [gA], by simp [gA, cellD_span]⟩

/-- **The occurrences of the `Setting`**: `r = 2`, at `3` and `9`. -/
theorem pg_occ (S : Windows.Setting 3 2 (8 - 3) (compProfile pairSrc_comp1).schur pairMate pairSrc)
    (h1 : ∃ i, i < S.O₂.r ∧ S.O₂.a (i + 1) = 3)
    (hmax : ∀ A', IsPosComp (profRows pairSrc, profCols pairSrc) A' (A' + (8 - 3)) →
      bd toep (window (profRows pairSrc) A' (A' + (8 - 3) + 1))
        (window (profCols pairSrc) A' (A' + (8 - 3) + 1)) = (compProfile pairSrc_comp1).schur →
      ∃ i, i < S.O₂.r ∧ S.O₂.a (i + 1) = A') :
    S.O₂.r = 2 ∧ S.O₂.a 1 = 3 ∧ S.O₂.a 2 = 9 := by
  have h2 := hmax 9 (by simpa using pairSrc_comp2) (by
    have := pair_minor_src9
    rw [pairSrc_f1, pairF_eq_minor]
    simpa using this)
  obtain ⟨i1, hi1, h1'⟩ := h1
  obtain ⟨i2, hi2, h2'⟩ := h2
  have key : ∀ i, i < S.O₂.r → S.O₂.a (i + 1) = 3 ∨ S.O₂.a (i + 1) = 9 := by
    intro i hi
    have hc := S.O₂.flags.comp i hi
    rw [S.O₂.e_eq i hi] at hc
    exact pairSrc_span5 _ hc
  have hr : S.O₂.r = 2 := by
    by_contra hne
    have hr' : S.O₂.r ≤ 1 ∨ 3 ≤ S.O₂.r := by omega
    rcases hr' with hr' | hr'
    · have e1 : i1 = 0 := by omega
      have e2 : i2 = 0 := by omega
      subst e1; subst e2; omega
    · have l1 : S.O₂.a 1 < S.O₂.a 2 := S.O₂.flags.a_inc 0 (by omega)
      have l2 : S.O₂.a 2 < S.O₂.a 3 := S.O₂.flags.a_inc 1 (by omega)
      have k1 : S.O₂.a 1 = 3 ∨ S.O₂.a 1 = 9 := key 0 (by omega)
      have k2 : S.O₂.a 2 = 3 ∨ S.O₂.a 2 = 9 := key 1 (by omega)
      have k3 : S.O₂.a 3 = 3 ∨ S.O₂.a 3 = 9 := key 2 (by omega)
      omega
  have l1 : S.O₂.a 1 < S.O₂.a 2 := S.O₂.flags.a_inc 0 (by omega)
  have hc : i2 = 0 ∨ i2 = 1 := by omega
  have hd : i1 = 0 ∨ i1 = 1 := by omega
  rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;>
    simp only [zero_add, Nat.reduceAdd] at h1' h2' <;> omega

/-- The cell of an occurrence has the words of `pairMark' ∘ cell`. -/
theorem pg_chart (S : Windows.Setting 3 2 (8 - 3) (compProfile pairSrc_comp1).schur pairMate pairSrc)
    {k a0 : ℕ} (hk : k < S.O₂.r) (ha : S.O₂.a (k + 1) = a0)
    (hw : ∀ j, j ≤ 5 → wordX gB (a0 + j) = wordX (pairMark'.compose cellD) j ∧
      wordY gB (a0 + j) = wordY (pairMark'.compose cellD) j) :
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
    obtain ⟨c1, c2⟩ := S.words_cellOf_eq hk hj1 (by omega : j ≤ 8 - 3)
    rw [ha, pairSrc_cells] at c1 c2
    obtain ⟨m1, m2⟩ := hw j (by omega)
    exact ⟨m1.symm.trans c1.symm, m2.symm.trans c2.symm⟩
  obtain ⟨v, hv⟩ := eq_translate_of_window_words hC hK' (p := 3) (w := 2) (by norm_num) hsK hsK'
    (fun j hj1 hj => hw' j hj1 (by omega)) (fun j hj1 hj => hw' j (by omega) hj)
  exact ⟨v, hv⟩

/-- **The two children** of the trial of the flipped pair. -/
theorem pg_childSettings
    (S : Windows.Setting 3 2 (8 - 3) (compProfile pairSrc_comp1).schur pairMate pairSrc)
    (hr : S.O₂.r = 2) (h1 : S.O₂.a 1 = 3) (h2 : S.O₂.a 2 = 9) :
    ChildSetting pairSrc pairMark' 3 cellD 1 ∧ ChildSetting pairSrc pairMark' 3 cellD 3 := by
  obtain ⟨-, -, -, -, hw1, hw2, -⟩ := pg_facts
  obtain ⟨v1, hv1⟩ := pg_chart S (k := 0) (a0 := 3) (by omega) h1 hw1
  obtain ⟨v2, hv2⟩ := pg_chart S (k := 1) (a0 := 9) (by omega) h2 hw2
  refine ⟨⟨9, 5, _, pairMate, S, 0, v1, by omega, by rw [h1], hv1,
      by rw [cellD_span, pairMark'_width]⟩,
    ⟨9, 5, _, pairMate, S, 1, v2, by omega, by rw [h2], hv2, by rw [cellD_span, pairMark'_width]⟩⟩

end SkewRestorationClock.Probes
