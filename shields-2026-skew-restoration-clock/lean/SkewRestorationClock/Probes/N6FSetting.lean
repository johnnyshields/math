/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Probes.N6FReading
import SkewRestorationClock.Probes.N6Setting

/-!
# The `Setting`, the source board and the children of the flipped `p = 4`, `w = 2`, `N = 26` pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`) and «Private return» (`lem:private-return`).

With the roles exchanged the mate is `n6Src` and the source `n6Mate`; `n6Flip_setting` is the `Setting` for the
prime of the component `[8, 14]` of `n6Src`, with the two occurrences `[8, 14]`, `[16, 22]` (`nf_occ`).  The
positive components of span at least `p = 4` of the mate are exactly these (`nf_classify`, `nf_kids`), each is a
`ChildSetting` (`nf_childSettings`), and the source board (`nf_source_data`, `nf_board`) comes from `n6_coframe`.

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Strip
  SkewRestorationClock.Windows SkewRestorationClock.Ribbon SkewRestorationClock.Domino
  SkewRestorationClock.Grid SkewRestorationClock.Cell PowerSeries

/-- Every occurrence of span `6` of `n6Mate` satisfies the divisibility of a `Setting` for `p = 4`, `w = 2`. -/
theorem n6Mate_hsrc (O : ProfileOcc n6Mate (compProfile n6Src_comp1).schur 6) :
    ∀ j, j ≤ O.r → ((4 : ℕ) : ℤ) ∣ ((O.e j : ℤ) - O.a j - 2) := by
  have hs : ∀ k, 1 ≤ k → k ≤ O.r → O.a k = 4 ∨ O.a k = 12 := by
    intro k hk1 hk2
    obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    have hc := O.flags.comp i (by omega)
    rw [O.e_eq i (by omega)] at hc
    rcases n6_classify hc (by omega) with ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h
  intro j hj
  change (4 : ℤ) ∣ _
  have hN : O.e O.r = 26 := by rw [O.flags.e_last]; exact n6Mate_span
  rcases Nat.eq_zero_or_pos j with h0 | hj0
  · subst h0
    have e0 : O.e 0 = O.a 1 + 6 := O.e_eq 0 O.r_pos
    have a0 : O.a 0 = 0 := O.flags.a_zero
    have h1 := hs 1 le_rfl O.r_pos
    omega
  · rcases hj.lt_or_eq with hlt | heq
    · have e1 : O.e j = O.a (j + 1) + 6 := O.e_eq j hlt
      have h1 := hs j hj0 hj
      have h2 := hs (j + 1) (by omega) hlt
      omega
    · subst heq
      have h1 := hs O.r hj0 le_rfl
      omega

/-- **The `Setting` of the flipped pair**: mate `n6Src`, source `n6Mate`, prime of `[8, 14]`. -/
theorem n6Flip_setting :
    ∃ S : Windows.Setting 4 2 (14 - 8) (compProfile n6Src_comp1).schur n6Mate n6Src,
      (∃ i, i < S.O₂.r ∧ S.O₂.a (i + 1) = 8) ∧
      ∀ A', IsPosComp (profRows n6Src, profCols n6Src) A' (A' + (14 - 8)) →
        bd toep (window (profRows n6Src) A' (A' + (14 - 8) + 1))
          (window (profCols n6Src) A' (A' + (14 - 8) + 1)) = (compProfile n6Src_comp1).schur →
        ∃ i, i < S.O₂.r ∧ S.O₂.a (i + 1) = A' :=
  Grid.setting_of_component (by norm_num) n6Schur.symm
    (properDet_eq_of_schur_eq n6Schur.symm n6_xi_zero.symm) n6Src_comp1 (by norm_num)
    (by norm_num) n6Mate_hsrc

theorem nf_hm : Prof.span n6Mate = Prof.span n6Src := n6Mate_span.trans n6Src_span.symm

/-- The proper board of the source `n6Mate`, transported to the span of the mate `n6Src`. -/
noncomputable abbrev nfLF : Matrix (Fin (Prof.span n6Src + 1)) (Fin (Prof.span n6Src + 1))
    LambdaField := bcast nf_hm (Prof.properPaddedInverse n6Mate)

set_option maxHeartbeats 1600000 in
/-- **The source data on the mate's index set.** -/
theorem nf_source_data : n6SrcQ (Prof.span n6Src) nfLF := by
  obtain ⟨hS, hs, -⟩ := n6_facts
  have hcR : IsConnectedSkew (skewOf [7] []) := (n6_row_words).1
  have base : n6SrcQ (Prof.span (cellProfile n6B).2) (bdL n6B) :=
    composite_data_of_coframe (ω := markP4W2) (p := 4) (M := 6) (N := 7) (A := m6MateOuter)
      (Rrow := skewOf [7] []) (w := 2) markP4W2_legal markP4W2_period (by norm_num)
      markP4W2_width (by norm_num) hS hs (by omega) hcR (by decide +kernel) (by omega)
      (by decide +kernel) (n6_coframe hS (by omega))
  exact cast_family nf_hm (Prof.properPaddedInverse n6Mate) n6SrcQ
    (q_of_cellProfile n6SrcQ n6_cellProfile_mate base)

/-- **The source board on the mate's index set**: a padded inverse with the same value `χ`. -/
theorem nf_board : ∃ CF IF : Finset (Fin (Prof.span n6Src + 1)),
    IsPaddedInverse (mulMat (Prof.span n6Src) jtSeries) nfLF CF IF ∧
      (0 : Fin (Prof.span n6Src + 1)) ∉ CF ∧ Fin.last (Prof.span n6Src) ∉ IF ∧
      coeff (Prof.span n6Src) (valueV (Prof.span n6Src) nfLF jtSeries) =
        coeff (Prof.span n6Src) (valueV (Prof.span n6Src) (Prof.properPaddedInverse n6Src)
          jtSeries) := by
  have hs1 : SkewGluing.span n6Mate.cells = 26 := by
    have h := Prof.span_cells (P := n6Mate)
    have h2 := n6Mate_span
    unfold Prof.span at h2
    omega
  have hs2 : SkewGluing.span n6Src.cells = 26 := by
    have h := Prof.span_cells (P := n6Src)
    have h2 := n6Src_span
    unfold Prof.span at h2
    omega
  have hpos : 0 < SkewGluing.span n6Mate.cells := by omega
  obtain ⟨CF, IF, hF, h0, hl, hχF⟩ := board_of_profile_bcast n6Mate
    (⟨SkewGluing.span n6Mate.cells, hpos⟩ : ℕ+) rfl (Prof.span n6Src) nf_hm
  obtain ⟨CH, IH, hH, h0H, hlH, hχH⟩ := board_of_profile n6Src
    (⟨SkewGluing.span n6Mate.cells, hpos⟩ : ℕ+) (hs1.trans hs2.symm) (Prof.span n6Src) rfl
  refine ⟨CF, IF, hF, h0, hl, ?_⟩
  have hχH' : coeff (Prof.span n6Src) (valueV (Prof.span n6Src)
      (Prof.properPaddedInverse n6Src) jtSeries) = algebraMap Lambda LambdaField n6Src.schur /
        algebraMap Lambda LambdaField (MvPolynomial.pderiv (⟨SkewGluing.span n6Mate.cells, hpos⟩ : ℕ+)
          n6Src.schur) := hχH
  rw [hχH', n6Schur]
  exact hχF

set_option synthInstance.maxSize 16384 in
set_option synthInstance.maxHeartbeats 3200000 in
theorem nf_classify_heights :
    ∀ a < 26, ∀ b < 26, 1 ≤ a → a < b → 4 ≤ b - a → heightB fB (a - 1) = 1 →
      (∀ j < 26, a ≤ j → j < b → 2 ≤ heightB fB j) → heightB fB b = 1 →
      (a = 8 ∧ b = 14) ∨ (a = 16 ∧ b = 22) := by
  decide +kernel

/-- **The positive components of span at least `p = 4` of the flipped mate** are `[8, 14]`, `[16, 22]`. -/
theorem nf_classify {A B : ℕ}
    (hc : IsPosComp (profRows n6Src, profCols n6Src) A B) (hspan : 4 ≤ B - A) :
    (A = 8 ∧ B = 14) ∨ (A = 16 ∧ B = 22) := by
  have hA : 1 ≤ A := cols_pos _ (posComp_a hc).1
  have hB : B < Prof.span n6Src := rows_lt_span _ (posComp_b hc).1
  obtain ⟨h0, hpos, hend⟩ := heights_of_isPosComp n6Src (B := fB) n6Src_hv hA hB hc
  have hs := n6Src_span
  exact nf_classify_heights A (by omega) B (by omega) hA hc.1 hspan h0
    (fun j hj hAj hjB => hpos j hAj hjB) hend

/-- **`LargeAreChildren` of the flipped mate.** -/
theorem nf_kids : LargeAreChildren n6Src 4 markP4W2.width 2 fA (fun i => span ((fun _ => cellD) i)) := by
  intro A B hc hs
  rw [markP4W2_width]
  rcases nf_classify hc hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨0, by omega, by simp [fA], by simp [fA, cellD_span]⟩
  · exact ⟨1, by omega, by simp [fA], by simp [fA, cellD_span]⟩

/-- **The occurrences of the `Setting`**: `r = 2`, at `8` and `16`. -/
theorem nf_occ (S : Windows.Setting 4 2 (14 - 8) (compProfile n6Src_comp1).schur n6Mate n6Src)
    (h1 : ∃ i, i < S.O₂.r ∧ S.O₂.a (i + 1) = 8)
    (hmax : ∀ A', IsPosComp (profRows n6Src, profCols n6Src) A' (A' + (14 - 8)) →
      bd toep (window (profRows n6Src) A' (A' + (14 - 8) + 1))
        (window (profCols n6Src) A' (A' + (14 - 8) + 1)) = (compProfile n6Src_comp1).schur →
      ∃ i, i < S.O₂.r ∧ S.O₂.a (i + 1) = A') :
    S.O₂.r = 2 ∧ S.O₂.a 1 = 8 ∧ S.O₂.a 2 = 16 := by
  have h2 := hmax 16 (by simpa using n6Src_comp2) (by simpa using n6Src_minor_eq)
  obtain ⟨i1, hi1, h1'⟩ := h1
  obtain ⟨i2, hi2, h2'⟩ := h2
  have key : ∀ i, i < S.O₂.r → S.O₂.a (i + 1) = 8 ∨ S.O₂.a (i + 1) = 16 := by
    intro i hi
    have hc := S.O₂.flags.comp i hi
    rw [S.O₂.e_eq i hi] at hc
    rcases nf_classify hc (by omega) with ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h
  have hr : S.O₂.r = 2 := by
    by_contra hne
    have hr' : S.O₂.r ≤ 1 ∨ 3 ≤ S.O₂.r := by omega
    rcases hr' with hr' | hr'
    · have e1 : i1 = 0 := by omega
      have e2 : i2 = 0 := by omega
      subst e1; subst e2; omega
    · have l1 : S.O₂.a 1 < S.O₂.a 2 := S.O₂.flags.a_inc 0 (by omega)
      have l2 : S.O₂.a 2 < S.O₂.a 3 := S.O₂.flags.a_inc 1 (by omega)
      have k1 : S.O₂.a 1 = 8 ∨ S.O₂.a 1 = 16 := key 0 (by omega)
      have k2 : S.O₂.a 2 = 8 ∨ S.O₂.a 2 = 16 := key 1 (by omega)
      have k3 : S.O₂.a 3 = 8 ∨ S.O₂.a 3 = 16 := key 2 (by omega)
      omega
  have l1 : S.O₂.a 1 < S.O₂.a 2 := S.O₂.flags.a_inc 0 (by omega)
  have hc : i2 = 0 ∨ i2 = 1 := by omega
  have hd : i1 = 0 ∨ i1 = 1 := by omega
  rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;>
    simp only [zero_add, Nat.reduceAdd] at h1' h2' <;> omega

/-- The cell of an occurrence has the words of `markP4W2 ∘ cell`. -/
theorem nf_chart (S : Windows.Setting 4 2 (14 - 8) (compProfile n6Src_comp1).schur n6Mate n6Src)
    {k a0 : ℕ} (hk : k < S.O₂.r) (ha : S.O₂.a (k + 1) = a0)
    (hw : ∀ j, j ≤ 6 → wordX fB (a0 + j) = wordX (markP4W2.compose cellD) j ∧
      wordY fB (a0 + j) = wordY (markP4W2.compose cellD) j) :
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
    obtain ⟨c1, c2⟩ := S.words_cellOf_eq hk hj1 (by omega : j ≤ 14 - 8)
    obtain ⟨d1, d2⟩ := words_of_cellProfile nf_B_connected n6_cellProfile_src (S.O₂.a (k + 1) + j)
    rw [ha] at c1 c2 d1 d2
    obtain ⟨m1, m2⟩ := hw j (by omega)
    exact ⟨m1.symm.trans (d1.symm.trans c1.symm), m2.symm.trans (d2.symm.trans c2.symm)⟩
  obtain ⟨v, hv⟩ := eq_translate_of_window_words hC hK' (p := 4) (w := 2) (by norm_num) hsK hsK'
    (fun j hj1 hj => hw' j hj1 (by omega)) (fun j hj1 hj => hw' j (by omega) hj)
  exact ⟨v, hv⟩

/-- **The two children** of the trial of the flipped pair. -/
theorem nf_childSettings
    (S : Windows.Setting 4 2 (14 - 8) (compProfile n6Src_comp1).schur n6Mate n6Src)
    (hr : S.O₂.r = 2) (h1 : S.O₂.a 1 = 8) (h2 : S.O₂.a 2 = 16) :
    ChildSetting n6Src markP4W2 4 cellD 2 ∧ ChildSetting n6Src markP4W2 4 cellD 4 := by
  obtain ⟨-, -, -, -, hw1, hw2, -⟩ := nf_facts
  obtain ⟨v1, hv1⟩ := nf_chart S (k := 0) (a0 := 8) (by omega) h1 hw1
  obtain ⟨v2, hv2⟩ := nf_chart S (k := 1) (a0 := 16) (by omega) h2 hw2
  refine ⟨⟨16, 6, _, n6Mate, S, 0, v1, by omega, by rw [h1], hv1,
      by rw [cellD_span, markP4W2_width]⟩,
    ⟨16, 6, _, n6Mate, S, 1, v2, by omega, by rw [h2], hv2, by rw [cellD_span, markP4W2_width]⟩⟩

end SkewRestorationClock.Probes
