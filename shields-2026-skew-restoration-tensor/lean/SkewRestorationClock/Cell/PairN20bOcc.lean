/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/PairN20bOcc.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Cell.PairN20b

/-!
# The cell and the `Setting` of the `N = 20` pair with a nonspanning first head

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`).

The mate `b20Mate` has the unique positive component of span `5`, `[9, 14]`, and the partner
`b20Partner` the unique one `[6, 11]`; the window minors are the minor `pairF` of the `N = 20` pair.
`b20_setting` is the `Windows.Setting` `p = 3`, `w = 2` with the mate component `[9, 14]`, whose
first opening `9` exceeds `s = 5`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon

def b20MateFlags : Finset ℕ × Finset ℕ :=
  ({2, 3, 5, 6, 8, 11, 12, 14, 15, 17, 18}, {1, 3, 4, 6, 7, 9, 10, 12, 15, 16, 18})

def b20PartnerFlags : Finset ℕ × Finset ℕ :=
  ({2, 3, 5, 8, 9, 11, 12, 14, 15, 17, 18}, {1, 3, 4, 6, 7, 9, 12, 13, 15, 16, 18})

theorem b20Mate_flags : (profRows b20Mate, profCols b20Mate) = b20MateFlags := by
  rw [b20Mate_rows, b20Mate_cols]; rfl

theorem b20Partner_flags : (profRows b20Partner, profCols b20Partner) = b20PartnerFlags := by
  rw [b20Partner_rows, b20Partner_cols]; rfl

theorem b20MateFlags_hAt_zero (k : ℕ) (hk : 19 ≤ k) : hAt b20MateFlags k = 0 := by
  induction k, hk using Nat.le_induction with
  | base => decide +kernel
  | succ k hk ih =>
    rw [hAt_succ, ih, step]
    have h1 : k ∉ b20MateFlags.1 := by
      simp only [b20MateFlags, Finset.mem_insert, Finset.mem_singleton]; omega
    have h2 : k ∉ b20MateFlags.2 := by
      simp only [b20MateFlags, Finset.mem_insert, Finset.mem_singleton]; omega
    simp [h1, h2]

theorem b20PartnerFlags_hAt_zero (k : ℕ) (hk : 19 ≤ k) : hAt b20PartnerFlags k = 0 := by
  induction k, hk using Nat.le_induction with
  | base => decide +kernel
  | succ k hk ih =>
    rw [hAt_succ, ih, step]
    have h1 : k ∉ b20PartnerFlags.1 := by
      simp only [b20PartnerFlags, Finset.mem_insert, Finset.mem_singleton]; omega
    have h2 : k ∉ b20PartnerFlags.2 := by
      simp only [b20PartnerFlags, Finset.mem_insert, Finset.mem_singleton]; omega
    simp [h1, h2]

/-- **The only positive component of span `5` of the mate is `[9, 14]`.** -/
theorem b20Mate_span5 (a : ℕ) (h : IsPosComp (profRows b20Mate, profCols b20Mate) a (a + 5)) :
    a = 9 := by
  rw [b20Mate_flags, isPosComp_iff_bdd] at h
  have key : ∀ a < 21, (a < a + 5 ∧ hAt b20MateFlags a = 0 ∧
      (∀ j < a + 5, a ≤ j → 0 < hAt b20MateFlags (j + 1)) ∧ hAt b20MateFlags (a + 5 + 1) = 0) →
      a = 9 := by decide +kernel
  have hlt : a < 21 := by
    by_contra hge
    push Not at hge
    have := h.2.2.1 a (by omega) (le_refl a)
    rw [b20MateFlags_hAt_zero (a + 1) (by omega)] at this
    exact lt_irrefl _ this
  exact key a hlt h

/-- **The only positive component of span `5` of the partner is `[6, 11]`.** -/
theorem b20Partner_span5 (a : ℕ)
    (h : IsPosComp (profRows b20Partner, profCols b20Partner) a (a + 5)) : a = 6 := by
  rw [b20Partner_flags, isPosComp_iff_bdd] at h
  have key : ∀ a < 21, (a < a + 5 ∧ hAt b20PartnerFlags a = 0 ∧
      (∀ j < a + 5, a ≤ j → 0 < hAt b20PartnerFlags (j + 1)) ∧
      hAt b20PartnerFlags (a + 5 + 1) = 0) → a = 6 := by decide +kernel
  have hlt : a < 21 := by
    by_contra hge
    push Not at hge
    have := h.2.2.1 a (by omega) (le_refl a)
    rw [b20PartnerFlags_hAt_zero (a + 1) (by omega)] at this
    exact lt_irrefl _ this
  exact key a hlt h

theorem b20Mate_win_rows : window (profRows b20Mate) 9 (9 + 5 + 1) = {11, 12, 14} := by
  rw [b20Mate_rows]; decide +kernel
theorem b20Mate_win_cols : window (profCols b20Mate) 9 (9 + 5 + 1) = {9, 10, 12} := by
  rw [b20Mate_cols]; decide +kernel
theorem b20Partner_win_rows : window (profRows b20Partner) 6 (6 + 5 + 1) = {8, 9, 11} := by
  rw [b20Partner_rows]; decide +kernel
theorem b20Partner_win_cols : window (profCols b20Partner) 6 (6 + 5 + 1) = {6, 7, 9} := by
  rw [b20Partner_cols]; decide +kernel

theorem b20_minor_mate : bd toep (window (profRows b20Mate) 9 (9 + 5 + 1))
    (window (profCols b20Mate) 9 (9 + 5 + 1)) = bd toep ({2, 3, 5} : Finset ℕ) {0, 1, 3} := by
  rw [b20Mate_win_rows, b20Mate_win_cols]
  have := Grid.bd_toep_shift ({2, 3, 5} : Finset ℕ) {0, 1, 3} (by decide) 9
  rw [← this]; congr 1

theorem b20_minor_partner : bd toep (window (profRows b20Partner) 6 (6 + 5 + 1))
    (window (profCols b20Partner) 6 (6 + 5 + 1)) = bd toep ({2, 3, 5} : Finset ℕ) {0, 1, 3} := by
  rw [b20Partner_win_rows, b20Partner_win_cols]
  have := Grid.bd_toep_shift ({2, 3, 5} : Finset ℕ) {0, 1, 3} (by decide) 6
  rw [← this]; congr 1

theorem b20_f_mate : (compProfile b20Mate_comp).schur = pairF := by
  rw [pairF_eq_minor, compProfile_schur, show (14 : ℕ) + 1 = 9 + 5 + 1 from rfl]
  exact b20_minor_mate

theorem b20_f_partner : (compProfile b20Partner_comp).schur = pairF := by
  rw [pairF_eq_minor, compProfile_schur, show (11 : ℕ) + 1 = 6 + 5 + 1 from rfl]
  exact b20_minor_partner

theorem b20Mate_profileOcc : ∃ O : ProfileOcc b20Mate pairF 5, ∃ i, i < O.r ∧ O.a (i + 1) = 9 := by
  obtain ⟨O, h1, -⟩ := Grid.profileOcc_of_flags b20Mate b20Mate_comp
  rw [← b20_f_mate]
  exact ⟨O, h1⟩

theorem b20Partner_profileOcc :
    ∃ O : ProfileOcc b20Partner pairF 5, ∃ i, i < O.r ∧ O.a (i + 1) = 6 := by
  obtain ⟨O, h1, -⟩ := Grid.profileOcc_of_flags b20Partner b20Partner_comp
  rw [← b20_f_partner]
  exact ⟨O, h1⟩

theorem b20_xi_zero : b20Partner.xi 0 = b20Mate.xi 0 := by decide +kernel

/-- Every occurrence of span `5` in the partner satisfies the divisibility of a `Setting` for
`p = 3`, `w = 2`. -/
theorem b20Partner_hsrc (O : ProfileOcc b20Partner (compProfile b20Mate_comp).schur 5) :
    ∀ j, j ≤ O.r → ((3 : ℕ) : ℤ) ∣ ((O.e j : ℤ) - O.a j - 2) := by
  have hs : ∀ k, 1 ≤ k → k ≤ O.r → O.a k = 6 := by
    intro k hk1 hk2
    obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    have hc := O.flags.comp i (by omega)
    rw [O.e_eq i (by omega)] at hc
    exact b20Partner_span5 _ hc
  intro j hj
  change (3 : ℤ) ∣ _
  have hN : O.e O.r = 20 := by rw [O.flags.e_last]; exact b20Partner_span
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

/-- **The `Setting` of the pair**: `p = 3`, `w = 2`, span `5`, prime the Schur function of the
mate component `[9, 14]` (the first opening `9` exceeds `s = 5`). -/
theorem b20_setting :
    ∃ S : Windows.Setting 3 2 (14 - 9) (compProfile b20Mate_comp).schur b20Partner b20Mate,
      (∃ i, i < S.O₂.r ∧ S.O₂.a (i + 1) = 9) ∧
      ∀ A', IsPosComp (profRows b20Mate, profCols b20Mate) A' (A' + (14 - 9)) →
        bd toep (window (profRows b20Mate) A' (A' + (14 - 9) + 1))
          (window (profCols b20Mate) A' (A' + (14 - 9) + 1)) = (compProfile b20Mate_comp).schur →
        ∃ i, i < S.O₂.r ∧ S.O₂.a (i + 1) = A' :=
  Grid.setting_of_component (by norm_num) b20Schur.symm
    (properDet_eq_of_schur_eq b20Schur.symm b20_xi_zero) b20Mate_comp (by norm_num) (by norm_num)
    b20Partner_hsrc

end SkewRestorationClock.Cell
