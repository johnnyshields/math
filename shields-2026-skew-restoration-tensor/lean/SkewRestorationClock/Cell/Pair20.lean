/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/Pair20.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Grid.SettingOfComponent

/-!
# A source and a mate of span `20` with occurrences at `[3, 8], [9, 14]` and `[6, 11], [12, 17]`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`sec:cell`, `lem:cell-blocks`): the interior shape of the matched source border.

`pairSrc` and `pairMate` are profiles with `10` rows, `p = 3`, `w = 2`, `M = 6`, span `20`.  The
proper flags (rows `ξ_{i+1}`, columns `ζ_i`):
* source: rows `{2, 5, 6, 8, 11, 12, 14, 17, 18}`, columns `{1, 3, 4, 6, 9, 10, 12, 15, 18}`;
* mate: rows `{2, 5, 8, 9, 11, 14, 15, 17, 18}`, columns `{1, 3, 6, 7, 9, 12, 13, 15, 18}`.
The source has the positive components `[3, 8]`, `[9, 14]` of span `5`, the mate `[6, 11]`,
`[12, 17]`, and the four window minors are the same matrix of the letters `h_1, …, h_5`.  The
equality of the two skew Schur functions (a `10 × 10` Jacobi--Trudi determinant over `Λ`) is the
named input `PairSchur` below; it is proved in `Pair20Schur` by composition.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon

/-- The source: row lengths `2, 3, 5, 4, 3, 5, 4, 3, 4, 2`, overlaps
`0, 2, 2, 2, 2, 2, 2, 2, 1`. -/
def pairSrc : Profile 9 where
  r := ![2, 3, 5, 4, 3, 5, 4, 3, 4, 2]
  g := ![0, 2, 2, 2, 2, 2, 2, 2, 1]
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

/-- The mate: row lengths `2, 3, 4, 3, 5, 4, 3, 5, 4, 2`, the same overlaps. -/
def pairMate : Profile 9 where
  r := ![2, 3, 4, 3, 5, 4, 3, 5, 4, 2]
  g := ![0, 2, 2, 2, 2, 2, 2, 2, 1]
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

theorem pairSrc_span : Prof.span pairSrc = 20 := by decide +kernel
theorem pairMate_span : Prof.span pairMate = 20 := by decide +kernel

theorem pairSrc_rows : profRows pairSrc = {2, 5, 6, 8, 11, 12, 14, 17, 18} := by decide +kernel
theorem pairSrc_cols : profCols pairSrc = {1, 3, 4, 6, 9, 10, 12, 15, 18} := by decide +kernel
theorem pairMate_rows : profRows pairMate = {2, 5, 8, 9, 11, 14, 15, 17, 18} := by decide +kernel
theorem pairMate_cols : profCols pairMate = {1, 3, 6, 7, 9, 12, 13, 15, 18} := by decide +kernel

/-- `IsPosComp` with a bounded quantifier, decidable on explicit flags. -/
theorem isPosComp_iff_bdd (F : Flags) (a b : ℕ) :
    IsPosComp F a b ↔ a < b ∧ hAt F a = 0 ∧ (∀ j < b, a ≤ j → 0 < hAt F (j + 1)) ∧
      hAt F (b + 1) = 0 :=
  ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, fun j hj hj' => h3 j hj' hj, h4⟩,
    fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, fun j hj' hj => h3 j hj hj', h4⟩⟩

theorem pairSrc_comp1 : IsPosComp (profRows pairSrc, profCols pairSrc) 3 8 := by
  rw [pairSrc_rows, pairSrc_cols, isPosComp_iff_bdd]; decide +kernel

theorem pairSrc_comp2 : IsPosComp (profRows pairSrc, profCols pairSrc) 9 14 := by
  rw [pairSrc_rows, pairSrc_cols, isPosComp_iff_bdd]; decide +kernel

theorem pairMate_comp1 : IsPosComp (profRows pairMate, profCols pairMate) 6 11 := by
  rw [pairMate_rows, pairMate_cols, isPosComp_iff_bdd]; decide +kernel

theorem pairMate_comp2 : IsPosComp (profRows pairMate, profCols pairMate) 12 17 := by
  rw [pairMate_rows, pairMate_cols, isPosComp_iff_bdd]; decide +kernel

/-- The proper flags of the source. -/
def srcFlags : Finset ℕ × Finset ℕ :=
  ({2, 5, 6, 8, 11, 12, 14, 17, 18},
    {1, 3, 4, 6, 9, 10, 12, 15, 18})

theorem pairSrc_flags : (profRows pairSrc, profCols pairSrc) = srcFlags := by
  rw [pairSrc_rows, pairSrc_cols]; rfl

/-- The flags `srcFlags` have height `0` from the position `19` on. -/
theorem srcFlags_hAt_zero (k : ℕ) (hk : 19 ≤ k) : hAt srcFlags k = 0 := by
  induction k, hk using Nat.le_induction with
  | base => decide +kernel
  | succ k hk ih =>
    rw [hAt_succ, ih, step]
    have h1 : k ∉ srcFlags.1 := by
      simp only [srcFlags, Finset.mem_insert, Finset.mem_singleton]; omega
    have h2 : k ∉ srcFlags.2 := by
      simp only [srcFlags, Finset.mem_insert, Finset.mem_singleton]; omega
    simp [h1, h2]

/-- **The positive components of span `5` of the source are `[3, 8]` and `[9, 14]`.** -/
theorem pairSrc_span5 (a : ℕ)
    (h : IsPosComp (profRows pairSrc, profCols pairSrc) a (a + 5)) : a = 3 ∨ a = 9 := by
  rw [pairSrc_flags, isPosComp_iff_bdd] at h
  have key : ∀ a < 20, (a < a + 5 ∧ hAt srcFlags a = 0 ∧
      (∀ j < a + 5, a ≤ j → 0 < hAt srcFlags (j + 1)) ∧ hAt srcFlags (a + 5 + 1) = 0) →
      a = 3 ∨ a = 9 := by decide +kernel
  have hlt : a < 20 := by
    by_contra hge
    push Not at hge
    have := h.2.2.1 a (by omega) (le_refl a)
    rw [srcFlags_hAt_zero (a + 1) (by omega)] at this
    exact lt_irrefl _ this
  exact key a hlt h

/-- The proper flags of the mate. -/
def mateFlags : Finset ℕ × Finset ℕ :=
  ({2, 5, 8, 9, 11, 14, 15, 17, 18},
    {1, 3, 6, 7, 9, 12, 13, 15, 18})

theorem pairMate_flags : (profRows pairMate, profCols pairMate) = mateFlags := by
  rw [pairMate_rows, pairMate_cols]; rfl

/-- The flags `mateFlags` have height `0` from the position `19` on. -/
theorem mateFlags_hAt_zero (k : ℕ) (hk : 19 ≤ k) : hAt mateFlags k = 0 := by
  induction k, hk using Nat.le_induction with
  | base => decide +kernel
  | succ k hk ih =>
    rw [hAt_succ, ih, step]
    have h1 : k ∉ mateFlags.1 := by
      simp only [mateFlags, Finset.mem_insert, Finset.mem_singleton]; omega
    have h2 : k ∉ mateFlags.2 := by
      simp only [mateFlags, Finset.mem_insert, Finset.mem_singleton]; omega
    simp [h1, h2]

/-- **The positive components of span `5` of the mate are `[6, 11]` and `[12, 17]`.** -/
theorem pairMate_span5 (a : ℕ)
    (h : IsPosComp (profRows pairMate, profCols pairMate) a (a + 5)) : a = 6 ∨ a = 12 := by
  rw [pairMate_flags, isPosComp_iff_bdd] at h
  have key : ∀ a < 20, (a < a + 5 ∧ hAt mateFlags a = 0 ∧
      (∀ j < a + 5, a ≤ j → 0 < hAt mateFlags (j + 1)) ∧ hAt mateFlags (a + 5 + 1) = 0) →
      a = 6 ∨ a = 12 := by decide +kernel
  have hlt : a < 20 := by
    by_contra hge
    push Not at hge
    have := h.2.2.1 a (by omega) (le_refl a)
    rw [mateFlags_hAt_zero (a + 1) (by omega)] at this
    exact lt_irrefl _ this
  exact key a hlt h

/-- The window of rows or columns of a component of span `5`, as a translate of a fixed set. -/
theorem pairSrc_win3_rows : window (profRows pairSrc) 3 (3 + 5 + 1) = {5, 6, 8} := by
  rw [pairSrc_rows]; decide +kernel

theorem pairSrc_win3_cols : window (profCols pairSrc) 3 (3 + 5 + 1) = {3, 4, 6} := by
  rw [pairSrc_cols]; decide +kernel

theorem pairSrc_win9_rows : window (profRows pairSrc) 9 (9 + 5 + 1) = {11, 12, 14} := by
  rw [pairSrc_rows]; decide +kernel

theorem pairSrc_win9_cols : window (profCols pairSrc) 9 (9 + 5 + 1) = {9, 10, 12} := by
  rw [pairSrc_cols]; decide +kernel

theorem pairMate_win6_rows : window (profRows pairMate) 6 (6 + 5 + 1) = {8, 9, 11} := by
  rw [pairMate_rows]; decide +kernel

theorem pairMate_win6_cols : window (profCols pairMate) 6 (6 + 5 + 1) = {6, 7, 9} := by
  rw [pairMate_cols]; decide +kernel

theorem pairMate_win12_rows : window (profRows pairMate) 12 (12 + 5 + 1) = {14, 15, 17} := by
  rw [pairMate_rows]; decide +kernel

theorem pairMate_win12_cols : window (profCols pairMate) 12 (12 + 5 + 1) = {12, 13, 15} := by
  rw [pairMate_cols]; decide +kernel

/-- The window minor of every component of span `5` of the source and of the mate is the minor of
rows `{2, 3, 5}`, columns `{0, 1, 3}` translated. -/
theorem pair_minor_src3 : bd toep (window (profRows pairSrc) 3 (3 + 5 + 1))
    (window (profCols pairSrc) 3 (3 + 5 + 1)) = bd toep ({2, 3, 5} : Finset ℕ) {0, 1, 3} := by
  rw [pairSrc_win3_rows, pairSrc_win3_cols]
  have := Grid.bd_toep_shift ({2, 3, 5} : Finset ℕ) {0, 1, 3} (by decide) 3
  rw [← this]; congr 1

theorem pair_minor_src9 : bd toep (window (profRows pairSrc) 9 (9 + 5 + 1))
    (window (profCols pairSrc) 9 (9 + 5 + 1)) = bd toep ({2, 3, 5} : Finset ℕ) {0, 1, 3} := by
  rw [pairSrc_win9_rows, pairSrc_win9_cols]
  have := Grid.bd_toep_shift ({2, 3, 5} : Finset ℕ) {0, 1, 3} (by decide) 9
  rw [← this]; congr 1

theorem pair_minor_mate6 : bd toep (window (profRows pairMate) 6 (6 + 5 + 1))
    (window (profCols pairMate) 6 (6 + 5 + 1)) = bd toep ({2, 3, 5} : Finset ℕ) {0, 1, 3} := by
  rw [pairMate_win6_rows, pairMate_win6_cols]
  have := Grid.bd_toep_shift ({2, 3, 5} : Finset ℕ) {0, 1, 3} (by decide) 6
  rw [← this]; congr 1

theorem pair_minor_mate12 : bd toep (window (profRows pairMate) 12 (12 + 5 + 1))
    (window (profCols pairMate) 12 (12 + 5 + 1)) = bd toep ({2, 3, 5} : Finset ℕ) {0, 1, 3} := by
  rw [pairMate_win12_rows, pairMate_win12_cols]
  have := Grid.bd_toep_shift ({2, 3, 5} : Finset ℕ) {0, 1, 3} (by decide) 12
  rw [← this]; congr 1

/-- The prime of the pair: the Schur function of the component `[6, 11]` of the mate. -/
noncomputable def pairF : Lambda := (compProfile pairMate_comp1).schur

theorem pairF_eq_minor : pairF = bd toep ({2, 3, 5} : Finset ℕ) {0, 1, 3} := by
  rw [pairF, compProfile_schur, show (11 : ℕ) + 1 = 6 + 5 + 1 from rfl]
  exact pair_minor_mate6

theorem pairSrc_f1 : (compProfile pairSrc_comp1).schur = pairF := by
  rw [pairF_eq_minor, compProfile_schur, show (8 : ℕ) + 1 = 3 + 5 + 1 from rfl]
  exact pair_minor_src3

theorem pairSrc_f2 : (compProfile pairSrc_comp2).schur = pairF := by
  rw [pairF_eq_minor, compProfile_schur, show (14 : ℕ) + 1 = 9 + 5 + 1 from rfl]
  exact pair_minor_src9

theorem pairMate_f2 : (compProfile pairMate_comp2).schur = pairF := by
  rw [pairF_eq_minor, compProfile_schur, show (17 : ℕ) + 1 = 12 + 5 + 1 from rfl]
  exact pair_minor_mate12

/-- The mate has an occurrence of `pairF` of span `5` at `[6, 11]`; every positive component of
span `5` with the same window minor is one of its occurrences. -/
theorem pairMate_profileOcc : ∃ O : ProfileOcc pairMate pairF 5,
    (∃ i, i < O.r ∧ O.a (i + 1) = 6) := by
  obtain ⟨O, h1, -⟩ := Grid.profileOcc_of_flags pairMate pairMate_comp1
  exact ⟨O, h1⟩

/-- The source has an occurrence of `pairF` of span `5` at `[3, 8]`. -/
theorem pairSrc_profileOcc : ∃ O : ProfileOcc pairSrc pairF 5,
    (∃ i, i < O.r ∧ O.a (i + 1) = 3) := by
  obtain ⟨O, h1, -⟩ := Grid.profileOcc_of_flags pairSrc pairSrc_comp1
  rw [← pairSrc_f1]
  exact ⟨O, h1⟩

/-- The two profiles have the same top row end. -/
theorem pair_xi_zero : pairSrc.xi 0 = pairMate.xi 0 := by decide +kernel

/-- Profiles with equal skew Schur functions and equal top row end have equal proper determinants
(`∂ s / ∂ h_{ξ₀}` is `± ` the proper determinant, with the same sign). -/
theorem properDet_eq_of_schur_eq {n : ℕ} {P Q : Profile n} (hS : P.schur = Q.schur)
    (hm : P.xi 0 = Q.xi 0) :
    (jtMatrix (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc)).det =
      (jtMatrix (Q.xi ∘ Fin.succ) (Q.zeta ∘ Fin.castSucc)).det := by
  have hb : ∀ R : Profile n,
      betaDet (fun i : Fin n => R.xi i.succ) (fun i : Fin n => R.zeta i.castSucc) =
      (jtMatrix (R.xi ∘ Fin.succ) (R.zeta ∘ Fin.castSucc)).det := fun R => rfl
  have e : P.topVar = Q.topVar := PNat.eq (by
    have h1 := P.topVar_coe
    have h2 := Q.topVar_coe
    omega)
  have h2 := P.pderiv_schur_top
  have h3 := Q.pderiv_schur_top
  rw [hS, e] at h2
  have h4 := h2.symm.trans h3
  rw [hb, hb] at h4
  have hu : IsUnit ((-1 : Lambda) ^ n) := (isUnit_one.neg).pow n
  exact (hu.mul_right_inj).1 h4

/-- The equality of the skew Schur functions of the source and the mate (a `10 × 10`
Jacobi--Trudi determinant identity in `Λ`), the input of `pair_setting`; `pairSchur` proves it. -/
def PairSchur : Prop := pairSrc.schur = pairMate.schur

theorem pair_properDet_eq (hM : PairSchur) :
    (jtMatrix (pairSrc.xi ∘ Fin.succ) (pairSrc.zeta ∘ Fin.castSucc)).det =
      (jtMatrix (pairMate.xi ∘ Fin.succ) (pairMate.zeta ∘ Fin.castSucc)).det :=
  properDet_eq_of_schur_eq hM pair_xi_zero

/-- Every occurrence of span `5` in the source starts at `3` or `9`, so its starts and ends
satisfy the divisibility of a `Setting` for `p = 3`, `w = 2`. -/
theorem pairSrc_hsrc (O : ProfileOcc pairSrc (compProfile pairMate_comp1).schur 5) :
    ∀ j, j ≤ O.r → ((3 : ℕ) : ℤ) ∣ ((O.e j : ℤ) - O.a j - 2) := by
  have hs : ∀ k, 1 ≤ k → k ≤ O.r → O.a k = 3 ∨ O.a k = 9 := by
    intro k hk1 hk2
    obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    have hc := O.flags.comp i (by omega)
    rw [O.e_eq i (by omega)] at hc
    exact pairSrc_span5 _ hc
  intro j hj
  change (3 : ℤ) ∣ _
  have hN : O.e O.r = 20 := by rw [O.flags.e_last]; exact pairSrc_span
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

/-- **The `Setting` of the pair**, conditional on the equality `PairSchur` of the Schur functions:
`p = 3`, `w = 2`, span `5`, prime the Schur function of the component `[6, 11]` of the mate. -/
theorem pair_setting (hM : PairSchur) :
    ∃ S : Windows.Setting 3 2 (11 - 6) (compProfile pairMate_comp1).schur pairSrc pairMate,
      (∃ i, i < S.O₂.r ∧ S.O₂.a (i + 1) = 6) ∧
      ∀ A', IsPosComp (profRows pairMate, profCols pairMate) A' (A' + (11 - 6)) →
        bd toep (window (profRows pairMate) A' (A' + (11 - 6) + 1))
          (window (profCols pairMate) A' (A' + (11 - 6) + 1)) = (compProfile pairMate_comp1).schur →
        ∃ i, i < S.O₂.r ∧ S.O₂.a (i + 1) = A' :=
  Grid.setting_of_component (by norm_num) hM (pair_properDet_eq hM) pairMate_comp1 (by norm_num)
    (by norm_num) pairSrc_hsrc

end SkewRestorationClock.Cell
