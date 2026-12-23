/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonTensor.Orientation
import SkewRibbonTensor.Repetition

/-!
# Concrete ribbon examples

Formalizes the three worked examples of `shields-2026-skew-ribbon-tensor.tex`:
- the weight-15 pair (`subsec:results`), agreeing through three parts and on the 5-grid,
  distinguished by `{1, 2, 5, 7}` with counts 1 and 0;
- the weight-45 Schur-equal pair (`sec:factors`), with inner weight 15, spacing `d = 5`, and
  nonzero selector `Λ_{3,1,1} = -2` at an unsupported displacement;
- the weight-36 pair (`app:first-column`), agreeing through three parts and on the 4-grid.
  Its first supported change occurs at displacement 1, but the selector at start zero vanishes
  there. The first-column counts vanish for `k = 1, 2, 3` and differ on `{1, 1, 4, 12, 18}`
  at `k = 4`.

Sorry-free.
-/

namespace SkewRibbonTensor

open SkewRibbonCoarsenings SkewRibbonAYB Finset

/-! ### Weight-15 example (`subsec:results`) -/

/-- Cut set `F` of the weight-15 example (`subsec:results`). -/
def ex15F : Finset ℕ := {1, 2, 5, 6, 11, 13}

/-- Cut set `G` of the weight-15 example (`subsec:results`). -/
def ex15G : Finset ℕ := {1, 2, 6, 10, 11, 13}

theorem ex15F_isCutSet : IsCutSet 15 ex15F := by unfold IsCutSet; decide

theorem ex15G_isCutSet : IsCutSet 15 ex15G := by unfold IsCutSet; decide

theorem ex15_sampleCuts :
    sampleCuts 5 3 ex15F = {1} ∧ sampleCuts 5 3 ex15G = {2} := by decide

theorem ex15_allGridEq : AllGridEq 15 5 ex15F ex15G := by
  rw [allGridEq_iff_sample_G_eq (d := 5) (m := 3) (by omega) (by omega) (by norm_num)
    ex15F_isCutSet ex15G_isCutSet]
  rw [ex15_sampleCuts.1, ex15_sampleCuts.2]
  have hrev : ({2} : Finset ℕ) = revCuts 3 {1} := by decide
  rw [hrev]
  exact (G_revCuts 3 {1} (by unfold IsCutSet; decide)).symm

theorem ex15_cols :
    (∀ j < 3, colBit 5 ex15F 2 j = if j = 0 then 1 else 0) ∧
    (∀ j < 3, colBit 5 ex15F 3 j = if j = 2 then 1 else 0) := by decide

/-- Profile word `γ = (0, 1, 0, 0, -1)` on `ℤ/5ℤ` for the weight-15 example. -/
def ex15Gamma (x : ZMod 5) : ℤ :=
  if x = 1 then 1 else if x = 4 then -1 else 0

theorem ex15_selector : selector 5 ex15Gamma ex15F 2 3 1 0 = 1 := by decide

theorem ex15_distinguish :
    Bfamily 15 5 2 1 3 1 0 + ({1} : Multiset ℕ).map (5 * ·) = {1, 2, 5, 7} ∧
    mult 15 ex15F {1, 2, 5, 7} = 2 ∧ mult 15 ex15G {1, 2, 5, 7} = 1 := by
  refine ⟨by decide, by decide, by decide⟩

theorem ex15_ribbon_ne : ribbon 15 ex15F ≠ ribbon 15 ex15G := by
  intro h
  have hm := (ribbon_eq_iff_mult_eq (by omega) ex15F_isCutSet ex15G_isCutSet).mp h {1, 2, 5, 7}
  rw [ex15_distinguish.2.1, ex15_distinguish.2.2] at hm
  omega

/-! ### Weight-45 example (`sec:factors`) -/

/-- Inner cut set of weight 15 in the weight-45 example (`sec:factors`). -/
def ex45Inner : Finset ℕ := {1, 6, 7, 8, 11}

/-- First ribbon of the weight-45 example (`{1} ∘ ex45Inner`). -/
def ex45F : Finset ℕ := compCuts 3 {1} 15 ex45Inner

/-- Second ribbon of the weight-45 example (`{2} ∘ ex45Inner`). -/
def ex45G : Finset ℕ := compCuts 3 {2} 15 ex45Inner

theorem ex45Inner_isCutSet : IsCutSet 15 ex45Inner := by unfold IsCutSet; decide

theorem ex45F_isCutSet : IsCutSet 45 ex45F := by unfold IsCutSet ex45F; decide

theorem ex45G_isCutSet : IsCutSet 45 ex45G := by unfold IsCutSet ex45G; decide

theorem ex45_ribbon_eq : ribbon 45 ex45F = ribbon 45 ex45G := by
  rw [schur_eq_iff_G_eq (by omega) ex45F_isCutSet ex45G_isCutSet]
  unfold ex45F ex45G
  rw [show (45 : ℕ) = 3 * 15 by norm_num]
  rw [← Psi_G 15 ex45Inner (by omega) ex45Inner_isCutSet 3 {1} (by unfold IsCutSet; decide)]
  rw [← Psi_G 15 ex45Inner (by omega) ex45Inner_isCutSet 3 {2} (by unfold IsCutSet; decide)]
  have hrev : ({2} : Finset ℕ) = revCuts 3 {1} := by decide
  rw [hrev, G_revCuts 3 {1} (by unfold IsCutSet; decide)]

theorem ex45_selector_nonzero :
    selector 5 ex15Gamma ex45F 2 3 1 1 = -2 := by decide

/-! ### Weight-36 example (`app:first-column`) -/

/-- Common off-grid cuts (congruent to `1 mod 4` plus `18`) in the weight-36 example. -/
def ex36Common : Finset ℕ := {1, 5, 9, 13, 17, 18, 21, 25, 29, 33}

/-- Cut set `F` of the weight-36 example (`app:first-column`). -/
def ex36F : Finset ℕ := ex36Common ∪ {4, 12, 16, 28}

/-- Cut set `G` of the weight-36 example (`app:first-column`). -/
def ex36G : Finset ℕ := ex36Common ∪ {8, 12, 20, 32}

theorem ex36F_isCutSet : IsCutSet 36 ex36F := by unfold IsCutSet; decide

theorem ex36G_isCutSet : IsCutSet 36 ex36G := by unfold IsCutSet; decide

theorem ex36_sampleCuts :
    sampleCuts 4 9 ex36F = {1, 3, 4, 7} ∧ sampleCuts 4 9 ex36G = {2, 3, 5, 8} := by decide

theorem ex36_allGridEq : AllGridEq 36 4 ex36F ex36G := by
  rw [allGridEq_iff_sample_G_eq (d := 4) (m := 9) (by omega) (by omega) (by norm_num)
    ex36F_isCutSet ex36G_isCutSet]
  rw [ex36_sampleCuts.1, ex36_sampleCuts.2]
  have hF : ({1, 3, 4, 7} : Finset ℕ) = compCuts 3 {1} 3 {1} := by decide
  have hG : ({2, 3, 5, 8} : Finset ℕ) = compCuts 3 {1} 3 {2} := by decide
  rw [hF, hG, show (9 : ℕ) = 3 * 3 by norm_num]
  rw [← Psi_G 3 {1} (by omega) (by unfold IsCutSet; decide) 3 {1} (by unfold IsCutSet; decide)]
  rw [← Psi_G 3 {2} (by omega) (by unfold IsCutSet; decide) 3 {1} (by unfold IsCutSet; decide)]
  have hrev : ({2} : Finset ℕ) = revCuts 3 {1} := by decide
  rw [hrev, Psi_revCuts (by unfold IsCutSet; decide)]

/-- The reflected contrast word `(0, 1, 0, -1)` off the 4-grid in the weight-36 example. -/
def ex36Gamma (x : ZMod 4) : ℤ :=
  if x = 1 then 1 else if x = 3 then -1 else 0

private theorem ex36_gamma_odd : ∀ x : ZMod 4, ex36Gamma (-x) = -ex36Gamma x := by decide

private theorem ex36_reflected_sums :
    ∀ x : ZMod 36, cutInd 36 ex36F x + cutInd 36 ex36F (-x) =
      cutInd 36 ex36G x + cutInd 36 ex36G (-x) := by decide

private theorem ex36_twoBlockEq : TwoBlockEq 36 ex36F ex36G := by
  intro p q hp hq hpq
  have hp36 : p < 36 := by omega
  have h := ex36_reflected_sums (p : ZMod 36)
  rw [cutInd_natCast hp36, cutInd_neg_natCast ex36F_isCutSet hp36,
    cutInd_natCast hp36, cutInd_neg_natCast ex36G_isCutSet hp36,
    show 36 - p = q by omega] at h
  rw [mult_two ex36F_isCutSet hp hq hpq, mult_two ex36G_isCutSet hp hq hpq]
  by_cases heq : p = q
  · subst q
    split_ifs at h ⊢ <;> omega
  · rw [ite_eq_right heq, ite_eq_right heq]
    split_ifs at h ⊢ <;> omega

private def ex36Residue : ZMod 36 →+* ZMod 4 :=
  ZMod.castHom (by decide : 4 ∣ 36) (ZMod 4)

private theorem ex36_off_grid_contrasts :
    ∀ x : ZMod 36, ex36Residue x ≠ 0 →
      uFun 36 ex36F ex36G x = ex36Gamma (ex36Residue x) ∧ vFun 36 ex36F ex36G x = 0 := by
  decide

-- Check the functional equation on the nine grid residues; off the grid it follows from the
-- constancy of `uFun` on each residue class and the oddness of `ex36Gamma`.
private theorem ex36_fe : FEq (uFun 36 ex36F ex36G) (vFun 36 ex36F ex36G) := by
  intro x y
  by_cases hx : ex36Residue x = 0 <;> by_cases hy : ex36Residue y = 0
  · have hgrid :
        let T := Finset.univ.filter (fun z : ZMod 36 => ex36Residue z = 0)
        ∀ a ∈ T, ∀ b ∈ T,
          let u := uFun 36 ex36F ex36G
          let v := vFun 36 ex36F ex36G
          u a * v b + v a * u b = u (a + b) * (v a + v b) + v (a + b) * (u a + u b) := by
      decide
    exact hgrid x (by simp [hx]) y (by simp [hy])
  · have hr : ex36Residue (x + y) = ex36Residue y := by simp [map_add, hx]
    have hz : ex36Residue (x + y) ≠ 0 := by rwa [hr]
    obtain ⟨hu, hv⟩ := ex36_off_grid_contrasts y hy
    obtain ⟨hu', hv'⟩ := ex36_off_grid_contrasts (x + y) hz
    rw [hu, hv, hu', hv', hr]
    ring
  · have hr : ex36Residue (x + y) = ex36Residue x := by simp [map_add, hy]
    have hz : ex36Residue (x + y) ≠ 0 := by rwa [hr]
    obtain ⟨hu, hv⟩ := ex36_off_grid_contrasts x hx
    obtain ⟨hu', hv'⟩ := ex36_off_grid_contrasts (x + y) hz
    rw [hu, hv, hu', hv', hr]
    ring
  · obtain ⟨hux, hvx⟩ := ex36_off_grid_contrasts x hx
    obtain ⟨huy, hvy⟩ := ex36_off_grid_contrasts y hy
    by_cases hz : ex36Residue (x + y) = 0
    · have hr : ex36Residue y = -ex36Residue x := by
        rw [map_add] at hz
        linear_combination hz
      rw [hux, hvx, huy, hvy, hr, ex36_gamma_odd]
      ring
    · rw [hvx, hvy, (ex36_off_grid_contrasts (x + y) hz).2]
      ring

theorem ex36_eqThroughThree : EqThroughThree 36 ex36F ex36G :=
  eqThroughThree_of_fe (by decide) ex36F_isCutSet ex36G_isCutSet ex36_twoBlockEq ex36_fe

private theorem ex36_off_grid_bits :
    ∀ i < 36, ¬ 4 ∣ i →
      cutBit ex36F i = cutBit ex36G i ∧
      cutBit ex36F i - cutBit ex36F (36 - i) = ex36Gamma (i : ZMod 4) := by decide

/-- The displayed orientation and spacing of the weight-36 pair (`app:first-column`). -/
theorem ex36_profile : ProfileData 36 4 9 4 ex36F ex36G ex36Gamma where
  N_eq := by decide
  d_dvd_p := by decide
  p_dvd_N := by decide
  three_d := by decide
  three_m := by decide
  three_Np := by decide
  hF := ex36F_isCutSet
  hG' := ex36G_isCutSet
  p_eq := by
    let S := (Finset.Ioo 0 36).filter (fun i => cutBit ex36F i ≠ cutBit ex36G i)
    change 4 = Nat.gcd 36 (S.gcd id)
    apply Nat.dvd_antisymm
    · refine Nat.dvd_gcd (by decide) (Finset.dvd_gcd fun i hi => ?_)
      obtain ⟨hi36, hne⟩ := Finset.mem_filter.mp hi
      by_contra hd
      exact hne (ex36_off_grid_bits i (Finset.mem_Ioo.mp hi36).2 hd).1
    · have h4 : 4 ∈ S := by
        dsimp only [S]
        decide
      exact (Nat.gcd_dvd_right _ _).trans (Finset.gcd_dvd (f := id) h4)
  γ_zero := by decide
  γ_odd := ex36_gamma_odd
  γ_ne := ⟨1, by decide⟩
  γ_vals := by decide
  γ_least_period := by
    intro q hq hperiod
    by_contra h
    have htest : ∀ a : Fin 4, 0 < a.val →
        ex36Gamma (1 + (a.val : ZMod 4)) ≠ ex36Gamma 1 := by decide
    exact htest ⟨q, by omega⟩ hq (hperiod 1)
  eq_pair := ex36_reflected_sums
  eq_signed := eq_signed_of_eqThroughThree ex36_eqThroughThree ex36F_isCutSet ex36G_isCutSet
  off_p_eq i hi hd := (ex36_off_grid_bits i hi hd).1
  off_p_diff i hi hd := (ex36_off_grid_bits i hi hd).2

theorem ex36_choice : IsTripleChoice 4 ex36Gamma 1 1 2 := by
  unfold IsTripleChoice
  decide

/-- The neutral target column has its only cut at the middle index. -/
theorem ex36_middle_column :
    ex36Gamma 2 = 0 ∧ (∀ j < 9, colBit 4 ex36F 2 j = if j = 4 then 1 else 0) ∧
      ¬ IsColConst 4 9 ex36F 2 := by
  refine ⟨by decide, by decide, ?_⟩
  intro h
  exact (show colBit 4 ex36F 2 0 ≠ colBit 4 ex36F 2 4 by decide) (h 0 (by decide) 4 (by decide))

theorem ex36_change_at_three : colDelta 4 ex36F 2 3 1 = 1 := by decide

theorem ex36_first_supported_change : IsFirstSupportedChange 4 9 ex36F ex36G 1 := by
  refine ⟨isSupported_of_mem_switchSet ?_, ?_, ?_⟩
  · rw [mem_switchSet, ex36_sampleCuts.1, ex36_sampleCuts.2]
    decide
  · intro h
    have hzero : colDelta 4 ex36F 2 3 1 = 0 := h 2 (by decide) (by decide) 3 (by decide)
    rw [ex36_change_at_three] at hzero
    omega
  · intro a ha hsupp
    have := (isSupported_mono_zero hsupp).1
    omega

theorem ex36_selector_zero : selector 4 ex36Gamma ex36F 1 2 1 0 = 0 := by decide

/-- Every retained subset of `ex36F` or `ex36G` giving gap multiset `{1, 1, 4, 12, 18}` lies in
the six-element family ending in `{17, 18}`. -/
private theorem ex36_count_aux (S : Finset ℕ) (hS : S = ex36F ∨ S = ex36G)
    (T : Finset ℕ) (hT : T ⊆ S) (hg : gaps 36 T = {1, 1, 4, 12, 18}) :
    T ∈ ({ {1, 5, 17, 18}, {1, 13, 17, 18}, {4, 5, 17, 18},
           {4, 16, 17, 18}, {12, 13, 17, 18}, {12, 16, 17, 18} } : Finset (Finset ℕ)) := by
  have hcut : IsCutSet 36 S := by
    rcases hS with rfl | rfl <;> [exact ex36F_isCutSet; exact ex36G_isCutSet]
  have hTS : T ⊆ Finset.Ioo 0 36 := hT.trans hcut
  have hcard : T.card = 4 := by
    have hc := card_gaps hTS
    rw [hg] at hc
    simp at hc
    omega
  have h18_mem : 18 ∈ T := by
    have hne : T.Nonempty := Finset.card_pos.mp (by omega)
    set t4 := T.max' hne
    have ht4_mem : t4 ∈ T := Finset.max'_mem T hne
    have ht4_S : t4 ∈ S := hT ht4_mem
    have hsup36 : (T.filter (· < 36)).sup id = t4 := by
      have hflt : T.filter (· < 36) = T := Finset.filter_true_of_mem fun x hx =>
        (Finset.mem_Ioo.mp (hTS hx)).2
      rw [hflt]
      exact le_antisymm (Finset.sup_le fun x hx => Finset.le_max' T x hx)
        (Finset.le_sup (f := id) ht4_mem)
    have hgap36 : 36 - t4 ∈ gaps 36 T := by
      unfold gaps
      refine Multiset.mem_map.mpr ⟨36, Finset.mem_insert_self 36 T, ?_⟩
      rw [hsup36]
    rw [hg] at hgap36
    have ht4_cases : t4 = 35 ∨ t4 = 32 ∨ t4 = 24 ∨ t4 = 18 := by
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hgap36
      have := (Finset.mem_Ioo.mp (hTS ht4_mem)).2
      omega
    have h35 : 35 ∉ S := by rcases hS with rfl | rfl <;> decide
    have h24 : 24 ∉ S := by rcases hS with rfl | rfl <;> decide
    rcases ht4_cases with ht4 | ht4 | ht4 | ht4
    · rw [ht4] at ht4_S; exact absurd ht4_S h35
    · have hSG : S = ex36G := by
        rcases hS with rfl | rfl
        · rw [ht4] at ht4_S; exact absurd ht4_S (by decide)
        · rfl
      have h18_gap : 18 ∈ gaps 36 T := by rw [hg]; simp
      unfold gaps at h18_gap
      obtain ⟨b, hb, hb_eq⟩ := Multiset.mem_map.mp h18_gap
      have hb_mem : b = 36 ∨ b ∈ T := Finset.mem_insert.mp hb
      have hb_le : b ≤ 32 ∨ b = 36 := by
        rcases hb_mem with rfl | hbT
        · exact Or.inr rfl
        · exact Or.inl (ht4 ▸ Finset.le_max' T b hbT)
      rcases hb_le with hb32 | rfl
      · have hbT : b ∈ T := by
          rcases hb_mem with rfl | h
          · omega
          · exact h
        have hbS : b ∈ ex36G := hSG ▸ hT hbT
        set a := (T.filter (· < b)).sup id
        have ha_zero_or : a = 0 ∨ a ∈ ex36G := by
          by_cases hne' : (T.filter (· < b)).Nonempty
          · obtain ⟨z, hz, hzeq⟩ := Finset.exists_mem_eq_sup _ hne' id
            right; rw [show a = z from hzeq]
            exact hSG ▸ hT (Finset.mem_filter.mp hz).1
          · left; change (T.filter (· < b)).sup id = 0
            rw [Finset.not_nonempty_iff_eq_empty.mp hne']; simp
        have hba : b - a = 18 := hb_eq
        have h18_eq : b = 18 := by
          have hall : ∀ x ∈ ex36G, 18 ≤ x → x ≤ 32 →
              (x - 18 = 0 ∨ x - 18 ∈ ex36G) → x = 18 := by decide
          have hab_sub : b - 18 = a := by omega
          exact hall b hbS (by omega) hb32 (hab_sub ▸ ha_zero_or)
        rwa [← h18_eq]
      · rw [hsup36, ht4] at hb_eq; omega
    · rw [ht4] at ht4_S; exact absurd ht4_S h24
    · rwa [← ht4]
  have hT_le_18 : ∀ x ∈ T, x ≤ 18 := by
    by_contra h
    push Not at h
    set U := T.filter (18 < ·)
    have hUne : U.Nonempty := by
      obtain ⟨x, hxT, hx18⟩ := h
      exact ⟨x, Finset.mem_filter.mpr ⟨hxT, hx18⟩⟩
    set b := U.min' hUne
    have hbU : b ∈ U := Finset.min'_mem U hUne
    have hbT : b ∈ T := (Finset.mem_filter.mp hbU).1
    have hb18 : 18 < b := (Finset.mem_filter.mp hbU).2
    have hprev : (T.filter (· < b)).sup id = 18 := by
      refine le_antisymm ?_ (Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨h18_mem, hb18⟩))
      refine Finset.sup_le fun x hx => ?_
      have hxT := (Finset.mem_filter.mp hx).1
      have hxb := (Finset.mem_filter.mp hx).2
      by_contra hx18; push Not at hx18
      have hle := Finset.min'_le U x (Finset.mem_filter.mpr ⟨hxT, hx18⟩)
      omega
    have hgap : b - 18 ∈ gaps 36 T := by
      unfold gaps
      refine Multiset.mem_map.mpr ⟨b, Finset.mem_insert_of_mem hbT, ?_⟩
      rw [hprev]
    rw [hg] at hgap
    have hb_in : b = 19 ∨ b = 22 ∨ b = 30 ∨ b = 36 := by
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hgap
      omega
    have hbS : b ∈ S := hT hbT
    have hno : 19 ∉ S ∧ 22 ∉ S ∧ 30 ∉ S ∧ 36 ∉ S := by
      rcases hS with rfl | rfl <;> decide
    rcases hb_in with hb' | hb' | hb' | hb' <;> rw [hb'] at hbS <;> simp_all
  -- Next show `17 ∈ T` because the gap ending at `18` must be `18 - a ∈ {1, 4, 12}`
  -- and `18 - 4 = 14 ∉ S`, `18 - 12 = 6 ∉ S`!
  have h17_mem : 17 ∈ T := by
    set a := (T.filter (· < 18)).sup id
    have hgap18 : 18 - a ∈ gaps 36 T := by
      unfold gaps
      exact Multiset.mem_map.mpr ⟨18, Finset.mem_insert_of_mem h18_mem, rfl⟩
    rw [hg] at hgap18
    have ha_le : a ≤ 18 := Finset.sup_le fun z hz => (Finset.mem_filter.mp hz).2.le
    have ha_in : a = 0 ∨ a ∈ T := by
      by_cases hne' : (T.filter (· < 18)).Nonempty
      · obtain ⟨z, hz, hzeq⟩ := Finset.exists_mem_eq_sup _ hne' id
        right; rw [show a = z from hzeq]
        exact (Finset.mem_filter.mp hz).1
      · left; change (T.filter (· < 18)).sup id = 0
        rw [Finset.not_nonempty_iff_eq_empty.mp hne']; simp
    have ha_cases : a = 17 ∨ a = 14 ∨ a = 6 ∨ a = 0 := by
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hgap18
      omega
    have h14 : 14 ∉ S := by rcases hS with rfl | rfl <;> decide
    have h6 : 6 ∉ S := by rcases hS with rfl | rfl <;> decide
    rcases ha_cases with ha' | ha' | ha' | ha'
    · rcases ha_in with h0 | hT'
      · omega
      · rwa [← ha']
    · rcases ha_in with h0 | hT'
      · omega
      · exfalso; apply h14; rw [← ha']; exact hT hT'
    · rcases ha_in with h0 | hT'
      · omega
      · exfalso; apply h6; rw [← ha']; exact hT hT'
    · exfalso
      have hEmpty : T.filter (· < 18) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro z hz
        have hle := Finset.le_sup (f := id) hz
        have hz0 := (Finset.mem_Ioo.mp (hTS (Finset.mem_filter.mp hz).1)).1
        change z ≤ a at hle; omega
      have hTsub : T ⊆ {18} := by
        intro z hz
        have hz18 := hT_le_18 z hz
        by_cases hlt : z < 18
        · exfalso
          have hmem : z ∈ T.filter (· < 18) := Finset.mem_filter.mpr ⟨hz, hlt⟩
          rw [hEmpty] at hmem; simp at hmem
        · simp; omega
      have := Finset.card_le_card hTsub
      simp at this; omega
  -- Now `T = {x, y, 17, 18}` with `x < y < 17`.
  set T' := T \ {17, 18}
  have hT'_sub : T' ⊆ ({1, 4, 5, 8, 9, 12, 13, 16} : Finset ℕ) := by
    intro x hx
    have hxT := (Finset.mem_sdiff.mp hx).1
    have hxnot := (Finset.mem_sdiff.mp hx).2
    have hxle := hT_le_18 x hxT
    have hxS := hT hxT
    have hfilt : ∀ y ∈ ex36F ∪ ex36G, y ≤ 18 → y ≠ 17 → y ≠ 18 →
        y ∈ ({1, 4, 5, 8, 9, 12, 13, 16} : Finset ℕ) := by decide
    have hxU : x ∈ ex36F ∪ ex36G := by
      rcases hS with rfl | rfl
      · exact Finset.mem_union_left _ hxS
      · exact Finset.mem_union_right _ hxS
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxnot
    exact hfilt x hxU hxle hxnot.1 hxnot.2
  have hT'_card : T'.card = 2 := by
    have hsub : ({17, 18} : Finset ℕ) ⊆ T := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hc := Finset.card_sdiff_add_card_eq_card hsub
    change T'.card + ({17, 18} : Finset ℕ).card = T.card at hc
    have h2 : ({17, 18} : Finset ℕ).card = 2 := by decide
    omega
  have hT_eq : T = T' ∪ {17, 18} := by
    ext x
    simp only [T', Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx
      by_cases h : x = 17 ∨ x = 18
      · exact Or.inr h
      · exact Or.inl ⟨hx, h⟩
    · rintro (⟨hx, _⟩ | rfl | rfl) <;> assumption
  rw [hT_eq] at hg ⊢
  have hcheck : ∀ U ∈ (Finset.powersetCard 2 ({1, 4, 5, 8, 9, 12, 13, 16} : Finset ℕ)),
      gaps 36 (U ∪ {17, 18}) = {1, 1, 4, 12, 18} →
      U ∪ {17, 18} ∈ ({ {1, 5, 17, 18}, {1, 13, 17, 18}, {4, 5, 17, 18},
                        {4, 16, 17, 18}, {12, 13, 17, 18}, {12, 16, 17, 18} } :
                        Finset (Finset ℕ)) := by
    decide
  exact hcheck T' (Finset.mem_powersetCard.mpr ⟨hT'_sub, hT'_card⟩) hg

theorem ex36_k4_counts :
    mult 36 ex36F {1, 1, 4, 12, 18} = 6 ∧ mult 36 ex36G {1, 1, 4, 12, 18} = 3 := by
  have hF : ex36F.powerset.filter (fun T => gaps 36 T = {1, 1, 4, 12, 18}) =
      { {1, 5, 17, 18}, {1, 13, 17, 18}, {4, 5, 17, 18},
        {4, 16, 17, 18}, {12, 13, 17, 18}, {12, 16, 17, 18} } := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨hT, hg⟩
      exact ex36_count_aux ex36F (Or.inl rfl) T hT hg
    · intro hT
      have hcheck : ∀ U ∈ ({ {1, 5, 17, 18}, {1, 13, 17, 18}, {4, 5, 17, 18},
          {4, 16, 17, 18}, {12, 13, 17, 18}, {12, 16, 17, 18} } : Finset (Finset ℕ)),
          U ⊆ ex36F ∧ gaps 36 U = {1, 1, 4, 12, 18} := by decide
      exact hcheck T hT
  have hG : ex36G.powerset.filter (fun T => gaps 36 T = {1, 1, 4, 12, 18}) =
      { {1, 5, 17, 18}, {1, 13, 17, 18}, {12, 13, 17, 18} } := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨hT, hg⟩
      have hmem := ex36_count_aux ex36G (Or.inr rfl) T hT hg
      have hcheck : ∀ U ∈ ({ {1, 5, 17, 18}, {1, 13, 17, 18}, {4, 5, 17, 18},
          {4, 16, 17, 18}, {12, 13, 17, 18}, {12, 16, 17, 18} } : Finset (Finset ℕ)),
          U ⊆ ex36G → U ∈ ({ {1, 5, 17, 18}, {1, 13, 17, 18},
            {12, 13, 17, 18} } : Finset (Finset ℕ)) := by decide
      exact hcheck T hmem hT
    · intro hT
      have hcheck : ∀ U ∈ ({ {1, 5, 17, 18}, {1, 13, 17, 18},
          {12, 13, 17, 18} } : Finset (Finset ℕ)),
          U ⊆ ex36G ∧ gaps 36 U = {1, 1, 4, 12, 18} := by decide
      exact hcheck T hT
  unfold mult
  rw [hF, hG]
  constructor <;> decide

/-- At start zero and `k ∈ {1, 2, 3}`, both ribbons of the weight-36 example have zero counts
on every multiset `{1, 1, 34 - 4 k} ⊔ 4 ν` (`ν ⊢ k`). -/
theorem ex36_small_k_zero (S : Finset ℕ) (hS : S = ex36F ∨ S = ex36G)
    {k : ℕ} (_hk1 : 1 ≤ k) (hk3 : k ≤ 3) {ν : Multiset ℕ} :
    mult 36 S (Bfamily 36 4 1 1 2 k 0 + ν.map (4 * ·)) = 0 := by
  unfold mult
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro T hT hgap
  have hTS : T ⊆ S := Finset.mem_powerset.mp hT
  have hg0_mem : 34 - 4 * k ∈ gaps 36 T := by
    rw [hgap]
    unfold Bfamily
    have hsub : 36 - 2 - 4 * (0 + k) = 34 - 4 * k := by omega
    rw [hsub]
    simp
  unfold gaps at hg0_mem
  obtain ⟨b, hb, hb_eq⟩ := Multiset.mem_map.mp hg0_mem
  set a := (T.filter (· < b)).sup id
  have hb_in : b = 36 ∨ b ∈ S := by
    rcases Finset.mem_insert.mp hb with rfl | hbT
    · exact Or.inl rfl
    · exact Or.inr (hTS hbT)
  have ha_in : a = 0 ∨ a ∈ S := by
    by_cases hne : (T.filter (· < b)).Nonempty
    · obtain ⟨z, hz, hzeq⟩ := Finset.exists_mem_eq_sup _ hne id
      right; rw [show a = z from hzeq]
      exact hTS (Finset.mem_filter.mp hz).1
    · left; change (T.filter (· < b)).sup id = 0
      rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  have hS_mod : ∀ x, (x = 0 ∨ x = 36 ∨ x ∈ S) → x % 4 = 0 ∨ x % 4 = 1 ∨ x = 18 := by
    intro x hx
    rcases hx with rfl | rfl | hxS
    · left; norm_num
    · left; norm_num
    · rcases hS with rfl | rfl
      · exact (show ∀ y ∈ ex36F, y % 4 = 0 ∨ y % 4 = 1 ∨ y = 18 by decide) x hxS
      · exact (show ∀ y ∈ ex36G, y % 4 = 0 ∨ y % 4 = 1 ∨ y = 18 by decide) x hxS
  have hb_le : b ≤ 36 := by
    rcases hb_in with rfl | hbS
    · exact le_rfl
    · have hc : IsCutSet 36 S := by
        rcases hS with rfl | rfl <;> [exact ex36F_isCutSet; exact ex36G_isCutSet]
      exact (Finset.mem_Ioo.mp (hc hbS)).2.le
  have ha_le_b : a ≤ b := by
    refine Finset.sup_le fun z hz => (Finset.mem_filter.mp hz).2.le
  have hbm := hS_mod b (by
    rcases hb_in with rfl | h
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr h))
  have ham := hS_mod a (by
    rcases ha_in with ha0 | h
    · exact Or.inl ha0
    · exact Or.inr (Or.inr h))
  omega

/-- `app:first-column`: the weight-36 pair agrees through three parts and on the grid.
The first supported change is visible from start 3, but not from start zero. At start zero
both counts vanish through displacement 3, and the remainder `{1, 3}` distinguishes at 4. -/
theorem ex36_first_column_example :
    EqThroughThree 36 ex36F ex36G ∧
    AllGridEq 36 4 ex36F ex36G ∧
    ProfileData 36 4 9 4 ex36F ex36G ex36Gamma ∧
    IsTripleChoice 4 ex36Gamma 1 1 2 ∧
    ex36Gamma 2 = 0 ∧
    (∀ j < 9, colBit 4 ex36F 2 j = if j = 4 then 1 else 0) ∧
    ¬ IsColConst 4 9 ex36F 2 ∧
    IsFirstSupportedChange 4 9 ex36F ex36G 1 ∧
    colDelta 4 ex36F 2 3 1 = 1 ∧
    selector 4 ex36Gamma ex36F 1 2 1 0 = 0 ∧
    (∀ k, 1 ≤ k → k ≤ 3 → ∀ ν : Multiset ℕ,
      mult 36 ex36F (Bfamily 36 4 1 1 2 k 0 + ν.map (4 * ·)) = 0 ∧
      mult 36 ex36G (Bfamily 36 4 1 1 2 k 0 + ν.map (4 * ·)) = 0) ∧
    Bfamily 36 4 1 1 2 4 0 + ({1, 3} : Multiset ℕ).map (4 * ·) = {1, 1, 4, 12, 18} ∧
    mult 36 ex36F {1, 1, 4, 12, 18} = 6 ∧ mult 36 ex36G {1, 1, 4, 12, 18} = 3 := by
  obtain ⟨hneutral, hcolumn, hnonconst⟩ := ex36_middle_column
  refine ⟨ex36_eqThroughThree, ex36_allGridEq, ex36_profile, ex36_choice, hneutral, hcolumn,
    hnonconst, ex36_first_supported_change, ex36_change_at_three, ex36_selector_zero,
    ?_, by decide, ex36_k4_counts⟩
  intro k hk1 hk3 ν
  exact ⟨ex36_small_k_zero ex36F (Or.inl rfl) hk1 hk3,
    ex36_small_k_zero ex36G (Or.inr rfl) hk1 hk3⟩

end SkewRibbonTensor
