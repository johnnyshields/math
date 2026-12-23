/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonClock.GenericFactor

/-!
# The span-36 example

The products in `sec:generic-orders` of `shields-2026-skew-ribbon-clock.tex` share an inner
ribbon of weight six.  Their switch gcd is twelve, but the profile and the word off the
three-grid both repeat with period three.  The coefficient of `v₆ v₁₂` detects weight eighteen.
-/

namespace SkewRibbonClock.StrictExample

open SkewRibbonCoarsenings Finset

/-- The first product, with outer cuts at two and three. -/
def F : Finset ℕ := compCuts 6 {2, 3} 6 {1, 4}

/-- The product with the outer ribbon reversed. -/
def H : Finset ℕ := compCuts 6 {3, 4} 6 {1, 4}

/-- The repeating profile `0, 1, -1` on the twelve residue classes. -/
def B0 (x : ZMod 12) : ℤ := if x.val % 3 = 0 then 0 else if x.val % 3 = 1 then 1 else -1

theorem common_six : IsCutSet 6 {2, 3} ∧ IsCutSet 6 {3, 4} ∧ IsCutSet 6 {1, 4} ∧
    F = compCuts 6 {2, 3} 6 {1, 4} ∧ H = compCuts 6 {3, 4} 6 {1, 4} := by
  refine ⟨?_, ?_, ?_, rfl, rfl⟩ <;> unfold IsCutSet <;> decide

theorem valid_F : IsCutSet 36 F :=
  compCuts_isCutSet (by decide) common_six.1 common_six.2.2.1

theorem valid_H : IsCutSet 36 H :=
  compCuts_isCutSet (by decide) common_six.2.1 common_six.2.2.1

theorem inventory_eq : G 36 F = G 36 H := by
  obtain ⟨ha, hz, he, hf, hh⟩ := common_six
  have hr : ({3, 4} : Finset ℕ) = revCuts 6 {2, 3} := by decide
  rw [hf, hh, show 36 = 6 * 6 by rfl, ← Psi_G 6 _ (by decide) he 6 _ ha,
    ← Psi_G 6 _ (by decide) he 6 _ hz, hr, G_revCuts 6 _ ha]

theorem schur_eq : ribbon 36 F = ribbon 36 H :=
  (ribbon_eq_iff (by decide) valid_F valid_H).mpr inventory_eq

private theorem mem_product {a b k : ℕ} (hk : k < 36) :
    k ∈ compCuts 6 {a, b} 6 {1, 4} ↔ k % 3 = 1 ∨ k = 6 * a ∨ k = 6 * b := by
  simp only [mem_compCuts, mem_insert, mem_singleton]
  constructor
  · rintro (⟨y, hy, hyk⟩ | ⟨j, hj, e, he, hjk⟩) <;> omega
  · rintro (h | h | h)
    · exact Or.inr ⟨k / 6, by omega, k % 6, by omega, by omega⟩
    · exact Or.inl ⟨a, Or.inl rfl, h.symm⟩
    · exact Or.inl ⟨b, Or.inr rfl, h.symm⟩

private theorem mem_F {k : ℕ} (hk : k < 36) : k ∈ F ↔ k % 3 = 1 ∨ k = 12 ∨ k = 18 :=
  mem_product (a := 2) (b := 3) hk

private theorem mem_H {k : ℕ} (hk : k < 36) : k ∈ H ↔ k % 3 = 1 ∨ k = 18 ∨ k = 24 :=
  mem_product (a := 3) (b := 4) hk

theorem switches_eq : switches 36 F H = {12, 24} := by
  ext k
  rw [switches, mem_filter, mem_Ioo, mem_insert, mem_singleton]
  by_cases hk : k < 36
  · rw [Ne, sgn_eq_iff, mem_F hk, mem_H hk]
    omega
  · omega

theorem one_switch_rev : 1 ∈ switches 36 F (revCuts 36 H) := by
  rw [switches, mem_filter, mem_Ioo, Ne, sgn_eq_iff, mem_revCuts_iff (by decide) (by decide),
    mem_F (by decide), mem_H (by decide)]
  decide

theorem ne : H ≠ F := by
  intro h
  have hs : 12 ∈ switches 36 F H := by rw [switches_eq]; decide
  simp [h, switches] at hs

theorem ne_rev : H ≠ revCuts 36 F := by
  intro h
  have hs := one_switch_rev
  rw [h, revCuts_revCuts valid_F] at hs
  simp [switches] at hs

theorem agree_three : ∀ k, 0 < k → k < 36 → ¬ 3 ∣ k → sgn F k = sgn H k := by
  intro k _ hk hd
  rw [sgn_eq_iff, mem_F hk, mem_H hk]
  omega

theorem per_three : Per 36 F 3 3 := by
  intro k _ hk hd
  obtain ⟨_, hk', hd'⟩ := Per.shift_mem (by decide : 3 ∣ 36) (dvd_refl 3) hk hd
  rw [sgn_eq_iff, mem_F hk', mem_F hk, Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 36),
    Nat.add_mod_right]
  omega

private theorem least_period : IsLeast {q : ℕ | 0 < q ∧ ∀ x : ZMod 12, B0 (x + q) = B0 x} 3 := by
  refine ⟨⟨by decide, by decide⟩, ?_⟩
  rintro q ⟨hq, h⟩
  have h0 := h 0
  by_contra hlt
  interval_cases q <;> revert h0 <;> decide

theorem profile : Profile 36 F H 12 3 B0 := by
  have hdvd : ∀ k ∈ switches 36 F H, 12 ∣ k := by
    rw [switches_eq]
    norm_num
  refine ⟨by decide, by decide, by decide, hdvd, ?_, ?_, by decide, by decide, ⟨1, by decide⟩,
    ?_, least_period, by decide, by decide⟩
  · intro d _ h
    exact h 12 (by rw [switches_eq]; decide)
  · intro k hk hkN hd
    by_contra h
    exact hd (hdvd k (mem_filter.mpr ⟨mem_Ioo.mpr ⟨hk, hkN⟩, h⟩))
  · intro k hk hkN hd
    simp only [sgn, mem_F hkN, mem_F (by omega : 36 - k < 36), B0, ZMod.val_natCast,
      Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 12)]
    split_ifs <;> omega

/-- Off the two-grid, the first step is a cut and the third is not. -/
theorem not_periodic_two : ¬ OffGridPeriodic 36 F 2 := by
  intro h
  have h13 := h 1 (by decide) (by decide)
  rw [mem_F (by decide), mem_F (by decide)] at h13
  exact absurd h13 (by decide)

theorem no_inner_two : ¬ ∃ A E, IsCutSet 18 A ∧ IsCutSet 2 E ∧ F = compCuts 18 A 2 E :=
  fun h => not_periodic_two ((literal_factor_iff (by decide) (by decide) valid_F).mp h)

/-- Of the two possible orders, only `12, 6` is admissible. -/
theorem coeff_eighteen : mcoef (zp F H 18) {6, 12} = 1 := by
  have hs : sig {6, 12} = 18 := by norm_num [sig]
  have h := adm_rec F H (I := {6, 12}) (by simp) (by decide)
  rw [sum_insert (by decide), sum_singleton, hs, erase_insert (by decide),
    show ({6, 12} : Finset ℕ).erase 12 = {6} by decide,
    adm_singleton F H (by decide), adm_singleton F H (by decide)] at h
  unfold adm at h
  rw [hs] at h
  rw [h]
  simp only [sgn, mem_F (by decide : 6 < 36), mem_F (by decide : 12 < 36),
    mem_H (by decide : 6 < 36), mem_H (by decide : 12 < 36), mem_H (by decide : 18 < 36)]
  decide

theorem zp_eighteen_ne : zp F H 18 ≠ 0 := by
  intro hz
  have h := coeff_eighteen
  simp [hz, mcoef] at h

/-- The aligned pair has a nonunit shared inner at each of weights three and six. -/
theorem shared_three : SharedInner 36 F H 3 :=
  sharedInner_of_per (by decide) valid_F valid_H (by decide) (by decide) agree_three per_three

theorem shared_six : SharedInner 36 F H 6 :=
  ⟨by decide, by decide, {2, 3}, {3, 4}, {1, 4}, common_six⟩

/-- The coefficient at eighteen rules out the switch gcd as the generic weight. -/
theorem generic_six : genericWeight 36 F H = 6 := by
  have hd := (generic_orders (by decide) valid_F valid_H schur_eq ne).2.2.1.dvd_profile profile
  have h18 : genericWeight 36 F H ∣ 18 := by
    rw [(order_gcd_eq valid_F valid_H).2]
    have hm : 18 ∈ supportFinset 36 F H :=
      mem_supportFinset.mpr ⟨by decide, by decide, zp_eighteen_ne⟩
    exact Finset.gcd_dvd (f := id) hm
  exact Nat.dvd_antisymm (Nat.dvd_gcd hd h18) (shared_six.dvd_genericWeight valid_F valid_H)

/-- `sec:generic-orders`: the least compatible weight `T` is three, the greatest shared
weight is six, and the switch gcd is twelve.  Both divisibilities are strict. -/
theorem strict_weights :
    ∃ T, 3 ∣ T ∧ SharedInner 36 F H T ∧ (∀ e, 3 ∣ e → SharedInner 36 F H e → T ∣ e) ∧
      T = 3 ∧ genericWeight 36 F H = 6 ∧ (switches 36 F H).gcd id = 12 ∧
      T ∣ genericWeight 36 F H ∧ T < genericWeight 36 F H ∧
      genericWeight 36 F H ∣ 12 ∧ genericWeight 36 F H < 12 := by
  obtain ⟨T, h3, ht, hmin, hd, hp⟩ :=
    aligned_weights (by decide) valid_F valid_H schur_eq ne profile
  have hT := Nat.dvd_antisymm (hmin 3 dvd_rfl shared_three) h3
  refine ⟨T, h3, ht, hmin, hT, generic_six, ?_, hd, ?_, hp, ?_⟩
  · rw [switches_eq, gcd_insert, gcd_singleton]; rfl
  · rw [hT, generic_six]; decide
  · rw [generic_six]; decide

/-- Two passes the inclusive truncated test on all three sets but is not a shared weight. -/
theorem divisor_not_inner :
    (∀ R, R = colFinset 36 F H ∨ R = expFinset 36 F H ∨ R = supportFinset 36 F H →
      ∀ i ∈ R, i ≤ 34 → 2 ∣ i) ∧ ¬ SharedInner 36 F H 2 := by
  constructor
  · intro R hR
    exact (truncated_test (by decide) valid_F valid_H schur_eq ne (e := 2)
      (by decide) (by decide) (by decide) hR).mp (by rw [generic_six]; decide)
  · intro h
    exact not_periodic_two (offGridPeriodic_of_sgn h.signs.2)

end SkewRibbonClock.StrictExample

namespace SkewRibbonClock

open SkewRibbonCoarsenings

/-- `prop:generic-orders` allows whole reversals: `(1,2)` and `(2,1)` have only the unit
in common.  The cutoff for `e = 1` includes the complementary switch at two. -/
theorem reversed_unit_example :
    let F : Finset ℕ := {1}
    let H := revCuts 3 F
    ribbon 3 F = ribbon 3 H ∧ genericWeight 3 F H = 1 ∧ SharedInner 3 F H 1 ∧
      (1 ∣ genericWeight 3 F H ↔ ∀ i ∈ expFinset 3 F H, i ≤ 2 → 1 ∣ i) := by
  intro F H
  have hf : IsCutSet 3 F := by unfold IsCutSet; decide
  have hg := revCuts_isCutSet hf
  have hne : H ≠ F := by decide
  have heq : ribbon 3 F = ribbon 3 H :=
    (ribbon_eq_iff (by decide) hf hg).mpr (G_revCuts 3 F hf).symm
  have hinner := (generic_orders (by decide) hf hg heq hne).2.2.1
  have h1 : genericWeight 3 F H = 1 :=
    Nat.eq_one_of_dvd_one (hinner.dvd_switch (k := 1) (by decide))
  exact ⟨heq, h1, h1 ▸ hinner, truncated_test (by decide) hf hg heq hne (e := 1)
    (by decide) (by decide) (by decide) (Or.inr (Or.inl rfl))⟩

end SkewRibbonClock
