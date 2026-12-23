/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/Homog/UnitOrder.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Ribbon.Homog.UnitSystem
import SkewRestorationClock.Ribbon.Homog.OrderStep

/-!
# The pole order of the gauge along the units

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`lem:threshold` at span zero): "Positive whole blocks stay invertible generically at
`ν = 0` ... The only singular diagonal blocks there are isolated units."

A *unit setting* is a finite set `Cs` of positive columns with an increasing weak row map `e`
(`c ≤ e c`) and a Laurent-valued vector `W` (`W 0 = 1`, zero off `Cs ∪ {0}`) solving the scaled system
`∑_{k ∈ Cs ∪ {0}} NN (e c) k · W k = 0` for `c ∈ Cs`.  The units are the columns with `e c = c`.
The columns between consecutive units form squares with `c < e c`, so the system is block lower
triangular with the units (single columns with diagonal `T`) separating regular invertible blocks
(`order_propagation`).  Hence `W c` has pole order at most the number of units `≤ c`
(`unit_poleLE`).

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon.Homog

open SkewRestorationClock.Operators SkewRestorationClock.Ribbon

/-- A unit setting: columns `Cs`, rows `e`, and the gauge vector `W` solving the scaled system. -/
structure UnitSetting (Cs : Finset ℕ) (e : ℕ → ℕ) (W : ℕ → LaurentSeries KK) : Prop where
  zero_notMem : 0 ∉ Cs
  mono : ∀ c ∈ Cs, ∀ d ∈ Cs, c < d → e c < e d
  weak : ∀ c ∈ Cs, c ≤ e c
  W0 : W 0 = 1
  Wout : ∀ k, k ∉ Cs → k ≠ 0 → W k = 0
  sys : ∀ c ∈ Cs, ∑ k ∈ insert 0 Cs, NN (e c) k * W k = 0

section Setting

variable {Cs : Finset ℕ} {e : ℕ → ℕ} {W : ℕ → LaurentSeries KK}

/-- The unit columns. -/
def unitSet (Cs : Finset ℕ) (e : ℕ → ℕ) : Finset ℕ := Cs.filter fun c => e c = c

theorem mem_unitSet {c : ℕ} : c ∈ unitSet Cs e ↔ c ∈ Cs ∧ e c = c := by simp [unitSet]

theorem UnitSetting.lt_row (h : UnitSetting Cs e W) {c : ℕ} (hc : c ∈ Cs) (hu : c ∉ unitSet Cs e) :
    c < e c := by
  have := h.weak c hc
  have h2 : e c ≠ c := fun h' => hu (mem_unitSet.mpr ⟨hc, h'⟩)
  omega

theorem UnitSetting.row_lt_unit (h : UnitSetting Cs e W) {c u : ℕ} (hc : c ∈ Cs)
    (hu : u ∈ unitSet Cs e) (hcu : c < u) : e c < u := by
  obtain ⟨hu1, hu2⟩ := mem_unitSet.mp hu
  have := h.mono c hc u hu1 hcu
  omega

/-- The block index: `2 · #(units < c) + [c is a unit]`. -/
def rho (Cs : Finset ℕ) (e : ℕ → ℕ) (c : ℕ) : ℕ :=
  ((unitSet Cs e).filter (· < c)).card + ((unitSet Cs e).filter (· ≤ c)).card

theorem rho_mono {c c' : ℕ} (h : c ≤ c') : rho Cs e c ≤ rho Cs e c' := by
  unfold rho
  have h1 : ((unitSet Cs e).filter (· < c)).card ≤ ((unitSet Cs e).filter (· < c')).card :=
    Finset.card_le_card (fun u hu => by
      simp only [Finset.mem_filter] at hu ⊢; exact ⟨hu.1, by omega⟩)
  have h2 : ((unitSet Cs e).filter (· ≤ c)).card ≤ ((unitSet Cs e).filter (· ≤ c')).card :=
    Finset.card_le_card (fun u hu => by
      simp only [Finset.mem_filter] at hu ⊢; exact ⟨hu.1, by omega⟩)
  omega

theorem card_le_eq {c : ℕ} :
    ((unitSet Cs e).filter (· ≤ c)).card =
      ((unitSet Cs e).filter (· < c)).card + (if c ∈ unitSet Cs e then 1 else 0) := by
  classical
  have : (unitSet Cs e).filter (· ≤ c) =
      (unitSet Cs e).filter (· < c) ∪ (unitSet Cs e).filter (fun a => a = c) := by
    ext a; simp only [Finset.mem_filter, Finset.mem_union]; constructor
    · rintro ⟨h1, h2⟩; rcases h2.lt_or_eq with h | h
      · exact Or.inl ⟨h1, h⟩
      · exact Or.inr ⟨h1, h⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, h2.le⟩
      · exact ⟨h1, h2.le⟩
  rw [this, Finset.card_union_of_disjoint, Finset.filter_eq']
  · split_ifs <;> simp
  · rw [Finset.disjoint_filter]
    intro a _ h1 h2; omega

theorem rho_eq {c : ℕ} : rho Cs e c =
    2 * ((unitSet Cs e).filter (· < c)).card + (if c ∈ unitSet Cs e then 1 else 0) := by
  unfold rho; rw [card_le_eq]; ring

/-- Odd block indices are exactly the units. -/
theorem rho_odd_iff {c : ℕ} : rho Cs e c % 2 = 1 ↔ c ∈ unitSet Cs e := by
  rw [rho_eq]
  split_ifs with h <;> simp [h] <;> omega

theorem rho_lt_of_unit {i j : ℕ} (hi : i ∈ unitSet Cs e) (hij : i < j) :
    rho Cs e i < rho Cs e j := by
  have h1 : ((unitSet Cs e).filter (· ≤ i)).card ≤ ((unitSet Cs e).filter (· < j)).card :=
    Finset.card_le_card (fun u hu => by
      simp only [Finset.mem_filter] at hu ⊢; exact ⟨hu.1, by omega⟩)
  have h2 : ((unitSet Cs e).filter (· ≤ i)).card ≤ ((unitSet Cs e).filter (· ≤ j)).card :=
    Finset.card_le_card (fun u hu => by
      simp only [Finset.mem_filter] at hu ⊢; exact ⟨hu.1, by omega⟩)
  have h3 := card_le_eq (Cs := Cs) (e := e) (c := i)
  rw [if_pos hi] at h3
  unfold rho
  omega

/-- **Rows of an earlier block precede the columns of a later block.** -/
theorem UnitSetting.cut (h : UnitSetting Cs e W) {c₁ c₂ : ℕ} (h₁ : c₁ ∈ Cs)
    (hρ : rho Cs e c₁ < rho Cs e c₂) : e c₁ < c₂ := by
  by_contra hnot
  push Not at hnot
  rcases le_or_gt c₂ c₁ with hle | hlt
  · have := rho_mono (Cs := Cs) (e := e) hle
    omega
  · have hc1u : c₁ ∉ unitSet Cs e := fun hu => by
      have := (mem_unitSet.mp hu).2
      omega
    have hbig : ∀ u ∈ unitSet Cs e, c₁ < u → c₂ < u := fun u hu hlt' => by
      have := h.row_lt_unit h₁ hu hlt'
      omega
    unfold rho at hρ
    have h1 : ((unitSet Cs e).filter (· < c₂)).card ≤ ((unitSet Cs e).filter (· < c₁)).card :=
      Finset.card_le_card (fun u hu => by
        simp only [Finset.mem_filter] at hu ⊢
        refine ⟨hu.1, ?_⟩
        by_contra hnu
        push Not at hnu
        have hne : u ≠ c₁ := fun heq => hc1u (heq ▸ hu.1)
        have := hbig u hu.1 (lt_of_le_of_ne hnu (Ne.symm hne))
        omega)
    have h2 : ((unitSet Cs e).filter (· ≤ c₂)).card ≤ ((unitSet Cs e).filter (· ≤ c₁)).card :=
      Finset.card_le_card (fun u hu => by
        simp only [Finset.mem_filter] at hu ⊢
        refine ⟨hu.1, ?_⟩
        by_contra hnu
        push Not at hnu
        have := hbig u hu.1 hnu
        omega)
    omega

/-- The number of odd integers `≤ 2a` and `≤ 2a + 1`. -/
theorem unitCount_odd (a : ℕ) :
    unitCount (fun k => k % 2 = 1) (2 * a) = a ∧
      unitCount (fun k => k % 2 = 1) (2 * a + 1) = a + 1 := by
  induction a with
  | zero => constructor <;> (unfold unitCount; decide)
  | succ a ih =>
    have hs : ∀ k, unitCount (fun k => k % 2 = 1) (k + 1) =
        unitCount (fun k => k % 2 = 1) k + (if (k + 1) % 2 = 1 then 1 else 0) := fun k => by
      unfold unitCount
      rw [Finset.range_add_one (n := k + 1), Finset.filter_insert]
      split_ifs with h
      · rw [Finset.card_insert_of_notMem (by simp)]
      · simp
    have e1 : 2 * (a + 1) = (2 * a + 1) + 1 := by ring
    refine ⟨?_, ?_⟩
    · rw [e1, hs, ih.2]; simp [Nat.add_mod]
    · rw [hs, e1, hs, ih.2]
      simp [Nat.add_mod]

theorem unitCount_rho {c : ℕ} :
    unitCount (fun k => k % 2 = 1) (rho Cs e c) = ((unitSet Cs e).filter (· ≤ c)).card := by
  rw [rho_eq, card_le_eq]
  split_ifs with h
  · rw [(unitCount_odd _).2]
  · rw [add_zero, (unitCount_odd _).1, add_zero]

theorem Regular.neg' {f : LaurentSeries KK} (hf : Regular f) : Regular (-f) := neg_mem hf

/-- **The pole order of the gauge along the units.**  `W c` has pole order at most the number of
units `≤ c`. -/
theorem UnitSetting.poleLE (h : UnitSetting Cs e W) :
    ∀ c ∈ Cs, PoleLE (W c) (((unitSet Cs e).filter (· ≤ c)).card : ℤ) := by
  have hsol : ∀ i : Cs, ∑ j : Cs, NN (e i.1) j.1 * W j.1 = -NN (e i.1) 0 := by
    intro i
    have h1 := h.sys i.1 i.2
    rw [Finset.sum_insert h.zero_notMem, h.W0, mul_one] at h1
    rw [Finset.sum_coe_sort Cs (fun k => NN (e i.1) k * W k)]
    exact eq_neg_of_add_eq_zero_right h1
  have hunit : ∀ i : Cs, rho Cs e i.1 % 2 = 1 →
      (∀ j : Cs, rho Cs e j.1 = rho Cs e i.1 → j = i) ∧
        NN (e i.1) i.1 = HahnSeries.single (1 : ℤ) (1 : KK) := by
    intro i hi
    have hiU := rho_odd_iff.mp hi
    refine ⟨fun j hj => ?_, ?_⟩
    · have hjU := rho_odd_iff.mp (by rw [hj]; exact hi)
      refine Subtype.ext ?_
      rcases lt_trichotomy j.1 i.1 with hlt | heq | hgt
      · have := rho_lt_of_unit hjU hlt
        omega
      · exact heq
      · have := rho_lt_of_unit hiU hgt
        omega
    · rw [(mem_unitSet.mp hiU).2, NN_self]
  have hpos : ∀ k, ¬ (k % 2 = 1) → ∃ R : Cs → Cs → LaurentSeries KK, (∀ j l, Regular (R j l)) ∧
      ∀ l j : Cs, rho Cs e l.1 = k → rho Cs e j.1 = k →
        ∑ m ∈ Finset.univ.filter (fun m : Cs => rho Cs e m.1 = k), R l m * NN (e m.1) j.1 =
          if l = j then 1 else 0 := by
    intro k hk
    let val : {c : Cs // rho Cs e c.1 = k} → ℕ := fun b => b.1.1
    let row : {c : Cs // rho Cs e c.1 = k} → ℕ := fun b => e b.1.1
    have hval : StrictMono val := fun a b hab => hab
    have hrow : StrictMono row := fun a b hab => h.mono a.1.1 a.1.2 b.1.1 b.1.2 hab
    have hlt : ∀ b, val b < row b := fun b => by
      have hbU : b.1.1 ∉ unitSet Cs e := fun hu => hk (by rw [← b.2]; exact rho_odd_iff.mpr hu)
      exact h.lt_row b.1.2 hbU
    obtain ⟨R', hR'reg, hR'⟩ := exists_regular_left_inv val row hval hrow hlt
    refine ⟨fun l m => if hh : rho Cs e l.1 = k ∧ rho Cs e m.1 = k then
      R' ⟨l, hh.1⟩ ⟨m, hh.2⟩ else 0, fun j l => ?_, fun l j hl hj => ?_⟩
    · dsimp only
      split_ifs
      · exact hR'reg _ _
      · exact zero_mem _
    · have hsum : ∑ m ∈ Finset.univ.filter (fun m : Cs => rho Cs e m.1 = k),
          (if hh : rho Cs e l.1 = k ∧ rho Cs e m.1 = k then R' ⟨l, hh.1⟩ ⟨m, hh.2⟩ else 0) *
            NN (e m.1) j.1 =
          ∑ m' : {c : Cs // rho Cs e c.1 = k}, R' ⟨l, hl⟩ m' * NSys val row m' ⟨j, hj⟩ := by
        rw [Finset.sum_subtype (Finset.univ.filter (fun m : Cs => rho Cs e m.1 = k))
          (p := fun m : Cs => rho Cs e m.1 = k) (fun x => by simp)]
        refine Finset.sum_congr rfl fun m' _ => ?_
        rw [dif_pos ⟨hl, m'.2⟩]
        rfl
      have h2 := congrArg (fun M : Matrix {c : Cs // rho Cs e c.1 = k} {c : Cs // rho Cs e c.1 = k}
        (LaurentSeries KK) => M ⟨l, hl⟩ ⟨j, hj⟩) hR'
      simp only [Matrix.mul_apply, Matrix.one_apply] at h2
      rw [hsum, h2]
      by_cases hlj : l = j
      · subst hlj; simp
      · have : (⟨l, hl⟩ : {c : Cs // rho Cs e c.1 = k}) ≠ ⟨j, hj⟩ := fun hh => hlj (congrArg Subtype.val hh)
        simp [hlj, this]
  have key := order_propagation (fun i : Cs => rho Cs e i.1) (fun k => k % 2 = 1)
    (Matrix.of fun i j : Cs => NN (e i.1) j.1) (fun i : Cs => W i.1) (fun i : Cs => -NN (e i.1) 0)
    hsol (fun i => Regular.poleLE (Regular.neg' (NN_regular _ _)))
    (fun i j hij => NN_eq_zero (h.cut i.2 hij)) (fun i j => NN_regular _ _) hunit
    (fun k hk => by
      obtain ⟨R, hR, hRinv⟩ := hpos k hk
      exact ⟨R, hR, hRinv⟩)
  intro c hc
  have := key ⟨c, hc⟩
  rw [unitCount_rho] at this
  exact this

end Setting

end SkewRestorationClock.Ribbon.Homog
