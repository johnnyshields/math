/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/LeadingPeriod.lean (cited tensor)
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Data.Nat.Find
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel

/-!
# Least periods on the pitch cycle

Formalizes the period conclusion in `lem:leading` in `sec:leading`: a subgroup that preserves only
one nonconstant leading list yields a least proper nontrivial divisor period of that list.
-/

namespace SkewRestorationTensor

variable {n : ℕ} {A : Type*}

/-- A natural-number translation period on the pitch cycle. -/
def PitchPeriod (f : ZMod n → A) (d : ℕ) : Prop := ∀ x, f (x + d) = f x

private theorem pitch_period_add {f : ZMod n → A} {a b : ℕ}
    (ha : PitchPeriod f a) (hb : PitchPeriod f b) : PitchPeriod f (a + b) := by
  intro x
  rw [Nat.cast_add, ← add_assoc, hb, ha]

private theorem pitch_period_mul {f : ZMod n → A} {a : ℕ} (ha : PitchPeriod f a) (k : ℕ) :
    PitchPeriod f (a * k) := by
  induction k with
  | zero => intro x; simp
  | succ k ih => rw [Nat.mul_succ]; exact pitch_period_add ih ha

private theorem pitch_period_sub {f : ZMod n → A} {a b : ℕ}
    (ha : PitchPeriod f a) (hb : PitchPeriod f b) (hle : b ≤ a) : PitchPeriod f (a - b) := by
  intro x
  have e := hb (x + (a - b : ℕ))
  rw [Nat.cast_sub hle, show x + ((a : ZMod n) - b) + b = x + a by abel, ha] at e
  simpa only [Nat.cast_sub hle] using e.symm

/-- A subgroup preserving just `β` gives its least positive period, a proper divisor of `n`.
Every positive period of `β` is a multiple of this period. -/
theorem exists_least_proper_pitch_period [NeZero n] {Θ β : ZMod n → A}
    (hβ : ∃ x y, β x ≠ β y) {H : AddSubgroup (ZMod n)} (hH : H ≠ ⊥)
    (perβ : ∀ t ∈ H, ∀ x, β (x + t) = β x)
    (notPerΘ : ¬ ∀ t ∈ H, ∀ x, Θ (x + t) = Θ x) :
    ∃ q, q ∣ n ∧ 1 < q ∧ q < n ∧ PitchPeriod β q ∧ ¬ PitchPeriod Θ q ∧
      ∀ m, PitchPeriod β m → q ∣ m := by
  classical
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hpn : PitchPeriod β n := fun x => by rw [ZMod.natCast_self, add_zero]
  have hex : ∃ d, 0 < d ∧ PitchPeriod β d := ⟨n, hn, hpn⟩
  let q := Nat.find hex
  obtain ⟨hq0, hq⟩ : 0 < q ∧ PitchPeriod β q := Nat.find_spec hex
  have hdvd (m : ℕ) (hm : PitchPeriod β m) : q ∣ m := by
    have hmul := pitch_period_mul hq (m / q)
    have he := Nat.mod_add_div m q
    have hle : q * (m / q) ≤ m := by omega
    have hsub : m - q * (m / q) = m % q := by omega
    have hmod := pitch_period_sub hm hmul hle
    rw [hsub] at hmod
    apply Nat.dvd_of_mod_eq_zero
    by_contra hz
    have hm0 : 0 < m % q := Nat.pos_of_ne_zero hz
    exact (Nat.not_le_of_lt (Nat.mod_lt m hq0)) (Nat.find_min' hex ⟨hm0, hmod⟩)
  have hq1 : 1 < q := by
    by_contra hh
    have e : q = 1 := by omega
    obtain ⟨x, y, hxy⟩ := hβ
    have ht := pitch_period_mul (f := β) hq (y - x).val x
    rw [e, one_mul, ZMod.natCast_zmod_val, show x + (y - x) = y by abel] at ht
    exact hxy ht.symm
  have hproper : q < n := by
    have hx : ∃ t ∈ H, t ≠ 0 := by
      by_contra! hnone
      apply hH (le_antisymm (fun t ht => AddSubgroup.mem_bot.mpr (hnone t ht)) bot_le)
    obtain ⟨t, ht, ht0⟩ := hx
    have hval0 : 0 < t.val := Nat.pos_of_ne_zero (fun hz => ht0 ((ZMod.val_eq_zero t).mp hz))
    have htv : PitchPeriod β t.val := by
      intro x
      rw [ZMod.natCast_zmod_val]
      exact perβ t ht x
    exact lt_of_le_of_lt (Nat.find_min' hex ⟨hval0, htv⟩) t.val_lt
  refine ⟨q, hdvd n hpn, hq1, hproper, hq, ?_, hdvd⟩
  intro hΘ
  apply notPerΘ
  intro t ht x
  have htv : PitchPeriod β t.val := by
    intro y
    rw [ZMod.natCast_zmod_val]
    exact perβ t ht y
  obtain ⟨k, hk⟩ := hdvd _ htv
  have he := pitch_period_mul hΘ k x
  rwa [← hk, ZMod.natCast_zmod_val] at he

end SkewRestorationTensor
