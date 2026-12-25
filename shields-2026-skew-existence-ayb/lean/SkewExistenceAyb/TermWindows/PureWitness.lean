/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.TermWindows.PureSteps
import SkewExistenceAyb.Terminal.Witness

/-!
# An instance of the pure comparisons

`pure_witness`: `Band`, `PostRows`, the rows below the lag, the grades through the span and
`PureInputs` at every cost above the span hold together with a nonzero carrier and pulse.  The
tables are not taken from words.
-/

namespace SkewExistenceAyb.TermWindows.PureWitness

open Finset SkewExistenceAyb.Terminal SkewExistenceAyb.Terminal.Witness

/-- A column on the multiples of `5`, of period `10` near the anchor. -/
def w (s : ℕ) : ℚ := if s = 5 ∨ s = 15 then 1 else if s = 25 ∨ s = 35 then -1 else 0

theorem w_supp {s : ℕ} (h : w s ≠ 0) : s = 5 ∨ s = 15 ∨ s = 25 ∨ s = 35 := by
  by_contra c
  simp only [not_or] at c
  exact h (by simp [w, c.1, c.2.1, c.2.2.1, c.2.2.2])

theorem w_zero {s : ℕ} (h : s = 0 ∨ 40 ≤ s) : w s = 0 :=
  by_contra fun c => by have := w_supp c; omega

theorem w_odd (s : ℕ) : w (40 - s) = -w s := by
  by_cases h : 40 ≤ s
  · rw [w_zero (Or.inl (by omega)), w_zero (Or.inr h), neg_zero]
  have key : ∀ s < 40, w (40 - s) = -w s := by
    intro s hs
    unfold w
    interval_cases s <;> norm_num
  exact key s (by omega)

theorem x_zero {b : ℕ} (h : b % 5 = 4 ∨ b % 5 = 0) : x b = 0 := by
  unfold x
  split_ifs
  swap
  · rfl
  rw [← ZMod.natCast_mod b 5]
  rcases h with h | h <;> rw [h] <;> decide

theorem key (a b c : ℕ) (ha : a ≤ 41) (hb : b ≤ 41) (s : a + b + c = 80) :
    w c * (x a + x b) = 0 := by
  by_cases h : w c = 0
  · rw [h, zero_mul]
  have hc := w_supp h
  have sum : x a + x b = 0 := by
    have big : ∀ a b : ℕ, 40 ≤ a → a ≤ 41 → a + b + c = 80 → x a + x b = 0 := by
      intro a b h1 h2 s
      rw [show x a = 0 from ite_eq_right (by omega), zero_add, x_zero (by omega)]
    by_cases ha' : 40 ≤ a
    · exact big a b ha' ha s
    by_cases hb' : 40 ≤ b
    · rw [add_comm]; exact big b a hb' hb (by omega)
    have : (a : ZMod 5) = -(b : ZMod 5) := by
      refine eq_neg_of_add_eq_zero_left ?_
      rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff]
      omega
    unfold x
    rw [ite_eq_left (by omega), ite_eq_left (by omega), this, f_odd, neg_add_cancel]
  rw [sum, mul_zero]

theorem prod_zero {u v a b : ℕ} (h : u + v + a + b ≠ 80) : tab x u v * tab w a b = 0 := by
  unfold tab
  split_ifs <;> first | omega | simp

theorem first (a b c : ℕ) (s : a + b + c = 80) :
    ∑ p ∈ range (b + 1), tab x a p * tab w (b - p) c = x (40 - a) * w c := by
  rw [sum_eq_single (40 - a)]
  · unfold tab
    by_cases h : a ≤ 40
    · rw [ite_eq_left (by omega)]
      by_cases hc : c ≤ 40
      · by_cases hp : 40 - a ≤ b
        · rw [ite_eq_left (by omega)]
        · rw [w_zero (Or.inr (by omega)), mul_zero]
          split_ifs <;> simp
      · rw [w_zero (Or.inr (by omega)), mul_zero]
        split_ifs <;> simp
    · rw [ite_eq_right (by omega), show 40 - a = 0 by omega]
      simp [x]
  · intro p _ hp
    unfold tab
    by_cases h : a + p = 40
    · omega
    · rw [ite_eq_right h, zero_mul]
  · intro h
    rw [mem_range] at h
    rw [show tab w (b - (40 - a)) c = 0 by
      unfold tab
      rw [w_zero (Or.inr (by omega)), ite_self], mul_zero]

theorem second (a b c : ℕ) (s : a + b + c = 80) :
    ∑ p ∈ range (a + 1), tab x p b * tab w c (a - p) = x b * w (40 - c) := by
  have w0 : 40 < c → w (40 - c) = 0 := fun h => w_zero (Or.inl (by omega))
  have x0 : 40 < b → x b = 0 := fun h => ite_eq_right (by omega)
  rw [sum_eq_single (40 - b)]
  · unfold tab
    by_cases hb : b ≤ 40
    · rw [ite_eq_left (by omega)]
      by_cases hc : c ≤ 40
      · by_cases hp : 40 - b ≤ a
        · rw [ite_eq_left (by omega), show a - (40 - b) = 40 - c by omega]
        · omega
      · rw [w0 (by omega), ite_eq_right (by omega)]
    · rw [ite_eq_right (by omega), x0 (by omega), zero_mul, zero_mul]
  · intro p _ hp
    unfold tab
    by_cases h : p + b = 40
    · omega
    · rw [ite_eq_right h, zero_mul]
  · intro h
    rw [mem_range] at h
    rw [show tab w c (a - (40 - b)) = 0 from ite_eq_right (by omega), mul_zero]

theorem term (a b c : ℕ) (ha : a ≤ 41) (hb : b ≤ 41) (s : a + b + c = 80) :
    ∑ p ∈ range (b + 1), tab x a p * tab w (b - p) c
      + ∑ p ∈ range (a + 1), tab x p b * tab w c (a - p) = 0 := by
  rw [first a b c s, second a b c s, x_odd, w_odd]
  linear_combination -key a b c ha hb s

theorem pol : ∀ α ≤ 40 + 1, ∀ β ≤ 40 + 1, ∀ γ ≤ 40 + 1,
    (∑ p ∈ range (β + 1), tab x α p * tab w (β - p) γ
        + ∑ p ∈ range (α + 1), tab x p β * tab w γ (α - p))
      + (∑ p ∈ range (γ + 1), tab x β p * tab w (γ - p) α
        + ∑ p ∈ range (β + 1), tab x p γ * tab w α (β - p))
      + (∑ p ∈ range (α + 1), tab x γ p * tab w (α - p) β
        + ∑ p ∈ range (γ + 1), tab x p α * tab w β (γ - p)) = 0 := by
  intro α hα β hβ γ hγ
  by_cases s : α + β + γ = 80
  · rw [term α β γ hα hβ s, term β γ α hβ hγ (by omega), term γ α β hγ hα (by omega),
      add_zero, add_zero]
  · have z : ∀ (u m v : ℕ), u + m + v ≠ 80 →
        ∑ p ∈ range (m + 1), tab x u p * tab w (m - p) v = 0 := fun u m v h =>
      sum_eq_zero fun p hp => prod_zero (by have := mem_range.1 hp; omega)
    have z' : ∀ (u m v : ℕ), u + m + v ≠ 80 →
        ∑ p ∈ range (m + 1), tab x p u * tab w v (m - p) = 0 := fun u m v h =>
      sum_eq_zero fun p hp => prod_zero (by have := mem_range.1 hp; omega)
    rw [z α β γ s, z' β α γ (by omega), z β γ α (by omega), z' γ β α (by omega),
      z γ α β (by omega), z' α γ β (by omega)]
    simp

theorem band : Band (K := ℚ) (tab x) (tab w) 40 1 0 0 5 5 f where
  X_skew := tab_skew x x_odd
  Y_skew := tab_skew w w_odd
  X_low _ _ _ := ite_eq_right (by omega)
  Y_low _ _ _ := ite_eq_right (by omega)
  pol := pol
  δ_le := le_rfl
  d_n := by norm_num
  d_t := dvd_rfl
  width := by norm_num
  odd y := by rw [Nat.cast_zero, zero_sub, f_odd]
  blank z h1 h2 := by
    obtain rfl | rfl | rfl : z = -1 ∨ z = 0 ∨ z = 1 := by omega
    all_goals decide
  least i h := by
    rw [show ((5 : ℕ) : ℤ) = 5 from rfl]
    have h2 := h 2
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd i 5).1 ?_
    revert h2
    generalize (i : ZMod 5) = z
    revert z
    decide
  actual j j0 j1 off := by
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le j0
    have k0 : k ≠ 0 := fun c => off (by rw [c]; exact dvd_zero _)
    have k40 : k ≠ 40 := fun c => off (by rw [c]; norm_num)
    have h1 : tabX (tab x) 40 0 0 (k : ℤ) = x k := by
      unfold tabX zent tab
      rw [ite_eq_left (by omega), ite_eq_left (by omega)]
      congr 1
    rw [h1, Int.cast_natCast]
    exact ite_eq_left (by omega)
  old a b h lt := absurd (ite_eq_right (by omega) : tab x a b = 0) h

theorem V_pos {s : ℕ} (s0 : s ≠ 0) (i : ℤ) : tabC (tab w) 40 s i = 0 := by
  unfold tabC zent tab
  split_ifs <;> first | rfl | omega

theorem post : PostRows (tab w) 40 1 5 5 := by
  intro s _ _ i off _ _
  by_cases s0 : s = 0
  · subst s0
    unfold tabC zent tab
    split_ifs with c c'
    swap
    · rfl
    swap
    · rfl
    refine by_contra fun h => off ?_
    have := w_supp h
    exact ⟨i / 5, by omega⟩
  · exact V_pos s0 i

/-- All the inputs of `griddedVanishing_of_pure` hold, with `p = 10`, `i₀ = 5`, and a nonzero
carrier and pulse. -/
theorem pure_witness : GriddedVanishing (tab w) 40 1 5 5 ∧ tab w 35 5 ≠ 0 ∧ f 2 ≠ 0 := by
  refine ⟨griddedVanishing_of_pure band post (fun h => absurd rfl h) (fun a ha q => ?_)
    (fun s _ off i => V_pos (fun c => off (by rw [c]; exact dvd_zero _)) i)
    (fun s es _ off _ => Or.inl ?_),
    by norm_num [tab, w], by decide⟩
  · unfold tab
    split_ifs with c
    swap
    · rfl
    exact by_contra fun h => by have := w_supp h; omega
  have s6 : s ≤ 6 := by omega
  have s0 : s ≠ 0 := by omega
  have a5 : tabC (tab w) 40 0 ((5 : ℕ) : ℤ) = 1 := by norm_num [tabC, zent, tab, w]
  have a15 : tabC (tab w) 40 0 (((5 : ℕ) : ℤ) + (10 : ℕ)) = 1 := by
    norm_num [tabC, zent, tab, w]
  refine ⟨10, 5,
    { p_pos := by norm_num
      d_p := by norm_num
      i₀_pos := by norm_num
      i₀_le := by norm_num
      d_i₀ := dvd_rfl
      room := by omega
      anchor_room := by omega
      lag_room := by norm_num
      anchor_ne := by rw [a5]; exact one_ne_zero
      anchor := fun u _ => ?_
      old_anchor := fun _ _ _ _ _ _ _ _ => by simp
      period := fun i _ _ => by rw [V_pos s0, V_pos s0]
      old_mean := fun i _ _ _ c _ _ _ => by simp
      zero := V_pos s0 0 }⟩
  by_cases u0 : u = 0
  · subst u0
    rw [a15, a5]
  · rw [V_pos u0, V_pos u0]

end SkewExistenceAyb.TermWindows.PureWitness
