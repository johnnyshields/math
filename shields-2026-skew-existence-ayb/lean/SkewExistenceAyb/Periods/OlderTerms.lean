/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Periods.GriddedInduction

/-!
# The older-term mean tests on the two gridded starts

The three tests on the older terms of `eq:terminal-square` follow from their shape on the two
legs: an older term sits on an unsafe leg, and differences a partner, a list on the whole cycle,
by a multiple of `h`.  That the older partners are lists on the cycle, that is have period `p`,
is what the terminal lists of `prop:stopped-period` supply; it is assumed here through the type of
`F`.
-/

namespace SkewExistenceAyb

open Finset

/-- The older terms on one leg: coefficient at `x`, partner differenced at `y`. -/
def olderLeg {G K τ : Type*} [Add G] [Ring K] [Fintype τ] (a F : τ → G → K) (s : τ → G → G)
    (x y : G) : K :=
  ∑ t, a t x * (F t (y + s t x) - F t y)

/-- The shape of the older terms: `a n t` is carried by unsafe positions and its shift `s n t` is
a multiple of `h`. -/
structure OlderShape {G K τ : Type*} [AddCommGroup G] [Field K] (H : AddSubgroup G) (γ : G)
    (a : ℕ → τ → G → K) (s : ℕ → τ → G → G) (T : ℕ) : Prop where
  carried : ∀ n ≤ T, ∀ t x, a n t x ≠ 0 → x - γ ∈ H
  step : ∀ n ≤ T, ∀ t x, a n t x ≠ 0 → s n t x ∈ H

/-- A difference by an element of a finite subgroup has zero mean on each of its classes. -/
private theorem sum_coset_difference {G K : Type*} [AddCommGroup G] [AddCommGroup K]
    (P : AddSubgroup G) [Fintype P] (F : G → K) (y : G) {s : G} (hs : s ∈ P) :
    ∑ k : P, (F (y + k + s) - F (y + k)) = 0 := by
  rw [sum_sub_distrib, sub_eq_zero]
  exact Fintype.sum_equiv (Equiv.addRight ⟨s, hs⟩) _ _ fun k => by simp [add_assoc]

/-- The older terms on the fixed leg have zero mean over a class of the other leg. -/
private theorem sum_olderLeg_fixed {G K τ : Type*} [AddCommGroup G] [Field K] [Fintype τ]
    (P : AddSubgroup G) [Fintype P] (a F : τ → G → K) (s : τ → G → G) (x y : G)
    (hs : ∀ t, a t x ≠ 0 → s t x ∈ P) : ∑ k : P, olderLeg a F s x (y + k) = 0 := by
  unfold olderLeg
  rw [sum_comm]
  refine sum_eq_zero fun t _ => ?_
  by_cases ha : a t x = 0
  · simp [ha]
  rw [← mul_sum, sum_coset_difference P (F t) y (hs t ha), mul_zero]

/-- **The induction on costs with the older terms given by their shape.**  From
`eq:terminal-square`, every list on the progression has period `B = ⟨h, supp f⟩` and every active
coefficient shifts every partner whose combined cost fits. -/
theorem periodic_and_shifts_of_olderShape {G K τ : Type*} [AddCommGroup G] [Finite G] [Field K]
    [CharZero K] [Fintype τ] {H : AddSubgroup G} [Fintype H] {γ : G} {f : G → K}
    [Fintype (periodGroup H f)] {X W : ℕ → G → K} {c : ℕ → G} {a F : ℕ → τ → G → K}
    {s : ℕ → τ → G → G} {T : ℕ} (shape : OlderShape H γ a s T)
    (period : ∀ h ∈ H, ∀ x, f (x + h) = f x) (odd : ∀ x, f (γ - x) = -f x)
    (nonzero : ∃ x, f x ≠ 0) (leading : X 0 = f) (shift_zero : c 0 = 0)
    (equation : ∀ n ≤ T, ∀ x y,
      ∑ k ∈ range (n + 1), (X k x * (W (n - k) (y + x + c k) - W (n - k) y)
        + X k y * (W (n - k) (x + y + c k) - W (n - k) x))
        + (olderLeg (a n) (F n) (s n) x y + olderLeg (a n) (F n) (s n) y x) = 0) :
    (∀ n ≤ T, ∀ w ∈ periodGroup H f, ∀ x, W n (x + w) = W n x) ∧
      ∀ v w, v + w ≤ T → ∀ x, X v x ≠ 0 → ∀ y, W w (y + (x + c v)) = W w y := by
  have hHP : H ≤ periodGroup H f := fun h hh => AddSubgroup.subset_closure (Or.inl hh)
  have hγ : γ ∈ periodGroup H f := by
    obtain ⟨z, hz⟩ := nonzero
    have h1 : z ∈ periodGroup H f := AddSubgroup.subset_closure (Or.inr hz)
    have h2 : γ - z ∈ periodGroup H f :=
      AddSubgroup.subset_closure (Or.inr (show f (γ - z) ≠ 0 by rw [odd]; exact neg_ne_zero.2 hz))
    simpa using add_mem h2 h1
  have safe : ∀ n ≤ T, ∀ x y, x - γ ∉ H → olderLeg (a n) (F n) (s n) x y = 0 := by
    intro n hn x y hx
    refine sum_eq_zero fun t _ => ?_
    have : a n t x = 0 := by_contra fun h => hx (shape.carried n hn t x h)
    rw [this, zero_mul]
  refine GriddedData.periodic_and_shifts (H := H) (γ := γ) (f := f)
    (old := fun n x y => olderLeg (a n) (F n) (s n) x y + olderLeg (a n) (F n) (s n) y x)
    { period := period
      odd := odd
      nonzero := nonzero
      leading := leading
      shift_zero := shift_zero
      equation := equation
      old_safe := fun n hn x y hx hy => by rw [safe n hn x y hx, safe n hn y x hy, add_zero]
      old_mean_period := fun n hn x y hy => ?_
      old_mean_step := fun n hn x y _ hy => ?_ }
  · rw [sum_add_distrib, sum_olderLeg_fixed _ _ _ _ _ _ fun t h => hHP (shape.step n hn t x h),
      zero_add]
    refine sum_eq_zero fun k _ => safe n hn _ _ fun hk => hy ?_
    have h := add_mem (hHP hk) hγ
    rw [sub_add_cancel] at h
    simpa using sub_mem h k.2
  · rw [sum_add_distrib, sum_olderLeg_fixed _ _ _ _ _ _ fun t h => shape.step n hn t x h,
      zero_add]
    refine sum_eq_zero fun k _ => safe n hn _ _ fun hk => hy ?_
    simpa [add_sub_right_comm] using sub_mem hk k.2

/-- The hypotheses of `periodic_and_shifts_of_olderShape` are satisfiable with a nontrivial `H`
and with older terms which are individually nonzero; here the two cancel and the lists `W`
vanish. -/
example [Fintype (AddSubgroup.zmultiples (2 : ZMod 4))] :
    ∃ (a F : ℕ → Fin 2 → ZMod 4 → ℚ) (s : ℕ → Fin 2 → ZMod 4 → ZMod 4)
      (f : ZMod 4 → ℚ),
      OlderShape (AddSubgroup.zmultiples 2) 1 a s 3 ∧
      (∀ h ∈ AddSubgroup.zmultiples (2 : ZMod 4), ∀ x, f (x + h) = f x) ∧
      (∀ x, f (1 - x) = -f x) ∧ (∃ x, f x ≠ 0) ∧ a 0 0 1 * (F 0 0 (0 + s 0 0 1) - F 0 0 0) ≠ 0 ∧
      ∀ n x y, olderLeg (a n) (F n) (s n) x y + olderLeg (a n) (F n) (s n) y x = 0 := by
  let a0 : Fin 4 → ℚ := ![0, 1, 0, 1]
  let F0 : Fin 4 → ℚ := ![0, 0, 1, 0]
  let f0 : Fin 4 → ℚ := ![1, -1, 1, -1]
  refine ⟨fun _ _ => a0, fun _ t x => (![1, -1] : Fin 2 → ℚ) t * F0 x, fun _ _ _ => 2, f0,
    ⟨fun _ _ _ x h => ?_, fun _ _ _ _ _ => AddSubgroup.mem_zmultiples _⟩, ?_, ?_,
    ⟨(0 : ZMod 4), one_ne_zero⟩, ?_, fun _ x y => ?_⟩
  · change Fin 4 at x
    fin_cases x
    · exact absurd rfl h
    · exact zero_mem _
    · exact absurd rfl h
    · exact AddSubgroup.mem_zmultiples (2 : ZMod 4)
  · intro h hh
    let P : AddSubgroup (ZMod 4) :=
      { carrier := {h | ∀ x, f0 (x + h : ZMod 4) = f0 x}
        zero_mem' := fun x => by rw [add_zero]
        add_mem' := fun hu hv x => by rw [← add_assoc, hv, hu]
        neg_mem' := fun {u} hu x => by rw [← hu (x + -u), neg_add_cancel_right] }
    have h2 : (2 : ZMod 4) ∈ P := fun x => by
      change Fin 4 at x
      fin_cases x <;> rfl
    exact AddSubgroup.zmultiples_le_of_mem h2 hh
  · intro x
    change Fin 4 at x
    fin_cases x
    · change (-1 : ℚ) = -1
      rfl
    · change (1 : ℚ) = -(-1)
      norm_num
    · change (-1 : ℚ) = -1
      rfl
    · change (1 : ℚ) = -(-1)
      norm_num
  · change (1 : ℚ) * (1 * 1 - 1 * 0) ≠ 0
    norm_num
  · simp only [olderLeg, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

end SkewExistenceAyb
