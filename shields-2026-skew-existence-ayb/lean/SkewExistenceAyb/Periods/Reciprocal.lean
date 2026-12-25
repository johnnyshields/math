/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# Reciprocal addition

The last part of the simultaneous induction proving `prop:stopped-period`: the consequences of
the equation `eq:reciprocal-level`,
`f x (E y - E (x + y)) + f y (E x - E (x + y)) = 0`
on two safe positions.  Here `f` is the leading level, `E` the list being measured and `S` the
set of safe positions.  A landing outside `S` has vanishing coefficient, `f x + f y = 0`.
-/

namespace SkewExistenceAyb

variable {G K V : Type*} [AddCommGroup G] [Field K] [AddCommGroup V] [Module K V]
  {S : Set G} {f : G → K} {E : G → V}

/-- When zero is safe, every active safe position has the value at zero. -/
theorem eq_value_zero_of_reciprocal
    (heq : ∀ x ∈ S, ∀ y ∈ S, f x • (E y - E (x + y)) + f y • (E x - E (x + y)) = 0)
    (h0 : (0 : G) ∈ S) {x : G} (hx : x ∈ S) (hfx : f x ≠ 0) : E x = E 0 := by
  have h := heq x hx 0 h0
  rw [add_zero, sub_self, smul_zero, add_zero] at h
  exact (sub_eq_zero.1 ((smul_eq_zero.1 h).resolve_left hfx)).symm

/-- One step of reciprocal addition: from two active safe positions with different values, the
landing is safe, its level is the harmonic combination, and its value still differs. -/
theorem reciprocal_step
    (heq : ∀ x ∈ S, ∀ y ∈ S, f x • (E y - E (x + y)) + f y • (E x - E (x + y)) = 0)
    (hland : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S → f x + f y = 0)
    (hneg : ∀ x ∈ S, -x ∈ S) (hodd : ∀ x ∈ S, f (-x) = -f x)
    {x y : G} (hEneg : E (-y) = E y) (hx : x ∈ S) (hy : y ∈ S) (hfx : f x ≠ 0) (hfy : f y ≠ 0)
    (hne : E x ≠ E y) :
    x + y ∈ S ∧ f (x + y) ≠ 0 ∧ E (x + y) ≠ E y ∧ (f (x + y))⁻¹ = (f x)⁻¹ + (f y)⁻¹ := by
  have hsum : f x + f y ≠ 0 := by
    intro h
    have h' := heq x hx y hy
    have hfy' : f y = -f x := eq_neg_of_add_eq_zero_right h
    have : f x • (E y - E x) = 0 := by
      rw [← h', hfy']
      module
    exact hne (sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_left hfx)).symm
  have hz : x + y ∈ S := by
    by_contra hz
    exact hsum (hland x hx y hy hz)
  have hL : (f x + f y) • (E (x + y) - E y) = f y • (E x - E y) := by
    have h' := heq x hx y hy
    rw [← sub_eq_zero, ← neg_eq_zero, ← h']
    module
  have hLne : E (x + y) - E y ≠ 0 := by
    intro h
    rw [h, smul_zero, eq_comm, smul_eq_zero] at hL
    exact hne (sub_eq_zero.1 (hL.resolve_left hfy))
  have h2 := heq (x + y) hz (-y) (hneg y hy)
  rw [add_neg_cancel_right, hodd y hy, hEneg] at h2
  have hfz : f (x + y) * (f x + f y) = f x * f y := by
    have : (f (x + y) * (f x + f y) - f x * f y) • (E x - E y) = 0 := by
      have h3 : (f (x + y)) • (E x - E y) = f y • (E x - E (x + y)) := by
        rw [← sub_eq_zero, ← neg_eq_zero, ← h2]
        module
      have h4 : (f x + f y) • (E x - E (x + y)) = f x • (E x - E y) := by
        have : (f x + f y) • (E x - E (x + y))
            = (f x + f y) • (E x - E y) - (f x + f y) • (E (x + y) - E y) := by module
        rw [this, hL]
        module
      rw [sub_smul, mul_comm (f (x + y)), mul_smul, h3, smul_comm, h4, smul_smul,
        mul_comm (f y), sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hne))
  have hfz0 : f (x + y) ≠ 0 := by
    intro h
    rw [h, zero_mul] at hfz
    exact mul_ne_zero hfx hfy hfz.symm
  refine ⟨hz, hfz0, fun h => hLne (by rw [h, sub_self]), ?_⟩
  field_simp
  linear_combination -hfz

/-- When zero is unsafe and opposite positions carry opposite levels, all active safe positions
have one common value.  Successive reciprocals `1 / f x + j / f y` cannot close up on a finite
cycle. -/
theorem eq_value_of_reciprocal [Finite G] [CharZero K]
    (heq : ∀ x ∈ S, ∀ y ∈ S, f x • (E y - E (x + y)) + f y • (E x - E (x + y)) = 0)
    (hland : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S → f x + f y = 0)
    (hneg : ∀ x ∈ S, -x ∈ S) (hodd : ∀ x ∈ S, f (-x) = -f x) (h0 : (0 : G) ∉ S)
    {x y : G} (hx : x ∈ S) (hy : y ∈ S) (hfx : f x ≠ 0) (hfy : f y ≠ 0) : E x = E y := by
  by_contra hne
  have hEneg : E (-y) = E y := by
    have h := heq y hy (-y) (hneg y hy)
    have hz : y + -y ∉ S := by rwa [add_neg_cancel]
    rw [hodd y hy] at h
    have : f y • (E (-y) - E y) = 0 := by
      rw [← h]
      module
    exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_left hfy)
  have key : ∀ j : ℕ, x + j • y ∈ S ∧ f (x + j • y) ≠ 0 ∧ E (x + j • y) ≠ E y ∧
      (f (x + j • y))⁻¹ = (f x)⁻¹ + j * (f y)⁻¹ := by
    intro j
    induction j with
    | zero => simpa using ⟨hx, hfx, hne⟩
    | succ j ih =>
      obtain ⟨hz, hfz, hEz, hinv⟩ := ih
      have h := reciprocal_step heq hland hneg hodd hEneg hz hy hfz hfy hEz
      rw [succ_nsmul, ← add_assoc]
      refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
      rw [h.2.2.2, hinv]
      push_cast
      ring
  have h := (key (addOrderOf y)).2.2.2
  rw [addOrderOf_nsmul_eq_zero, add_zero, left_eq_add, mul_eq_zero, Nat.cast_eq_zero,
    inv_eq_zero] at h
  exact h.elim (addOrderOf_pos y).ne' hfy

/-- An inactive safe position keeps its value under every safe active shift, and the landing is
safe. -/
theorem value_add_of_inactive
    (heq : ∀ x ∈ S, ∀ y ∈ S, f x • (E y - E (x + y)) + f y • (E x - E (x + y)) = 0)
    (hland : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S → f x + f y = 0)
    {x y : G} (hx : x ∈ S) (hy : y ∈ S) (hfx : f x = 0) (hfy : f y ≠ 0) :
    x + y ∈ S ∧ E (x + y) = E x := by
  have hz : x + y ∈ S := by
    by_contra hz
    have h := hland x hx y hy hz
    rw [hfx, zero_add] at h
    exact hfy h
  have h := heq x hx y hy
  rw [hfx, zero_smul, zero_add] at h
  exact ⟨hz, (sub_eq_zero.1 ((smul_eq_zero.1 h).resolve_left hfy)).symm⟩

/-- The hypotheses of `eq_value_of_reciprocal` are satisfiable with active safe positions. -/
example : ∃ (S : Set (ZMod 3)) (f E : ZMod 3 → ℚ),
    (∀ x ∈ S, ∀ y ∈ S, f x • (E y - E (x + y)) + f y • (E x - E (x + y)) = 0) ∧
    (∀ x ∈ S, ∀ y ∈ S, x + y ∉ S → f x + f y = 0) ∧ (∀ x ∈ S, -x ∈ S) ∧
    (∀ x ∈ S, f (-x) = -f x) ∧ (0 : ZMod 3) ∉ S ∧ (1 : ZMod 3) ∈ S ∧ f 1 ≠ 0 := by
  refine ⟨{x | x ≠ 0}, (![0, 1, -1] : Fin 3 → ℚ), fun _ => 0,
    by simp, ?_, fun x hx => neg_ne_zero.2 hx, ?_, by simp, ?_, by simp⟩
  · intro x hx y hy h
    change Fin 3 at x y
    fin_cases x <;> fin_cases y
    all_goals first
      | exact absurd rfl hx
      | exact absurd rfl hy
      | exact absurd (show (1 : ZMod 3) + 1 ≠ 0 by decide) h
      | exact absurd (show (2 : ZMod 3) + 2 ≠ 0 by decide) h
      | exact (show (1 : ℚ) + -1 = 0 by norm_num)
      | exact (show (-1 : ℚ) + 1 = 0 by norm_num)
  · intro x hx
    change Fin 3 at x
    fin_cases x
    · exact absurd rfl hx
    · rfl
    · change (1 : ℚ) = -(-1)
      norm_num
  · exact (show (1 : ZMod 3) ≠ 0 by decide)

end SkewExistenceAyb
