/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# Completion on a cycle

The step **Completion on a cycle** in the proof of `prop:two-boxes`
(`subsec:component-projection`): if the coefficient equation for two completed odd lists holds on
the triples of the given sum with at most one argument at the center, then it holds on all of
them.
-/

namespace SkewExistenceAyb

open Finset

variable {K : Type*} [Field K] [CharZero K] {G : Type*} [AddCommGroup G]

/-- A list odd about some center has sum zero. -/
theorem sum_eq_zero_of_odd_about [Fintype G] (f : G → K) (c : G) (hf : ∀ i, f (c - i) = -f i) :
    ∑ i, f i = 0 := by
  have e : ∑ i, f (c - i) = ∑ i, f i := Equiv.sum_comp (Equiv.subLeft c) f
  rw [sum_congr rfl fun i _ => hf i, sum_neg_distrib] at e
  have : (2 : K) * ∑ i, f i = 0 := by linear_combination -e
  exact (mul_eq_zero.1 this).resolve_left two_ne_zero

/-- **Completion on a cycle.**  `B` is odd about `ρ` and `F` is odd about `ρ - σ`.  If the cyclic
coefficient equation holds on every triple of sum `ρ - σ` with at most one argument equal to `ρ`,
then it holds on every triple of sum `ρ - σ`. -/
theorem cycle_completion [Finite G] (B F : G → K) (ρ σ : G) (hB : ∀ i, B (ρ - i) = -B i)
    (hF : ∀ i, F (ρ - σ - i) = -F i)
    (heq : ∀ i j k, i + j + k = ρ - σ → ¬(i = ρ ∧ j = ρ) → ¬(j = ρ ∧ k = ρ) → ¬(i = ρ ∧ k = ρ) →
      F i * (B j + B k) + F j * (B k + B i) + F k * (B i + B j) = 0) :
    ∀ i j k, i + j + k = ρ - σ →
      F i * (B j + B k) + F j * (B k + B i) + F k * (B i + B j) = 0 := by
  classical
  have := Fintype.ofFinite G
  set S : G → G → G → K :=
    fun i j k => F i * (B j + B k) + F j * (B k + B i) + F k * (B i + B j) with hS
  have rot : ∀ i j k, S i j k = S j k i := fun i j k => by simp only [hS]; ring
  have swap : ∀ i j k, S i j k = S j i k := fun i j k => by simp only [hS]; ring
  set r := ρ - σ with hr
  set c := r - ρ - ρ with hc
  have key : S ρ ρ c = 0 := by
    have sF := sum_eq_zero_of_odd_about F r hF
    have sB := sum_eq_zero_of_odd_about B ρ hB
    -- the sum over all ordered pairs vanishes
    have T1 : ∑ p : G × G, F p.1 * (B p.2 + B (r - p.1 - p.2)) = 0 := by
      rw [Fintype.sum_prod_type]
      refine sum_eq_zero fun i _ => ?_
      change ∑ j, F i * (B j + B (r - i - j)) = 0
      have : ∑ j, B (r - i - j) = ∑ j, B j := Equiv.sum_comp (Equiv.subLeft (r - i)) B
      rw [← mul_sum, sum_add_distrib, this, sB, add_zero, mul_zero]
    have T2 : ∑ p : G × G, F p.2 * (B (r - p.1 - p.2) + B p.1) = 0 := by
      rw [← T1, ← Equiv.sum_comp (Equiv.prodComm G G)]
      refine sum_congr rfl fun p _ => ?_
      rw [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, sub_right_comm, add_comm]
    have T3 : ∑ p : G × G, F (r - p.1 - p.2) * (B p.1 + B p.2) = 0 := by
      let e : G × G ≃ G × G :=
        { toFun := fun p => (r - p.1 - p.2, p.1)
          invFun := fun p => (p.2, r - p.1 - p.2)
          left_inv := fun p => by
            refine Prod.ext rfl ?_
            change r - (r - p.1 - p.2) - p.1 = p.2
            abel
          right_inv := fun p => by
            refine Prod.ext ?_ rfl
            change r - p.2 - (r - p.1 - p.2) = p.1
            abel }
      rw [← T1, ← Equiv.sum_comp e fun p => F p.1 * (B p.2 + B (r - p.1 - p.2))]
      refine sum_congr rfl fun p _ => ?_
      change F (r - p.1 - p.2) * (B p.1 + B p.2)
        = F (r - p.1 - p.2) * (B p.1 + B (r - (r - p.1 - p.2) - p.1))
      rw [show r - (r - p.1 - p.2) - p.1 = p.2 by abel]
    have total : ∑ p : G × G, S p.1 p.2 (r - p.1 - p.2) = 0 := by
      simp only [hS]
      rw [sum_add_distrib, sum_add_distrib, T1, T2, T3, add_zero, add_zero]
    -- only the pairs with two arguments at the center survive
    set P : Finset (G × G) := {(ρ, ρ), (ρ, c), (c, ρ)} with hP
    have off : ∀ p ∉ P, S p.1 p.2 (r - p.1 - p.2) = 0 := by
      rintro ⟨i, j⟩ hp
      simp only [hP, mem_insert, mem_singleton, Prod.mk.injEq, not_or] at hp
      obtain ⟨h1, h2, h3⟩ := hp
      refine heq i j (r - i - j) (by abel) h1 (fun ⟨hj, hk⟩ => h3 ⟨?_, hj⟩)
        (fun ⟨hi, hk⟩ => h2 ⟨hi, ?_⟩)
      · calc i = r - j - (r - i - j) := by abel
          _ = c := by rw [hk, hj]
      · calc j = r - i - (r - i - j) := by abel
          _ = c := by rw [hk, hi]
    have on : ∀ p ∈ P, S p.1 p.2 (r - p.1 - p.2) = S ρ ρ c := by
      intro p hp
      simp only [hP, mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · rfl
      · change S ρ c (r - ρ - c) = S ρ ρ c
        rw [show r - ρ - c = ρ by rw [hc]; abel, rot ρ c ρ, swap c ρ ρ, rot ρ c ρ,
          swap c ρ ρ, ← rot ρ ρ c]
      · change S c ρ (r - c - ρ) = S ρ ρ c
        rw [show r - c - ρ = ρ by rw [hc]; abel, rot c ρ ρ]
    rw [← sum_subset (subset_univ P) fun p _ hp => off p hp, sum_congr rfl on, sum_const,
      nsmul_eq_mul] at total
    refine (mul_eq_zero.1 total).resolve_left (Nat.cast_ne_zero.2 ?_)
    exact card_ne_zero.2 ⟨(ρ, ρ), by rw [hP]; exact mem_insert_self _ _⟩
  intro i j k hijk
  change S i j k = 0
  have third : ∀ x, ρ + ρ + x = r → x = c := fun x hx => by rw [hc, ← hx]; abel
  by_cases h1 : i = ρ ∧ j = ρ
  · obtain ⟨rfl, rfl⟩ := h1
    rw [third k hijk]
    exact key
  by_cases h2 : j = ρ ∧ k = ρ
  · obtain ⟨rfl, rfl⟩ := h2
    rw [rot, third i (by rw [← hijk]; abel)]
    exact key
  by_cases h3 : i = ρ ∧ k = ρ
  · obtain ⟨rfl, rfl⟩ := h3
    rw [rot, rot, third j (by rw [← hijk]; abel)]
    exact key
  exact heq i j k hijk h1 h2 h3

end SkewExistenceAyb
