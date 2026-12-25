/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# Convolution identities of finite differences

`lem:product` and its scalar version.

* `mul_eq_zero_of_sum_antidiagonal_eq_zero`: in a reduced commutative ring, a product of two
  sequences vanishing through total `T` vanishes termwise through total `T`.
* `mul_diff_eq_zero`: **`lem:product`**.

**Differs from the paper's route.**  The paper expands in characters after adjoining roots of
unity and takes the least nonzero component of each factor.  Here the identities are read in the
group algebra, which is reduced in characteristic zero.  The statement holds for every finite
abelian group, and no roots of unity are needed.
-/

namespace SkewExistenceAyb

open Finset

/-- **The scalar version of `lem:product`.**  In a reduced commutative ring, if the convolution
of `α` and `β` vanishes at every total `n ≤ T`, then `α a * β b = 0` whenever `a + b ≤ T`. -/
theorem mul_eq_zero_of_sum_antidiagonal_eq_zero {R : Type*} [CommRing R] [IsReduced R]
    {α β : ℕ → R} {T : ℕ} (h : ∀ n ≤ T, ∑ p ∈ antidiagonal n, α p.1 * β p.2 = 0)
    {a b : ℕ} (hab : a + b ≤ T) : α a * β b = 0 := by
  suffices H : ∀ n ≤ T, ∀ a b, a + b = n → α a * β b = 0 from H _ hab a b rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn a
    induction a using Nat.strong_induction_on with
    | _ a iha =>
      intro b hab
      have hsum : ∑ p ∈ antidiagonal n, α p.1 * β p.2 * (α a * β b) = α a * β b * (α a * β b) := by
        refine sum_eq_single_of_mem (a, b) (HasAntidiagonal.mem_antidiagonal.2 hab)
          fun p hp hne => ?_
        rw [HasAntidiagonal.mem_antidiagonal] at hp
        rcases lt_trichotomy p.1 a with hlt | heq | hgt
        · have h0 := iha p.1 hlt p.2 hp
          rw [h0, zero_mul]
        · exact absurd (Prod.ext heq (by simp only; omega)) hne
        · have h0 := ih (a + p.2) (by omega) (by omega) a p.2 rfl
          linear_combination α p.1 * β b * h0
      rw [← sum_mul, h n hn, zero_mul] at hsum
      exact IsReduced.eq_zero _ ⟨2, by rw [pow_two, ← hsum]⟩

/-- **`lem:product`**.  `G` is a finite abelian group, and the two cost sets are reindexed by `ℕ`
(`a`, `b` count the steps of the progression above the lowest cost).  If at every total `n ≤ T`
the sum `∑_{a+b=n} c a * (F b (y + s a) - F b y)` does not depend on `y`, then each term with
`a + b ≤ T` vanishes. -/
theorem mul_diff_eq_zero {G K : Type*} [AddCommGroup G] [Finite G] [Field K] [CharZero K]
    (c : ℕ → K) (s : ℕ → G) (F : ℕ → G → K) (T : ℕ)
    (h : ∀ n ≤ T, ∃ β, ∀ y, ∑ p ∈ antidiagonal n, c p.1 * (F p.2 (y + s p.1) - F p.2 y) = β)
    {a b : ℕ} (hab : a + b ≤ T) (y : G) : c a * (F b (y + s a) - F b y) = 0 := by
  classical
  have := Fintype.ofFinite G
  have hcard : (Nat.card G : K) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have : NeZero (Nat.card G : K) := ⟨hcard⟩
  -- a list is read in the group algebra with its argument reversed
  set Φ : (G → K) → AddMonoidAlgebra K G := fun f => ∑ x, AddMonoidAlgebra.single (-x) (f x)
    with hΦ
  set δ : G → AddMonoidAlgebra K G := fun t => AddMonoidAlgebra.single t 1 - 1 with hδ
  set N : AddMonoidAlgebra K G := ∑ g, AddMonoidAlgebra.single g 1 with hN
  have htr : ∀ t, AddMonoidAlgebra.single t (1 : K) * N = N := fun t => by
    rw [hN, mul_sum]
    simp only [AddMonoidAlgebra.single_mul_single, mul_one]
    exact Fintype.sum_equiv (Equiv.addLeft t) _ _ fun _ => rfl
  have hδN : ∀ t, δ t * N = 0 := fun t => by
    rw [hδ]
    simp only
    rw [sub_mul, htr, one_mul, sub_self]
  have hΦδ : ∀ t f, δ t * Φ f = Φ (fun x => f (x + t) - f x) := fun t f => by
    have h1 : AddMonoidAlgebra.single t (1 : K) * Φ f = Φ (fun x => f (x + t)) := by
      simp only [hΦ, mul_sum, AddMonoidAlgebra.single_mul_single, one_mul]
      refine (Fintype.sum_equiv (Equiv.addRight t) _ _ fun x => ?_).symm
      simp [Equiv.coe_addRight]
    rw [hδ]
    simp only
    rw [sub_mul, one_mul, h1]
    simp only [hΦ, AddMonoidAlgebra.single_sub, sum_sub_distrib]
  have hΦc : ∀ β : K, Φ (fun _ => β) = β • N := fun β => by
    simp only [hΦ, hN, smul_sum, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    exact Fintype.sum_equiv (Equiv.neg G) _ _ fun _ => rfl
  set e : AddMonoidAlgebra K G := 1 - (Nat.card G : K)⁻¹ • N with he
  have hNN : N * N = (Nat.card G : K) • N := by
    conv_lhs => arg 1; rw [hN]
    rw [sum_mul]
    simp only [htr, sum_const, card_univ, ← Nat.card_eq_fintype_card, Nat.cast_smul_eq_nsmul]
  have heN : e * N = 0 := by
    rw [he, sub_mul, one_mul, smul_mul_assoc, hNN, inv_smul_smul₀ hcard, sub_self]
  have hδe : ∀ t, δ t * e = δ t := fun t => by
    rw [he, mul_sub, mul_one, mul_smul_comm, hδN, smul_zero, sub_zero]
  have hprod : ∀ a b, (c a • δ (s a)) * (e * Φ (F b)) =
      Φ (fun x => c a * (F b (x + s a) - F b x)) := fun a b => by
    rw [smul_mul_assoc, ← mul_assoc, hδe, hΦδ]
    simp only [hΦ, smul_sum, AddMonoidAlgebra.smul_single, smul_eq_mul]
  have key := mul_eq_zero_of_sum_antidiagonal_eq_zero (α := fun a => c a • δ (s a))
    (β := fun b => e * Φ (F b)) (T := T) (fun n hn => by
      obtain ⟨β, hβ⟩ := h n hn
      have hsum : ∑ p ∈ antidiagonal n, (c p.1 • δ (s p.1)) * (e * Φ (F p.2)) =
          e * Φ (fun x => ∑ p ∈ antidiagonal n, c p.1 * (F p.2 (x + s p.1) - F p.2 x)) := by
        have hrw : ∀ p ∈ antidiagonal n, (c p.1 • δ (s p.1)) * (e * Φ (F p.2)) =
            e * Φ (fun x => c p.1 * (F p.2 (x + s p.1) - F p.2 x)) := fun p _ => by
          rw [smul_mul_assoc, mul_left_comm, hΦδ, ← mul_smul_comm]
          simp only [hΦ, smul_sum, AddMonoidAlgebra.smul_single, smul_eq_mul]
        rw [sum_congr rfl hrw, ← mul_sum]
        congr 1
        simp only [hΦ]
        rw [sum_comm]
        exact sum_congr rfl fun x _ =>
          (map_sum (AddMonoidAlgebra.singleAddHom (-x)) _ _).symm
      rw [hsum, funext hβ, hΦc, mul_smul_comm, heN, smul_zero]) hab
  rw [hprod] at key
  have hy := congrArg (fun z : AddMonoidAlgebra K G => z.coeff (-y)) key
  simpa [hΦ, AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
    neg_inj] using hy

end SkewExistenceAyb
