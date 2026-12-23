/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# The coframe synchronization of coequal children (`a25coframes:homogeneous-synchronization`)

For the actual high children `Y_0, …, Y_n` let `R_i`, `L_i` be the own coframes, polynomials of
degree below `S` with constant term one, and `P = R_Z L_Z` the source product.  Two inputs are
used: the intrinsic own-product identity `R_i L_i ≡ P (mod z^S)`, and the adjacent-link identity
`R_i L_{i+1} ≡ P (mod z^S)` (`a25coframes:adjacent-product`).  Cancelling the unit `R_i` gives
`L_{i+1} ≡ L_i`, and the degree bound makes that an equality; the intrinsic product then returns
`R_{i+1} = R_i`.  Induction gives one pair `(R, L)` for all children, and any link gives the
product identity of the theorem.

This module is that algebra.  The two product identities, the degree bounds, and the recognition
of the children as translations of one diagram from their equal coframes are inputs.
-/

open Polynomial

namespace SkewRestorationBash

variable {F : Type*} [Field F]

/-- A polynomial with constant term one cancels modulo `X ^ S` among polynomials of degree
below `S`: `a b ≡ a c (mod X ^ S)` forces `b = c`. -/
theorem cancel_unit_mod_of_degree_lt {a b c : F[X]} {S : ℕ} (ha : a.coeff 0 = 1)
    (hb : b.degree < S) (hc : c.degree < S) (h : X ^ S ∣ a * b - a * c) : b = c := by
  have hcop : IsCoprime ((X : F[X]) ^ S) a := by
    refine IsCoprime.pow_left ?_
    obtain ⟨q, hq⟩ : (X : F[X]) ∣ a - 1 := by
      rw [Polynomial.X_dvd_iff]
      simp [ha]
    exact ⟨-q, 1, by linear_combination hq⟩
  have h1 : X ^ S ∣ b - c := by
    have : a * b - a * c = (b - c) * a := by ring
    rw [this] at h
    exact hcop.dvd_of_dvd_mul_right h
  have hdeg : (b - c).degree < ((X : F[X]) ^ S).degree := by
    rw [degree_X_pow]
    exact lt_of_le_of_lt (degree_sub_le _ _) (max_lt hb hc)
  exact sub_eq_zero.mp (eq_zero_of_dvd_of_degree_lt h1 hdeg)

/-- **Synchronization of coequal children** (`a25coframes:homogeneous-synchronization`).  If the own
products and the adjacent products agree with `P` modulo `z^S`, the own coframes of all children
are the same pair `(R, L)`; and the adjacent product, known modulo `z^{S+1}`, then gives
`R L ≡ P (mod z^{S+1})`. -/
theorem homogeneous_synchronization {n S : ℕ} (R L : Fin (n + 1) → F[X]) (P : F[X])
    (hR0 : ∀ i, (R i).coeff 0 = 1) (hL0 : ∀ i, (L i).coeff 0 = 1)
    (hRd : ∀ i, (R i).degree < S) (hLd : ∀ i, (L i).degree < S)
    (hown : ∀ i, X ^ S ∣ R i * L i - P)
    (hadj : ∀ i : Fin n, X ^ S ∣ R i.castSucc * L i.succ - P)
    (hadj' : ∀ i : Fin n, X ^ (S + 1) ∣ R i.castSucc * L i.succ - P) :
    (∀ i, R i = R 0 ∧ L i = L 0) ∧ ∀ _ : Fin n, X ^ (S + 1) ∣ R 0 * L 0 - P := by
  have step : ∀ i : Fin n, L i.succ = L i.castSucc ∧ R i.succ = R i.castSucc := by
    intro i
    have hL : L i.succ = L i.castSucc := by
      refine cancel_unit_mod_of_degree_lt (hR0 i.castSucc) (hLd _) (hLd _) ?_
      have := dvd_sub (hadj i) (hown i.castSucc)
      convert this using 1
      ring
    refine ⟨hL, ?_⟩
    refine cancel_unit_mod_of_degree_lt (hL0 i.succ) (hRd _) (hRd _) ?_
    have := dvd_sub (hown i.succ) (hown i.castSucc)
    convert this using 1
    rw [hL]
    ring
  have hall : ∀ i : Fin (n + 1), R i = R 0 ∧ L i = L 0 := by
    intro i
    induction i using Fin.induction with
    | zero => exact ⟨rfl, rfl⟩
    | succ i ih => exact ⟨(step i).2.trans ih.1, (step i).1.trans ih.2⟩
  refine ⟨hall, fun i => ?_⟩
  have h1 := hadj' i
  rwa [(hall i.castSucc).1, (hall i.succ).2] at h1

end SkewRestorationBash
