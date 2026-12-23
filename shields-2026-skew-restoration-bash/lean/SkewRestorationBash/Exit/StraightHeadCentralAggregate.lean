/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Aggregating the paired central identities

`a27central:identities` pairs each central board `B_j` with its reflection `B_{M-1-j}`:
`det B_j · det B_{M-1-j} = (det 𝒞)²` and `rk B_j + rk B_{M-1-j} = 2 rk 𝒞`.  The aggregate
statements of `a27geometry:head-budget` follow by multiplying and summing over all `M`
positions, fixing the sign by positivity, and cancelling the known boards.  The algebra is
independent of what the boards are.
-/

open Finset

namespace SkewRestorationBash

/-- Summing the paired rank identities over all `M` positions. -/
theorem central_rank_sum (M c : ℕ) (rk : ℕ → ℕ)
    (h : ∀ j < M, rk j + rk (M - 1 - j) = 2 * c) : ∑ j ∈ range M, rk j = M * c := by
  have hrefl : ∑ j ∈ range M, rk (M - 1 - j) = ∑ j ∈ range M, rk j :=
    Finset.sum_range_reflect rk M
  have hs : ∑ j ∈ range M, (rk j + rk (M - 1 - j)) = ∑ j ∈ range M, 2 * c :=
    Finset.sum_congr rfl fun j hj => h j (Finset.mem_range.mp hj)
  rw [Finset.sum_add_distrib, hrefl] at hs
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_id] at hs
  have h2 : M * (2 * c) = 2 * (M * c) := by ring
  omega

/-- The product of the paired determinant identities is a square identity. -/
theorem central_det_sq {R : Type*} [CommRing R] (M : ℕ) (d : ℕ → R) (c : R)
    (h : ∀ j < M, d j * d (M - 1 - j) = c ^ 2) :
    (∏ j ∈ range M, d j) ^ 2 = c ^ (2 * M) := by
  have hrefl : ∏ j ∈ range M, d (M - 1 - j) = ∏ j ∈ range M, d j :=
    Finset.prod_range_reflect d M
  have hs : ∏ j ∈ range M, (d j * d (M - 1 - j)) = ∏ j ∈ range M, c ^ 2 :=
    Finset.prod_congr rfl fun j hj => h j (Finset.mem_range.mp hj)
  rw [Finset.prod_mul_distrib, hrefl] at hs
  simp only [Finset.prod_const, Finset.card_range] at hs
  rw [sq, hs, ← pow_mul, mul_comm]

/-- With positive determinants the square identity fixes the sign. -/
theorem central_det_prod {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (M : ℕ) (d : ℕ → R) (c : R) (hd : ∀ j < M, 0 ≤ d j) (hc : 0 ≤ c)
    (h : ∀ j < M, d j * d (M - 1 - j) = c ^ 2) :
    ∏ j ∈ range M, d j = c ^ M := by
  have hsq := central_det_sq M d c h
  have hp : 0 ≤ ∏ j ∈ range M, d j :=
    Finset.prod_nonneg fun j hj => hd j (Finset.mem_range.mp hj)
  rw [pow_mul'] at hsq
  exact (sq_eq_sq₀ hp (pow_nonneg hc M)).mp (by rw [hsq])

/-- Cancelling the boards already known to equal the central board: the remaining boards
multiply to the remaining power. -/
theorem central_det_cancel {R : Type*} [Field R] (M : ℕ) (d : ℕ → R) (c : R) (hc : c ≠ 0)
    (S : Finset ℕ) (hS : S ⊆ range M) (hknown : ∀ j ∈ S, d j = c)
    (htot : ∏ j ∈ range M, d j = c ^ M) :
    ∏ j ∈ range M \ S, d j = c ^ (M - S.card) := by
  have hsplit := Finset.prod_sdiff hS (f := d)
  have hS' : ∏ j ∈ S, d j = c ^ S.card := by
    rw [Finset.prod_congr rfl hknown, Finset.prod_const]
  rw [hS', htot] at hsplit
  have hcard : S.card ≤ M := by simpa using Finset.card_le_card hS
  have hpow : c ^ M = c ^ (M - S.card) * c ^ S.card := by
    rw [← pow_add, Nat.sub_add_cancel hcard]
  rw [hpow] at hsplit
  exact mul_right_cancel₀ (pow_ne_zero _ hc) hsplit

/-- Cancelling known ranks in the rank sum. -/
theorem central_rank_cancel (M c : ℕ) (rk : ℕ → ℕ) (S : Finset ℕ) (hS : S ⊆ range M)
    (hknown : ∀ j ∈ S, rk j = c) (htot : ∑ j ∈ range M, rk j = M * c) :
    ∑ j ∈ range M \ S, rk j = (M - S.card) * c := by
  have hsplit := Finset.sum_sdiff hS (f := rk)
  have hS' : ∑ j ∈ S, rk j = S.card * c := by
    rw [Finset.sum_congr rfl hknown, Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
  have hcard : S.card ≤ M := by simpa using Finset.card_le_card hS
  rw [hS', htot] at hsplit
  have : M * c = (M - S.card) * c + S.card * c := by
    rw [← add_mul, Nat.sub_add_cancel hcard]
  omega
