/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/PrivateWalk1.lean (dependency closure of the cell admission)
import SkewRestorationClock.Domino.PrefixAlg
import SkewRestorationClock.Operators.Projection
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The weak condition and the block structure of a padded inverse of a lower triangular matrix

Formalizes the counting behind `shields-2026-skew-restoration-clock.tex`, `prop:private-period`
("the actual first `d` sites then fill it since their excess of occupied bits over length is
positive").  Let `M` be lower triangular (`M a b = 0` for `a < b`) and `L` a padded inverse of `M`
on the columns `C` and rows `I`.  For every position `x`:

* `weak_card`: `#{i ∈ I, i ≤ x} ≤ #{c ∈ C, c ≤ x}` (the rows `i ≤ x` of the square live in the columns
  `c ≤ x`);
* `block_zero`: if equality holds at `x`, the square is block triangular and `L c i = 0` for `c ≤ x < i`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open Matrix Finset SkewRestorationClock.Operators

variable {K : Type*} [Field K] {n : ℕ} {M L : Matrix (Fin n) (Fin n) K} {C I : Finset (Fin n)}

private theorem sum_C_eq (hlow : ∀ a b : Fin n, a < b → M a b = 0) (x : ℕ) {i : Fin n}
    (hi : (i : ℕ) ≤ x) (y : Fin n → K) :
    ∑ c ∈ C.filter (fun c : Fin n => (c : ℕ) ≤ x), M i c * y c = ∑ c ∈ C, M i c * y c := by
  refine Finset.sum_subset (Finset.filter_subset _ _) fun c hc hn => ?_
  have hcx : x < (c : ℕ) := by
    by_contra h
    exact hn (Finset.mem_filter.mpr ⟨hc, not_lt.mp h⟩)
  rw [hlow i c (by simp only [Fin.lt_def]; omega), zero_mul]

theorem weak_card (hL : IsPaddedInverse M L C I) (hlow : ∀ a b : Fin n, a < b → M a b = 0)
    (x : ℕ) :
    (I.filter fun i : Fin n => (i : ℕ) ≤ x).card ≤ (C.filter fun c : Fin n => (c : ℕ) ≤ x).card := by
  classical
  set Cx := C.filter fun c : Fin n => (c : ℕ) ≤ x with hCx
  set Ix := I.filter fun i : Fin n => (i : ℕ) ≤ x with hIx
  let Q : Matrix {i // i ∈ Ix} {c // c ∈ Cx} K := fun i c => M i c
  let R : Matrix {c // c ∈ Cx} {i // i ∈ Ix} K := fun c i => L c i
  have hQR : Q * R = 1 := by
    ext i i'
    rw [Matrix.mul_apply]
    simp only [Q, R]
    rw [Finset.sum_coe_sort Cx (fun c => M i c * L c i'),
      sum_C_eq hlow x (Finset.mem_filter.mp i.2).2 (fun c => L c i'),
      hL.right i (Finset.mem_filter.mp i.2).1 i' (Finset.mem_filter.mp i'.2).1, Matrix.one_apply]
    by_cases h : i = i'
    · subst h; simp
    · have h' : (i : Fin n) ≠ i' := fun hh => h (Subtype.ext hh)
      rw [if_neg h', if_neg h]
  have h1 : Fintype.card {i // i ∈ Ix} = (Q * R).rank := by rw [hQR, Matrix.rank_one]
  have h2 : (Q * R).rank ≤ Q.rank := Matrix.rank_mul_le_left _ _
  have h3 : Q.rank ≤ Fintype.card {c // c ∈ Cx} := Matrix.rank_le_card_width _
  simpa using h1.le.trans (h2.trans h3)

theorem block_zero (hL : IsPaddedInverse M L C I) (hlow : ∀ a b : Fin n, a < b → M a b = 0)
    (x : ℕ)
    (htight : (I.filter fun i : Fin n => (i : ℕ) ≤ x).card = (C.filter fun c : Fin n => (c : ℕ) ≤ x).card) :
    ∀ c ∈ C, (c : ℕ) ≤ x → ∀ i' ∈ I, x < (i' : ℕ) → L c i' = 0 := by
  classical
  intro c hc hcx i' hi' hxi
  have hR : ∀ i ∈ I.filter (fun i : Fin n => (i : ℕ) ≤ x), ∀ i'' ∈ I.filter (fun i : Fin n => (i : ℕ) ≤ x),
      ∑ c ∈ C.filter (fun c : Fin n => (c : ℕ) ≤ x), M i c * L c i'' = if i = i'' then 1 else 0 := by
    intro i hi i'' hi''
    rw [sum_C_eq hlow x (Finset.mem_filter.mp hi).2 (fun c => L c i''),
      hL.right i (Finset.mem_filter.mp hi).1 i'' (Finset.mem_filter.mp hi'').1]
  have sq := sq_left_of_right (C.filter fun c : Fin n => (c : ℕ) ≤ x) (I.filter fun i : Fin n => (i : ℕ) ≤ x)
    htight.symm (fun i c => M i c) (fun c i => L c i) hR
  have := sq.2 (fun c => L c i') (fun i hi => by
    rw [sum_C_eq hlow x (Finset.mem_filter.mp hi).2 (fun c => L c i'),
      hL.right i (Finset.mem_filter.mp hi).1 i' hi', if_neg]
    intro h
    have := (Finset.mem_filter.mp hi).2
    rw [h] at this
    omega) c (Finset.mem_filter.mpr ⟨hc, hcx⟩)
  exact this

end SkewRestorationClock.Domino
