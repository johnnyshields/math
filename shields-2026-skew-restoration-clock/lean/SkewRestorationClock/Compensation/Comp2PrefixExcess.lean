/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Operators.Projection
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Prefix positivity of the union walk

A rank argument on a finite prefix.  Let `L` be a padded inverse of a lower triangular `M` on
`(C, I)`.  Rows of `M[I, C]` are independent, and a row `k < n` of a lower triangular matrix vanishes
in the columns `≥ n`; hence the number of selected output rows below `n` does not exceed the number of
selected input columns below `n` (`rows_le_cols_prefix`).

`prefix_excess_pos` turns this into the positivity of the prefix sums of the union walk: for masks
`A, B` modulo `d` with `0 ∈ A ∩ B`, selected inputs inside the residues `A` and every non-masked
output row selected, `n + 1 ≤ #{j < n : j mod d ∈ A} + #{j < n : j mod d ∈ B}` for `1 ≤ n ≤ m + 1`.
Together with the `d`-periodicity of the masks this is the positivity of all prefixes of the walk with
steps `a_j + b_j - 1`.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open Matrix SkewRestorationClock.Operators

section Prefix

variable {K : Type*} [Field K] {m : ℕ}

/-- **Selected rows below `n` are at most the selected columns below `n`.** -/
theorem rows_le_cols_prefix {M L : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
    {C I : Finset (Fin (m + 1))} (hL : IsPaddedInverse M L C I)
    (hM : ∀ i j : Fin (m + 1), i < j → M i j = 0) (R : Finset (Fin (m + 1))) (hR : R ⊆ I)
    (n : ℕ) (hRn : ∀ k ∈ R, (k : ℕ) < n) :
    R.card ≤ (C.filter fun c : Fin (m + 1) => (c : ℕ) < n).card := by
  classical
  let T : (↥R → K) →ₗ[K] (↥(C.filter fun c : Fin (m + 1) => (c : ℕ) < n) → K) :=
    { toFun := fun a c => ∑ k : ↥R, a k * M k c
      map_add' := fun a b => by funext c; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r a => by funext c; simp [Finset.mul_sum, mul_assoc] }
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    have hall : ∀ c ∈ C, ∑ k : ↥R, a k * M k c = 0 := by
      intro c hc
      by_cases hcn : (c : ℕ) < n
      · exact congrFun ha ⟨c, Finset.mem_filter.mpr ⟨hc, hcn⟩⟩
      · refine Finset.sum_eq_zero fun k _ => ?_
        have hlt : k.1 < c := by
          have := hRn k.1 k.2
          exact Fin.lt_def.mpr (by omega)
        rw [hM _ _ hlt, mul_zero]
    funext i
    show a i = 0
    have h1 : a i = ∑ k : ↥R, a k * ∑ c ∈ C, M k c * L c i := by
      rw [Finset.sum_eq_single i]
      · rw [hL.right i (hR i.2) i (hR i.2)]; simp
      · intro k _ hki
        rw [hL.right k (hR k.2) i (hR i.2), if_neg (fun h => hki (Subtype.ext h)), mul_zero]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [h1]
    have : ∀ k : ↥R, a k * ∑ c ∈ C, M k c * L c i = ∑ c ∈ C, (a k * M k c) * L c i := fun k => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
    simp only [this]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun c hc => ?_
    rw [← Finset.sum_mul, hall c hc, zero_mul]
  have := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Fintype.card_coe,
    Fintype.card_coe] at this
  exact this

/-- **Prefix positivity of the union walk.**  If `0 ∈ A ∩ B` (the seat), the selected columns lie in
the residues `A`, and every row outside the residues `B` is selected, then for `1 ≤ n ≤ m + 1`:
`n + 1 ≤ #{j < n : j mod d ∈ A} + #{j < n : j mod d ∈ B}`. -/
theorem prefix_excess_pos {M L : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {C I : Finset (Fin (m + 1))}
    (hL : IsPaddedInverse M L C I) (hM : ∀ i j : Fin (m + 1), i < j → M i j = 0)
    (h0C : (0 : Fin (m + 1)) ∉ C) {d : ℕ} (A B : Finset ℕ) (h0A : 0 ∈ A) (h0B : 0 ∈ B)
    (hCA : ∀ c ∈ C, (c : ℕ) % d ∈ A)
    (hIB : ∀ k : Fin (m + 1), k ≠ 0 → (k : ℕ) % d ∉ B → k ∈ I)
    (n : ℕ) (hn : n ≤ m + 1) (hn1 : 1 ≤ n) :
    n + 1 ≤ ((Finset.range n).filter fun j => j % d ∈ A).card +
      ((Finset.range n).filter fun j => j % d ∈ B).card := by
  classical
  set R : Finset (Fin (m + 1)) :=
    Finset.univ.filter fun k => (k : ℕ) < n ∧ (k : ℕ) % d ∉ B with hR
  have hRI : R ⊆ I := by
    intro k hk
    simp only [hR, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    refine hIB k ?_ hk.2
    intro h0
    apply hk.2
    rw [h0]; simpa using h0B
  have h1 := rows_le_cols_prefix hL hM R hRI n (fun k hk => by
    simp only [hR, Finset.mem_filter, Finset.mem_univ, true_and] at hk; exact hk.1)
  have hRimg : R.image (fun k : Fin (m + 1) => (k : ℕ)) =
      (Finset.range n).filter fun j => j % d ∉ B := by
    ext j
    simp only [Finset.mem_image, hR, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨k, ⟨h1, h2⟩, rfl⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨j, by omega⟩, ⟨h1, h2⟩, rfl⟩
  have hRcard : R.card = ((Finset.range n).filter fun j => j % d ∉ B).card := by
    rw [← hRimg, Finset.card_image_of_injective _ Fin.val_injective]
  have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.range n) (fun j => j % d ∈ B)
  rw [Finset.card_range] at hsplit
  -- columns below n inject into the residues A, with the seat 0 in addition
  have hcols : (C.filter fun c : Fin (m + 1) => (c : ℕ) < n).card + 1 ≤
      ((Finset.range n).filter fun j => j % d ∈ A).card := by
    have hsub : insert 0 ((C.filter fun c : Fin (m + 1) => (c : ℕ) < n).image
        (fun c : Fin (m + 1) => (c : ℕ))) ⊆ (Finset.range n).filter fun j => j % d ∈ A := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hj ⊢
      rcases hj with rfl | ⟨c, ⟨hc, hcn⟩, rfl⟩
      · exact ⟨by omega, by simpa using h0A⟩
      · exact ⟨hcn, hCA c hc⟩
    have h0n : (0 : ℕ) ∉ (C.filter fun c : Fin (m + 1) => (c : ℕ) < n).image
        (fun c : Fin (m + 1) => (c : ℕ)) := by
      simp only [Finset.mem_image, Finset.mem_filter]
      rintro ⟨c, ⟨hc, _⟩, h0⟩
      exact h0C (by have : c = 0 := Fin.ext (by simpa using h0); rw [← this]; exact hc)
    have := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem h0n, Finset.card_image_of_injective _ Fin.val_injective] at this
    exact this
  omega

end Prefix

end SkewRestorationClock.Compensation
