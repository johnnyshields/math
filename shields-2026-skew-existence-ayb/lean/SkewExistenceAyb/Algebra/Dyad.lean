/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# The rank-two test

`eq:dyad`: a skew array `Z`, known on the visible indices `i + j ≤ N` and vanishing below the
total `u + w`, has a completion of rank at most two if and only if the three-term identity holds.
-/

namespace SkewExistenceAyb

open Matrix

variable {K : Type*} [Field K] {n : ℕ}

/-- **`eq:dyad`.**  `(u, w)`, `u < w`, is a nonzero pair on the first total `u + w ≤ N`.  A
missing factor on the right is read as zero. -/
theorem exists_completion_rank_le_two_iff (Z : Matrix (Fin n) (Fin n) K) (N : ℕ) (u w : Fin n)
    (hskew : ∀ i j, Z j i = -Z i j) (hdiag : ∀ i, Z i i = 0)
    (hlow : ∀ i j : Fin n, (i : ℕ) + j < u + w → Z i j = 0) (huw : u < w)
    (hN : (u : ℕ) + w ≤ N) (hz : Z u w ≠ 0) :
    (∃ W : Matrix (Fin n) (Fin n) K, (∀ i j : Fin n, (i : ℕ) + j ≤ N → W i j = Z i j) ∧
        W.rank ≤ 2) ↔
      ∀ i j : Fin n, (i : ℕ) + j ≤ N →
        Z u w * Z i j =
          (if (i : ℕ) + u ≤ N then Z i u else 0) * (if (j : ℕ) + w ≤ N then Z j w else 0)
            - (if (i : ℕ) + w ≤ N then Z i w else 0) *
              (if (j : ℕ) + u ≤ N then Z j u else 0) := by
  have huw' : (u : ℕ) < w := huw
  set V : Fin n → Fin n → K := fun a b => if (a : ℕ) + b ≤ N then Z a b else 0 with hV
  change _ ↔ ∀ i j : Fin n, (i : ℕ) + j ≤ N → Z u w * Z i j = V i u * V j w - V i w * V j u
  constructor
  · rintro ⟨W, hW, hr⟩ i j hij
    have v : ∀ a b : Fin n, (a : ℕ) + b ≤ N → V a b = Z a b := fun a b h => ite_eq_left h
    have v0 : ∀ a b : Fin n, ¬(a : ℕ) + b ≤ N → V a b = 0 := fun a b h => ite_eq_right h
    have huu : W u u = 0 := by rw [hW u u (by omega), hdiag]
    have huwW : W u w = Z u w := hW u w hN
    have hwu : W w u = -Z u w := by rw [hW w u (by omega), hskew]
    -- a three by three minor vanishes
    have hdet : (W.submatrix (![u, w, i] : Fin 3 → Fin n) (![u, w, j] : Fin 3 → Fin n)).det = 0 := by
      by_contra h
      have h1 := rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h))
      have h2 := rank_submatrix_le W (![u, w, i] : Fin 3 → Fin n) (![u, w, j] : Fin 3 → Fin n)
      rw [h1, Fintype.card_fin] at h2
      omega
    rw [det_fin_three] at hdet
    simp only [submatrix_apply, cons_val_zero, cons_val_one, cons_val, hW i j hij, huu, huwW,
      hwu] at hdet
    have t1 : W i u * W w j = -(V i u * V j w) := by
      by_cases h1 : (i : ℕ) + u ≤ N
      swap
      · rw [hW w j (by omega), hlow w j (by omega), v0 i u h1, mul_zero, zero_mul, neg_zero]
      by_cases h2 : (j : ℕ) + w ≤ N
      swap
      · rw [hW i u h1, hlow i u (by omega), v0 j w h2, zero_mul, mul_zero, neg_zero]
      rw [hW i u h1, hW w j (by omega), v i u h1, v j w h2, hskew j w, mul_neg]
    have t2 : W i w * W u j = -(V i w * V j u) := by
      by_cases h1 : (i : ℕ) + w ≤ N
      swap
      · rw [hW u j (by omega), hlow u j (by omega), v0 i w h1, mul_zero, zero_mul, neg_zero]
      by_cases h2 : (j : ℕ) + u ≤ N
      swap
      · rw [hW i w h1, hlow i w (by omega), v0 j u h2, zero_mul, mul_zero, neg_zero]
      rw [hW i w h1, hW u j (by omega), v i w h1, v j u h2, hskew j u, mul_neg]
    have t3 : W w w * (W i u * W u j) = 0 := by
      by_cases h : (w : ℕ) + w ≤ N
      · rw [hW w w h, hdiag, zero_mul]
      rcases (show (i : ℕ) < w ∨ (j : ℕ) < w by omega) with h1 | h1
      · rw [hW i u (by omega), hlow i u (by omega), zero_mul, mul_zero]
      · rw [hW u j (by omega), hlow u j (by omega), mul_zero, mul_zero]
    have h : Z u w * (Z u w * Z i j - (V i u * V j w - V i w * V j u)) = 0 := by
      linear_combination hdet - Z u w * t1 + Z u w * t2 + t3
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left hz)
  · intro h
    refine ⟨(Z u w)⁻¹ • (vecMulVec (fun i => V i u) (fun j => V j w)
      + vecMulVec (fun i => V i w) (fun j => -V j u)), fun i j hij => ?_, ?_⟩
    · rw [Matrix.smul_apply, Matrix.add_apply, vecMulVec_apply, vecMulVec_apply, smul_eq_mul,
        mul_neg, ← sub_eq_add_neg, ← h i j hij, inv_mul_cancel_left₀ hz]
    · rw [rank_smul_of_mem_nonZeroDivisors _
        (mem_nonZeroDivisors_of_ne_zero (inv_ne_zero hz))]
      have key : ∀ A B : Matrix (Fin n) (Fin n) K, (A + B).rank ≤ A.rank + B.rank := by
        intro A B
        unfold Matrix.rank
        have : LinearMap.range (A + B).mulVecLin ≤
            LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
          rintro _ ⟨x, rfl⟩
          rw [mulVecLin_apply, add_mulVec]
          exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
        exact (Submodule.finrank_mono this).trans
          (Submodule.finrank_add_le_finrank_add_finrank _ _)
      refine (key _ _).trans ?_
      exact Nat.add_le_add (rank_vecMulVec_le _ _) (rank_vecMulVec_le _ _)

end SkewExistenceAyb
