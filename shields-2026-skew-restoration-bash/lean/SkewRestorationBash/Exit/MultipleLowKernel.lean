/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleFamilySpectator

/-!
# Polynomials in the letters below `p`, and determinants of block triangular Jacobi--Trudi matrices

`lowKernel p` is the subring of the polynomial ring of the complete homogeneous letters whose
partial derivatives along every letter of index at least `p` vanish.  The letter `h_t` lies in it
when `t < p`, and a determinant all of whose entries lie in a subring lies in it.  A Jacobi--Trudi
matrix that is block triangular for a labeling of its rows and columns has determinant the product
of its diagonal blocks, so it lies in `lowKernel p` as soon as each diagonal block has all entries
`h_t` with `t < p`.
-/

open MvPolynomial

namespace SkewRestorationBash

open CornerGluing

/-- The polynomials killed by every partial derivative along a letter of index at least `p`. -/
def lowKernel (p : ℕ) : Subring Lambda where
  carrier := {x | ∀ j : ℕ+, p ≤ (j : ℕ) → pderiv j x = 0}
  mul_mem' := by
    intro a b ha hb j hj
    simp only [Set.mem_setOf_eq] at *
    rw [Derivation.leibniz, ha j hj, hb j hj]; simp
  add_mem' := by
    intro a b ha hb j hj
    simp only [Set.mem_setOf_eq] at *
    rw [map_add, ha j hj, hb j hj, add_zero]
  one_mem' := by
    intro j _
    exact (pderiv j).map_one_eq_zero
  zero_mem' := by
    intro j _
    exact map_zero _
  neg_mem' := by
    intro a ha j hj
    simp only [Set.mem_setOf_eq] at *
    rw [map_neg, ha j hj, neg_zero]

/-- A letter of index below `p` lies in `lowKernel p`; so do the zero and the unit. -/
theorem hh_mem_lowKernel {p : ℕ} {t : ℤ} (ht : t < p) : hh t ∈ lowKernel p := by
  intro j hj
  by_cases h0 : t < 0
  · rw [hh_of_neg h0]; exact map_zero _
  · by_cases h1 : t = 0
    · rw [h1, hh_zero]; exact (pderiv j).map_one_eq_zero
    · have hpos : 0 < t := lt_of_le_of_ne (not_lt.mp h0) (Ne.symm h1)
      let k : ℕ+ := ⟨t.toNat, by omega⟩
      have hk : (k : ℤ) = t := by simp [k]; omega
      have : hh t = X k := by rw [← hk]; exact hh_pnat k
      rw [this, pderiv_X_of_ne]
      intro he
      have : (j : ℤ) = t := by rw [← hk, he]
      omega

/-- A determinant all of whose entries lie in a subring lies in it. -/
theorem det_mem_subring {m : Type*} [Fintype m] [DecidableEq m] (C : Subring Lambda)
    (M : Matrix m m Lambda) (h : ∀ i j, M i j ∈ C) : M.det ∈ C := by
  rw [Matrix.det_apply]
  refine C.sum_mem fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  exact C.mul_mem (intCast_mem C _) (C.prod_mem fun i _ => h _ _)

/-- **A block triangular matrix whose diagonal blocks lie in a subring has its determinant in it.** -/
theorem det_mem_of_blockTriangular {m : Type*} [Fintype m] [DecidableEq m] {α : Type*}
    [LinearOrder α] (C : Subring Lambda) (M : Matrix m m Lambda) (b : m → α)
    (hM : M.BlockTriangular b) (hblock : ∀ i j, b i = b j → M i j ∈ C) : M.det ∈ C := by
  rw [Matrix.BlockTriangular.det hM]
  refine C.prod_mem fun a _ => ?_
  apply det_mem_subring
  intro i j
  exact hblock _ _ (i.2.trans j.2.symm)

end SkewRestorationBash
