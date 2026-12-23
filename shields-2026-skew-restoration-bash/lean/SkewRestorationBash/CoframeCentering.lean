/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.BilinearMap

/-!
# Centering weighted coframe identities

The two quadratic cancellations in `a24cap:native-power` use the same bilinear
identity. It applies to the raw contraction and to the sum of the shifted
contraction and the moving-gauge commutator. No averaging denominator is needed.
-/

namespace SkewRestorationBash

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup N]
  [Module R M] [Module R N]

/-- When the weighted first moment is zero, translating the arguments of a
bilinear square by the same vector contributes only the constant term.
This is the quadratic cancellation in `a24cap:positive-shift-defects`. -/
theorem sum_bilinear_diagonal_of_centered (B : M →ₗ[R] M →ₗ[R] N)
    (s : Finset ι) (w : ι → R) (q : M) (r : ι → M)
    (hcenter : ∑ i ∈ s, w i • r i = 0) :
    (∑ i ∈ s, w i • B (q + r i) (q + r i)) =
      (∑ i ∈ s, w i) • B q q + ∑ i ∈ s, w i • B (r i) (r i) := by
  have hleft : (∑ i ∈ s, w i • B (r i) q) = 0 := by
    calc
      _ = B (∑ i ∈ s, w i • r i) q := by rw [B.map_sum₂]; simp only [B.map_smul₂]
      _ = 0 := by rw [hcenter, B.map_zero₂]
  have hright : (∑ i ∈ s, w i • B q (r i)) = 0 := by
    calc
      _ = B q (∑ i ∈ s, w i • r i) := by
        rw [map_sum]
        simp only [map_smul]
      _ = 0 := by rw [hcenter, map_zero]
  have hexpand (i : ι) : B (q + r i) (q + r i) =
      (B q q + B q (r i)) + (B (r i) q + B (r i) (r i)) := by
    rw [B.map_add₂, (B q).map_add, (B (r i)).map_add]
  simp only [hexpand, smul_add, Finset.sum_add_distrib, hleft, hright,
    add_zero, zero_add, Finset.sum_smul]

open scoped Matrix in
/-- An annihilated column with unit coefficient at the one unseen coordinate
recovers that column from the vanishing of all the other columns. This is the
column-zero step in `a24cap:native-power`; no derivative at the unit is needed. -/
theorem matrix_eq_zero_of_mulVec_and_basis_columns {K I J : Type*} [Semiring K]
    [Fintype J] [DecidableEq J] (A : Matrix I J K) (h : J → K) (j₀ : J)
    (hunit : h j₀ = 1) (hA : A *ᵥ h = 0)
    (hcols : ∀ j ≠ j₀, A *ᵥ Pi.single j 1 = 0) : A = 0 := by
  have hcol (j : J) (hj : j ≠ j₀) (i : I) : A i j = 0 := by
    simpa only [Matrix.mulVec_single_one, Matrix.col, Matrix.transpose_apply, Pi.zero_apply] using
      congrFun (hcols j hj) i
  ext i j
  rw [Matrix.zero_apply]
  by_cases hj : j = j₀
  · subst j
    have hi := congrFun hA i
    change (∑ k, A i k * h k) = 0 at hi
    rwa [Finset.sum_eq_single j₀ (fun k _ hk => by rw [hcol k hk i, zero_mul])
      (fun hmem => False.elim (hmem (Finset.mem_univ _))), hunit, mul_one] at hi
  · exact hcol j hj i

end SkewRestorationBash
