/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/Adjoint.lean (neutral strip)
import SkewRestorationClock.Operators.Projection

/-!
# The adjoint of a padded inverse for a monomial pairing

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two-copy comparisons and prime pitch»
(`sec:domino`, the last paragraph of the proof of `lem:period-sum`): under the pairing `[z^w] x y`
the head pairs by reversal and the private region by `t` times reversal, that is, the Gram matrix
of the pairing on the phases is monomial, `G_{i, σ i} = u_i` with `σ` a permutation (`i ↦ w - i`
mod `p`) and `u_i` units (powers of `t`).

For such a pairing the adjoint of a matrix `X` is `X† = G⁻¹ Xᵀ G`, with entries
`X†_{a b} = u_{σ⁻¹ b} u_{σ⁻¹ a}⁻¹ X_{σ⁻¹ b, σ⁻¹ a}` (`dag`).  It is an anti-automorphism
(`dag_mul`, `dag_one`).  If `M† = M` (multiplication is self-adjoint) and `L` is a padded inverse of
`M` for the selections `(C, I)`, then `L†` is a padded inverse of `M` for the swapped reflected
selections `(σ I, σ C)` (`isPaddedInverse_dag`).

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewRestorationClock.Operators Finset Matrix

variable {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]

/-- The adjoint `G⁻¹ Xᵀ G` for the monomial Gram matrix `G_{i, σ i} = u_i`. -/
def dag (σ : Equiv.Perm n) (u : n → Rˣ) (X : Matrix n n R) : Matrix n n R :=
  Matrix.of fun a b => (u (σ.symm b) : R) * ((u (σ.symm a))⁻¹ : Rˣ) * X (σ.symm b) (σ.symm a)

variable (σ : Equiv.Perm n) (u : n → Rˣ)

omit [DecidableEq n] in
theorem dag_mul (X Y : Matrix n n R) : dag σ u (X * Y) = dag σ u Y * dag σ u X := by
  ext a b
  simp only [dag, Matrix.of_apply, Matrix.mul_apply]
  rw [← Equiv.sum_comp σ.symm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : (u (σ.symm k) : R) * ((u (σ.symm k))⁻¹ : Rˣ) = 1 := by
    rw [← Units.val_mul]; simp
  generalize σ.symm k = j at h1 ⊢
  linear_combination (-((u (σ.symm b) : R) * ((u (σ.symm a))⁻¹ : Rˣ) *
    (X (σ.symm b) j * Y j (σ.symm a)))) * h1

omit [Fintype n] in
theorem dag_one : dag σ u (1 : Matrix n n R) = 1 := by
  ext a b
  simp only [dag, Matrix.of_apply, Matrix.one_apply]
  by_cases h : a = b
  · subst h
    simp [← Units.val_mul]
  · have : σ.symm b ≠ σ.symm a := fun e => h (σ.symm.injective e).symm
    simp [this, h]

omit [Fintype n] [DecidableEq n] in
theorem dag_apply (X : Matrix n n R) (a b : n) :
    dag σ u X a b = (u (σ.symm b) : R) * ((u (σ.symm a))⁻¹ : Rˣ) * X (σ.symm b) (σ.symm a) := rfl

omit [Fintype n] [DecidableEq n] in
theorem dag_apply_diag_ratio (a : n) :
    (u (σ.symm a) : R) * ((u (σ.symm a))⁻¹ : Rˣ) = 1 := by
  rw [← Units.val_mul]; simp

variable {σ u}

/-- **The adjoint of a padded inverse is a padded inverse for the reflected, swapped
selections.**  If multiplication is self-adjoint (`M† = M`) and `L` is a padded inverse of `M` for
the selections `(C, I)`, then `L†` is a padded inverse of `M` for `(σ I, σ C)`. -/
theorem isPaddedInverse_dag {M L : Matrix n n R} {C I : Finset n} (hM : dag σ u M = M)
    (hL : IsPaddedInverse M L C I) :
    IsPaddedInverse M (dag σ u L) (I.map σ.toEmbedding) (C.map σ.toEmbedding) where
  row_eq_zero c hc i := by
    rw [Finset.mem_map_equiv] at hc
    rw [dag_apply, hL.col_eq_zero _ _ hc, mul_zero]
  col_eq_zero c i hi := by
    rw [Finset.mem_map_equiv] at hi
    rw [dag_apply, hL.row_eq_zero _ hi, mul_zero]
  left c hc c' hc' := by
    rw [Finset.mem_map_equiv] at hc hc'
    have hsum : ∑ i ∈ C.map σ.toEmbedding, dag σ u L c i * M i c' =
        (dag σ u L * M) c c' := by
      rw [Matrix.mul_apply]
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
      rw [Finset.mem_map_equiv] at hi
      rw [dag_apply, hL.row_eq_zero _ hi, mul_zero, zero_mul]
    rw [hsum]
    have h1 : dag σ u L * M = dag σ u (M * L) := by
      rw [dag_mul, hM]
    rw [h1, dag_apply, hL.mul_apply_right]
    rw [hL.right _ hc' _ hc]
    by_cases h : c = c'
    · subst h; simp
    · have : σ.symm c' ≠ σ.symm c := fun e => h (σ.symm.injective e).symm
      simp [this, h]
  right i hi i' hi' := by
    rw [Finset.mem_map_equiv] at hi hi'
    have hsum : ∑ c ∈ I.map σ.toEmbedding, M i c * dag σ u L c i' = (M * dag σ u L) i i' := by
      rw [Matrix.mul_apply]
      refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc => ?_
      rw [Finset.mem_map_equiv] at hc
      rw [dag_apply, hL.col_eq_zero _ _ hc, mul_zero, mul_zero]
    rw [hsum]
    have h1 : M * dag σ u L = dag σ u (L * M) := by
      rw [dag_mul, hM]
    rw [h1, dag_apply, hL.mul_apply_left]
    rw [hL.left _ hi' _ hi]
    by_cases h : i = i'
    · subst h; simp
    · have : σ.symm i' ≠ σ.symm i := fun e => h (σ.symm.injective e).symm
      simp [this, h]

end SkewRestorationClock.Domino
