/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.Derivation.Basic

/-!
# Jacobi's formula for a derivation

For a derivation `D` of a commutative ring and a square matrix `A` over it,
`D (det A) = tr (adjugate A * A.map D)`.  The proof differentiates the Leibniz expansion of the
determinant column by column and uses Cramer's rule for the sum over columns.
-/

open Finset

namespace Matrix

/-- The Leibniz rule for a finite product. -/
theorem derivation_prod {R S ι : Type*} [CommSemiring R] [CommRing S] [Algebra R S]
    (D : Derivation R S S) (s : Finset ι) (f : ι → S) [DecidableEq ι] :
    D (∏ i ∈ s, f i) = ∑ i ∈ s, (∏ j ∈ s.erase i, f j) * D (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Derivation.leibniz, ih, Finset.sum_insert ha,
      Finset.erase_insert ha]
    simp only [smul_eq_mul]
    rw [Finset.mul_sum]
    have : ∀ i ∈ s, (∏ j ∈ (insert a s).erase i, f j) * D (f i) =
        f a * ((∏ j ∈ s.erase i, f j) * D (f i)) := by
      intro i hi
      have hne : a ≠ i := fun h => ha (h ▸ hi)
      rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [ha]), mul_assoc]
    rw [Finset.sum_congr rfl this]
    ring

/-- Differentiating a determinant column by column. -/
theorem derivation_det {R S n : Type*} [CommSemiring R] [CommRing S] [Algebra R S]
    [Fintype n] [DecidableEq n] (D : Derivation R S S) (A : Matrix n n S) :
    D A.det = ∑ j, (A.updateCol j (fun k => D (A k j))).det := by
  classical
  simp only [Matrix.det_apply']
  rw [map_sum]
  have h1 : ∀ σ : Equiv.Perm n, D ((Equiv.Perm.sign σ : ℤˣ) * ∏ i, A (σ i) i) =
      (Equiv.Perm.sign σ : ℤˣ) * ∑ j, (∏ i ∈ univ.erase j, A (σ i) i) * D (A (σ j) j) := by
    intro σ
    rw [Derivation.leibniz, derivation_prod]
    simp only [smul_eq_mul]
    have : D ((Equiv.Perm.sign σ : ℤˣ) : S) = 0 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [this]
    simp
  have h2 : ∀ (j : n) (σ : Equiv.Perm n),
      ∏ i, (A.updateCol j (fun k => D (A k j))) (σ i) i =
        (∏ i ∈ univ.erase j, A (σ i) i) * D (A (σ j) j) := by
    intro j σ
    rw [← Finset.mul_prod_erase univ _ (mem_univ j), mul_comm]
    congr 1
    · apply Finset.prod_congr rfl
      intro i hi
      simp [Matrix.updateCol_apply, (Finset.ne_of_mem_erase hi)]
    · simp [Matrix.updateCol_apply]
  rw [Finset.sum_congr rfl fun σ _ => h1 σ]
  simp only [Finset.mul_sum, h2]
  rw [Finset.sum_comm]

/-- Jacobi's formula: `D (det A) = tr (adjugate A * A.map D)`. -/
theorem derivation_det_eq_trace {R S n : Type*} [CommSemiring R] [CommRing S] [Algebra R S]
    [Fintype n] [DecidableEq n] (D : Derivation R S S) (A : Matrix n n S) :
    D A.det = trace (A.adjugate * A.map D) := by
  rw [derivation_det]
  simp only [trace, diag_apply, mul_apply, map_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [← cramer_apply, cramer_eq_adjugate_mulVec, mulVec, dotProduct]

/-- The logarithmic form of Jacobi's formula for an invertible determinant:
`D (det A) = det A · tr (A⁻¹ * A.map D)`. -/
theorem derivation_det_eq_det_mul_trace {R S n : Type*} [CommSemiring R] [CommRing S]
    [Algebra R S] [Fintype n] [DecidableEq n] (D : Derivation R S S) (A : Matrix n n S)
    (hA : IsUnit A.det) : D A.det = A.det * trace (A⁻¹ * A.map D) := by
  rw [derivation_det_eq_trace]
  have h : A.adjugate = A.det • A⁻¹ := by
    rw [inv_def, smul_smul, Ring.mul_inverse_cancel _ hA, one_smul]
  rw [h, smul_mul_assoc, trace_smul, smul_eq_mul]

end Matrix
