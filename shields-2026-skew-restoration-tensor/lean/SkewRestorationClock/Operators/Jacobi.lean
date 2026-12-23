/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Jacobi.lean (proper square)
import SkewRestorationClock.Operators.Variation
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# The derivative of a determinant

Formalizes `shields-2026-skew-restoration-clock.tex`, «The two readings of the Jacobi--Trudi
determinant» (`sec:clock`, `lem:paired`, the identity `tr (M_{z^i} P) = ∂_{z^i} log d`).

Jacobi's formula for a derivation `D` of a commutative ring: `D (det S) = tr (adj S · D S)`
(`derivation_det`), hence `D (det S) = det S · tr (S⁻¹ D S)` for invertible `S`
(`derivation_det_of_leftInverse`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix Finset

section Product

variable {R : Type*} [CommRing R] (D : Derivation ℤ R R)

/-- The product rule for a finite product. -/
theorem derivation_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → R) :
    D (∏ i ∈ s, f i) = ∑ i ∈ s, (∏ j ∈ s.erase i, f j) * D (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [Derivation.map_one_eq_zero]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ih,
      Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne : a ≠ i := fun h => ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h)),
      mul_assoc]

end Product

section Det

variable {R : Type*} [CommRing R] (D : Derivation ℤ R R) {n : Type*} [Fintype n] [DecidableEq n]

/-- The derivative of a determinant is the sum of the determinants with one column
differentiated. -/
theorem derivation_det (S : Matrix n n R) :
    D (S.det) = ∑ j, (S.updateCol j fun i => D (S i j)).det := by
  simp only [Matrix.det_apply, map_sum]
  have h1 : ∀ σ : Equiv.Perm n, D (Equiv.Perm.sign σ • ∏ i, S (σ i) i) =
      Equiv.Perm.sign σ • ∑ j, (∏ k ∈ Finset.univ.erase j, S (σ k) k) * D (S (σ j) j) := by
    intro σ
    rw [Units.smul_def, map_zsmul, derivation_prod, ← Units.smul_def]
  have h2 : ∀ (j : n) (σ : Equiv.Perm n),
      ∏ i, (S.updateCol j fun i => D (S i j)) (σ i) i =
        (∏ k ∈ Finset.univ.erase j, S (σ k) k) * D (S (σ j) j) := by
    intro j σ
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
    congr 1
    · refine Finset.prod_congr rfl fun k hk => ?_
      rw [Matrix.updateCol_ne (Finset.ne_of_mem_erase hk)]
    · simp
  simp only [h1, h2]
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]

/-- **Jacobi's formula**: `D (det S) = tr (adj S · D S)`. -/
theorem derivation_det_eq_trace (S : Matrix n n R) :
    D (S.det) = Matrix.trace (S.adjugate * matD D S) := by
  rw [derivation_det]
  simp only [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Matrix.mulVec, dotProduct, matD_apply]

/-- For a square matrix with left inverse `L`: `D (det S) = det S · tr (L · D S)`. -/
theorem derivation_det_of_leftInverse {S L : Matrix n n R} (h : L * S = 1) :
    D (S.det) = S.det * Matrix.trace (L * matD D S) := by
  have h' : S * L = 1 := mul_eq_one_comm.mp h
  have hadj : S.adjugate = S.det • L := by
    calc S.adjugate = S.adjugate * (S * L) := by rw [h', Matrix.mul_one]
      _ = (S.adjugate * S) * L := by rw [Matrix.mul_assoc]
      _ = S.det • L := by rw [Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
  rw [derivation_det_eq_trace, hadj, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

end Det

end SkewRestorationClock.Operators
