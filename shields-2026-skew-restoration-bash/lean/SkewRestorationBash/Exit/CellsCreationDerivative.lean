/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsThreeBandStatement
import SkewRestorationBash.InverseDerivative

/-!
# The derivative of the creation column

The creation column `g = e₀ + P H e₀` of an embedded negative inverse `P` of a board of `H` has
derivative `∂ g = P (∂ H) g` in any derivation `∂` with `∂ P = P (∂ H) P` and `∂ e₀ = 0`: the
constant `e₀` and the term `P (∂ H) e₀` combine into `P (∂ H) g`.  This is the moving
connection of `a18local`: the derivative of the initial coframe is the single-derivative block
applied to `g`.
-/

open scoped Matrix

namespace SkewRestorationBash

variable {R K : Type*} [CommSemiring R] [CommRing K] [Algebra R K] {ι : Type*} [Fintype ι]

/-- Leibniz rule for a matrix acting on a vector. -/
theorem derivative_mulVec (d : Derivation R K K) (A : Matrix ι ι K) (v : ι → K) (x : ι) :
    d ((A *ᵥ v) x) = (matrixDerivative d A *ᵥ v) x + (A *ᵥ fun y => d (v y)) x := by
  simp only [Matrix.mulVec, dotProduct, map_sum, Derivation.leibniz, smul_eq_mul,
    matrixDerivative, Matrix.map_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

/-- The derivative of the creation column is the single-derivative sandwich applied to it. -/
theorem creationColumn_derivative [DecidableEq ι] (d : Derivation R K K) (P H : Matrix ι ι K)
    (e₀ : ι → K) (hP : matrixDerivative d P = P * matrixDerivative d H * P)
    (he : ∀ x, d (e₀ x) = 0) (x : ι) :
    d (creationColumn P H e₀ x) =
      ((P * matrixDerivative d H) *ᵥ creationColumn P H e₀) x := by
  unfold creationColumn
  rw [Pi.add_apply, map_add, he, zero_add, derivative_mulVec]
  have h1 : (fun y => d ((H *ᵥ e₀) y)) = matrixDerivative d H *ᵥ e₀ := by
    funext y
    rw [derivative_mulVec]
    have : (H *ᵥ fun z => d (e₀ z)) = 0 := by
      have hz : (fun z => d (e₀ z)) = 0 := funext he
      rw [hz]; simp
    simp [this]
  rw [h1, hP]
  simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mul_assoc, Pi.add_apply]
  exact add_comm _ _

end SkewRestorationBash
