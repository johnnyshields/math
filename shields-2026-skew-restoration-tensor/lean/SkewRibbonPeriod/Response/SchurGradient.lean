-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Response/SchurGradient.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Response/SchurGradient.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Response/SchurGradient.lean (dependency closure of the cell admission)
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Matrix.Mul

/-!
# The full gradient of a Schur complement

Formalizes `shields-2026-skew-ribbon-period.tex`, section "The complete scalar and its second
channel" (`sec:response`, subsection "The whole source gradient"), the display following
`eq:schur-complement`.

For a derivation `D` and an invertible matrix `M`, the Schur complement `h - w M⁻¹ b` has
derivative `D h - (D w) M⁻¹ b - w M⁻¹ (D b) + w M⁻¹ (D M) M⁻¹ b`; the last term is the
inverse-motion term.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open Matrix

variable {R S : Type*} [CommSemiring R] [CommRing S] [Algebra R S] {n : ℕ}

theorem derivation_dotProduct (D : Derivation R S S) (u v : Fin n → S) :
    D (u ⬝ᵥ v) = (fun i => D (u i)) ⬝ᵥ v + u ⬝ᵥ (fun i => D (v i)) := by
  simp only [dotProduct, map_sum, Derivation.leibniz, smul_eq_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem derivation_mulVec (D : Derivation R S S) (M : Matrix (Fin n) (Fin n) S) (v : Fin n → S) :
    (fun i => D ((M *ᵥ v) i)) = (M.map fun x => D x) *ᵥ v + M *ᵥ (fun i => D (v i)) := by
  funext i
  simp only [mulVec, Pi.add_apply]
  rw [derivation_dotProduct]
  rfl

theorem derivation_matrix_mul (D : Derivation R S S) (M N : Matrix (Fin n) (Fin n) S) :
    (M * N).map (fun x => D x)
      = (M.map fun x => D x) * N + M * (N.map fun x => D x) := by
  ext i k
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum, Derivation.leibniz,
    smul_eq_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem derivation_inv (D : Derivation R S S) (M : Matrix (Fin n) (Fin n) S)
    (hM : IsUnit M.det) :
    (M⁻¹).map (fun x => D x) = -(M⁻¹ * ((M.map fun x => D x) * M⁻¹)) := by
  have h1 : (1 : Matrix (Fin n) (Fin n) S).map (fun x => D x) = 0 := by
    ext i j
    by_cases h : i = j <;> simp [h]
  have h2 := derivation_matrix_mul D M M⁻¹
  rw [Matrix.mul_nonsing_inv M hM, h1] at h2
  have h3 : M⁻¹ * ((M.map fun x => D x) * M⁻¹ + M * (M⁻¹.map fun x => D x)) = 0 := by
    rw [← h2, Matrix.mul_zero]
  rw [Matrix.mul_add, ← Matrix.mul_assoc M⁻¹ M, Matrix.nonsing_inv_mul M hM, Matrix.one_mul] at h3
  exact eq_neg_of_add_eq_zero_right h3

/-- The full gradient of the Schur complement `h - w M⁻¹ b`, with the inverse-motion term. -/
theorem derivation_schur_complement (D : Derivation R S S) (M : Matrix (Fin n) (Fin n) S)
    (hM : IsUnit M.det) (w b : Fin n → S) (h : S) :
    D (h - w ⬝ᵥ (M⁻¹ *ᵥ b))
      = D h - (fun i => D (w i)) ⬝ᵥ (M⁻¹ *ᵥ b) - w ⬝ᵥ (M⁻¹ *ᵥ (fun i => D (b i)))
        + w ⬝ᵥ (M⁻¹ *ᵥ ((M.map fun x => D x) *ᵥ (M⁻¹ *ᵥ b))) := by
  rw [map_sub, derivation_dotProduct, derivation_mulVec, derivation_inv D M hM,
    dotProduct_add, Matrix.neg_mulVec, dotProduct_neg, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, Matrix.mul_assoc]
  ring

end SkewRibbonPeriod.Response
