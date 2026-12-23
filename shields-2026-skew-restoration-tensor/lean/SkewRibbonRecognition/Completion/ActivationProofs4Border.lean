-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/ActivationProofs4Border.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/ActivationProofs4Border.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/ActivationProofs4Border.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.BorderedAdjugate

/-!
# The adjugate of a one-port bordered matrix

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-activation` (`app:physical`):
the matrix of an ordinary source `E` in block order is `[[N, q], [p, h]]` with the block
triangular native matrix `N` and one port.  `adjugate_portBordered_inl_inl` and its three siblings
are the entries of its adjugate in terms of `det N`, the Schur scalar `Σ = h - p N⁻¹ q` and the two
records `u = N⁻¹ q`, `v = p N⁻¹`; the adjugate is computed without dividing by `Σ`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix

section Bordered

variable {F : Type*} [Field F] {J : Type*} [Fintype J] [DecidableEq J]

/-- The one-port bordered matrix `[[N, q], [p, h]]`. -/
def portBordered (N : Matrix J J F) (q p : J → F) (h : F) : Matrix (J ⊕ Unit) (J ⊕ Unit) F :=
  fromBlocks N (Matrix.of fun x _ => q x) (Matrix.of fun _ y => p y) (Matrix.of fun _ _ => h)

/-- The Schur scalar `Σ = h - p N⁻¹ q`. -/
noncomputable def portSigma (N : Matrix J J F) (q p : J → F) (h : F) : F :=
  h - p ⬝ᵥ (N⁻¹ *ᵥ q)

theorem adjugate_portBordered (N : Matrix J J F) (q p : J → F) (h : F) (hN : N.det ≠ 0) :
    adjugate (portBordered N q p h) =
      fromBlocks ((N.det * portSigma N q p h) • N⁻¹ + N.det • Matrix.of fun x y =>
          (N⁻¹ *ᵥ q) x * (p ᵥ* N⁻¹) y)
        (Matrix.of fun x _ => - (N.det * (N⁻¹ *ᵥ q) x))
        (Matrix.of fun _ y => - (N.det * (p ᵥ* N⁻¹) y)) (Matrix.of fun _ _ => N.det) := by
  have hU : IsUnit N.det := isUnit_iff_ne_zero.mpr hN
  have h1 := adjugate_fromBlocks_bordered N (Matrix.of fun x (_ : Unit) => q x)
    (Matrix.of fun (_ : Unit) y => p y) (Matrix.of fun (_ : Unit) (_ : Unit) => h) hU
  unfold portBordered
  rw [h1]
  have hZ : schurZ N (Matrix.of fun x (_ : Unit) => q x) (Matrix.of fun (_ : Unit) y => p y)
      (Matrix.of fun (_ : Unit) (_ : Unit) => h) = Matrix.of fun _ _ => portSigma N q p h := by
    ext a b
    simp only [schurZ, portSigma, Matrix.sub_apply, Matrix.of_apply, Matrix.mul_apply, dotProduct,
      mulVec]
    congr 1
    simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  have hdet : (Matrix.of fun (_ : Unit) (_ : Unit) => portSigma N q p h).det = portSigma N q p h := by
    simp [Matrix.det_unique]
  rw [hZ, adjugate_subsingleton, hdet]
  ext (x | x) (y | y)
  all_goals simp [borderE, borderU, borderV, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
    fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      mulVec, Matrix.add_apply, Matrix.smul_apply, mul_comm]

/-- The determinant of a one-port bordered matrix is `det N` times the Schur scalar. -/
theorem det_portBordered (N : Matrix J J F) (q p : J → F) (h : F) (hN : N.det ≠ 0) :
    (portBordered N q p h).det = N.det * portSigma N q p h := by
  unfold portBordered
  have : Invertible N := invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.mpr hN)
  have hu : ∀ x : Matrix Unit Unit F, x.det = x () () := fun x => det_unique x
  rw [det_fromBlocks₁₁, invOf_eq_nonsing_inv, hu]
  congr 1
  simp only [portSigma, Matrix.sub_apply, Matrix.of_apply, Matrix.mul_apply, dotProduct, mulVec,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  congr 1
  exact Finset.sum_comm

end Bordered

end SkewRibbonRecognition
