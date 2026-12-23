-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/BorderedAdjugate.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/BorderedAdjugate.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/BorderedAdjugate.lean (dependency closure of the cell admission)
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# The adjugate of a bordered block matrix

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:full-adjugate`: for
`M = [[N, Q0], [P, H]]` with `det N` a unit and `Z = H - P N⁻¹ Q0`,
`adj M = det N * det Z * E_N + det N * U0 * adj Z * V0`, where `U0 = (-N⁻¹ Q0, I)ᵀ`,
`V0 = (-P N⁻¹, I)` and `E_N = diag (N⁻¹, 0)`.  The identity holds over every commutative ring,
including when `det Z` is a zero divisor: the proof factors `M = L * D * R` and applies
adjugate multiplicativity, with the adjugate of a block diagonal matrix computed entrywise.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix

variable {m n R : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [CommRing R]

theorem det_updateRow_zero' (M : Matrix m m R) (j : m) : (M.updateRow j 0).det = 0 := by
  have := det_updateRow_smul M j (0 : R) (0 : m → R)
  simpa using this

/-- The adjugate of a block diagonal matrix. -/
theorem adjugate_fromBlocks_diag (A : Matrix m m R) (D : Matrix n n R) :
    adjugate (fromBlocks A 0 0 D) = fromBlocks (D.det • adjugate A) 0 0 (A.det • adjugate D) := by
  ext (i | i) (j | j)
  · rw [adjugate_apply]
    have : (fromBlocks A 0 0 D).updateRow (Sum.inl j) (Pi.single (Sum.inl i) 1)
        = fromBlocks (A.updateRow j (Pi.single i 1)) 0 0 D := by
      ext (a | a) (b | b) <;>
        simp [Matrix.updateRow_apply, Pi.single_apply]
    rw [this, det_fromBlocks_zero₂₁, ← adjugate_apply]; simp [mul_comm]
  · rw [adjugate_apply]
    have : (fromBlocks A 0 0 D).updateRow (Sum.inr j) (Pi.single (Sum.inl i) 1)
        = fromBlocks A 0
            (Matrix.of fun (a : n) (b : m) => if a = j then (Pi.single i 1 : m → R) b else 0)
            (D.updateRow j 0) := by
      ext (a | a) (b | b) <;>
        simp [Matrix.updateRow_apply, Pi.single_apply]
    rw [this, det_fromBlocks_zero₁₂, det_updateRow_zero']; simp
  · rw [adjugate_apply]
    have : (fromBlocks A 0 0 D).updateRow (Sum.inl j) (Pi.single (Sum.inr i) 1)
        = fromBlocks (A.updateRow j 0)
            (Matrix.of fun (a : m) (b : n) => if a = j then (Pi.single i 1 : n → R) b else 0) 0 D := by
      ext (a | a) (b | b) <;>
        simp [Matrix.updateRow_apply, Pi.single_apply]
    rw [this, det_fromBlocks_zero₂₁, det_updateRow_zero']; simp
  · rw [adjugate_apply]
    have : (fromBlocks A 0 0 D).updateRow (Sum.inr j) (Pi.single (Sum.inr i) 1)
        = fromBlocks A 0 0 (D.updateRow j (Pi.single i 1)) := by
      ext (a | a) (b | b) <;>
        simp [Matrix.updateRow_apply, Pi.single_apply]
    rw [this, det_fromBlocks_zero₂₁, ← adjugate_apply]; simp

/-- The adjugate of a unit upper block-triangular matrix is its inverse. -/
theorem adjugate_fromBlocks_upper (X : Matrix m n R) :
    adjugate (fromBlocks (1 : Matrix m m R) X 0 (1 : Matrix n n R)) = fromBlocks 1 (-X) 0 1 := by
  have h1 : fromBlocks (1 : Matrix m m R) X 0 (1 : Matrix n n R) * fromBlocks 1 (-X) 0 1 = 1 := by
    simp [fromBlocks_multiply]
  have hd : (fromBlocks (1 : Matrix m m R) X 0 (1 : Matrix n n R)).det = 1 := by
    simp
  calc _ = adjugate (fromBlocks (1 : Matrix m m R) X 0 (1 : Matrix n n R)) *
        (fromBlocks (1 : Matrix m m R) X 0 (1 : Matrix n n R) * fromBlocks 1 (-X) 0 1) := by
        rw [h1, mul_one]
    _ = _ := by rw [← mul_assoc, adjugate_mul, hd]; simp

/-- The adjugate of a unit lower block-triangular matrix is its inverse. -/
theorem adjugate_fromBlocks_lower (X : Matrix n m R) :
    adjugate (fromBlocks (1 : Matrix m m R) 0 X (1 : Matrix n n R)) = fromBlocks 1 0 (-X) 1 := by
  have h1 : fromBlocks (1 : Matrix m m R) 0 X (1 : Matrix n n R) * fromBlocks 1 0 (-X) 1 = 1 := by
    simp [fromBlocks_multiply]
  have hd : (fromBlocks (1 : Matrix m m R) 0 X (1 : Matrix n n R)).det = 1 := by
    simp
  calc _ = adjugate (fromBlocks (1 : Matrix m m R) 0 X (1 : Matrix n n R)) *
        (fromBlocks (1 : Matrix m m R) 0 X (1 : Matrix n n R) * fromBlocks 1 0 (-X) 1) := by
        rw [h1, mul_one]
    _ = _ := by rw [← mul_assoc, adjugate_mul, hd]; simp

/-- The column border `U0 = (-N⁻¹ Q0, I)ᵀ`. -/
noncomputable def borderU (N : Matrix m m R) (Q0 : Matrix m n R) : Matrix (m ⊕ n) n R :=
  fromRows (-(N⁻¹ * Q0)) 1

/-- The row border `V0 = (-P N⁻¹, I)`. -/
noncomputable def borderV (N : Matrix m m R) (P : Matrix n m R) : Matrix n (m ⊕ n) R :=
  fromCols (-(P * N⁻¹)) 1

/-- The native inverse `E_N = diag (N⁻¹, 0)`. -/
noncomputable def borderE (N : Matrix m m R) (n : Type*) [Fintype n] [DecidableEq n] :
    Matrix (m ⊕ n) (m ⊕ n) R :=
  fromBlocks N⁻¹ 0 0 0

/-- The Schur complement `Z = H - P N⁻¹ Q0`. -/
noncomputable def schurZ (N : Matrix m m R) (Q0 : Matrix m n R) (P : Matrix n m R) (H : Matrix n n R) :
    Matrix n n R := H - P * N⁻¹ * Q0

/-- `rt:full-adjugate`: the adjugate of the bordered matrix `[[N, Q0], [P, H]]` with `det N` a
unit, in terms of the Schur complement `Z = H - P N⁻¹ Q0`.  No cancellation of `det Z` is used. -/
theorem adjugate_fromBlocks_bordered (N : Matrix m m R) (Q0 : Matrix m n R) (P : Matrix n m R)
    (H : Matrix n n R) (hN : IsUnit N.det) :
    adjugate (fromBlocks N Q0 P H) =
      (N.det * (schurZ N Q0 P H).det) • borderE N n +
        N.det • (borderU N Q0 * adjugate (schurZ N Q0 P H) * borderV N P) := by
  unfold borderE borderU borderV schurZ
  set Z := H - P * N⁻¹ * Q0 with hZ
  have hNi : N⁻¹ * N = 1 := nonsing_inv_mul N hN
  have hNi' : N * N⁻¹ = 1 := mul_nonsing_inv N hN
  have hfac : fromBlocks N Q0 P H =
      fromBlocks (1 : Matrix m m R) 0 (P * N⁻¹) 1 * fromBlocks N 0 0 Z *
        fromBlocks (1 : Matrix m m R) (N⁻¹ * Q0) 0 1 := by
    simp only [fromBlocks_multiply, hZ]
    simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
    simp [← Matrix.mul_assoc, hNi', hNi]
  have hadjN : adjugate N = N.det • N⁻¹ := by
    calc adjugate N = N⁻¹ * (N * adjugate N) := by rw [← Matrix.mul_assoc, hNi, one_mul]
      _ = _ := by rw [mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
  rw [hfac, adjugate_mul_distrib, adjugate_mul_distrib, adjugate_fromBlocks_diag,
    adjugate_fromBlocks_upper, adjugate_fromBlocks_lower, hadjN]
  rw [Matrix.mul_assoc _ (adjugate Z), Matrix.mul_fromCols, fromRows_mul_fromCols]
  simp only [fromBlocks_multiply, fromBlocks_smul, fromBlocks_add]
  simp [smul_smul, mul_comm]

end SkewRibbonRecognition
