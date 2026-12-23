/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Inverse of a block triangular polynomial matrix with constant diagonal blocks

A square matrix over a polynomial ring that is block triangular with diagonal blocks over the
coefficient field has a constant determinant.  A right inverse of its image over a larger field
is then the image of a polynomial matrix.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial

theorem polynomial_inverse_of_blockTriangular {L K R : Type*} [Field L] [Field K] [Fintype R]
    [DecidableEq R] (e : L[X] →+* K) (φ : L →+* K) (hφ : ∀ l, e (C l) = φ l)
    (M : Matrix R R L[X]) (b : R → ℕ) (hbt : M.BlockTriangular b)
    (hblock : ∀ a, ∃ M₀ : Matrix {i // b i = a} {i // b i = a} L,
      M.toSquareBlock b a = M₀.map (C : L →+* L[X]))
    (B : Matrix R R K) (h : M.map e * B = 1) :
    ∃ N : Matrix R R L[X], B = N.map e := by
  have hdet : ∃ d : L, M.det = C d := by
    rw [hbt.det]
    choose M₀ hM₀ using hblock
    refine ⟨∏ a ∈ Finset.univ.image b, (M₀ a).det, ?_⟩
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro a _
    rw [hM₀ a]
    exact (RingHom.map_det (C : L →+* L[X]) (M₀ a)).symm
  obtain ⟨d, hd⟩ := hdet
  have hd0 : d ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det h
    rw [Matrix.det_mul, Matrix.det_one] at h1
    have hm : (M.map e).det = e M.det := (RingHom.map_det e M).symm
    rw [hm, hd, hφ, h0, map_zero, zero_mul] at h1
    exact zero_ne_one h1
  let N : Matrix R R L[X] := C d⁻¹ • M.adjugate
  have hMN : M * N = 1 := by
    simp only [N, Matrix.mul_smul, Matrix.mul_adjugate, hd, smul_smul, ← map_mul,
      inv_mul_cancel₀ hd0, map_one, one_smul]
  have hNM : N * M = 1 := by
    simp only [N, Matrix.smul_mul, Matrix.adjugate_mul, hd, smul_smul, ← map_mul,
      inv_mul_cancel₀ hd0, map_one, one_smul]
  refine ⟨N, ?_⟩
  have hl : N.map e * M.map e = 1 := by
    rw [← Matrix.map_mul, hNM]
    exact Matrix.map_one e (map_zero e) (map_one e)
  calc B = (N.map e * M.map e) * B := by rw [hl, Matrix.one_mul]
    _ = N.map e := by rw [Matrix.mul_assoc, h, Matrix.mul_one]

end SkewRestorationBash
