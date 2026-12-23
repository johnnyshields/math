/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Inverses of matrices over a subfield stay in the subfield

A square matrix over a subfield that has a right inverse over the larger field has its inverse
over the subfield, and the two agree.
-/

open scoped Matrix

namespace SkewRestorationBash

/-- A right inverse over the larger field of the image of a matrix is the image of its inverse. -/
theorem right_inverse_in_subfield {L K n : Type*} [Field L] [Field K] [Fintype n] [DecidableEq n]
    (φ : L →+* K) (S : Matrix n n L) (B : Matrix n n K) (h : S.map φ * B = 1) :
    ∃ T : Matrix n n L, S * T = 1 ∧ T * S = 1 ∧ B = T.map φ := by
  have hdet : IsUnit S.det := by
    have h1 := congrArg Matrix.det h
    rw [Matrix.det_mul, Matrix.det_one] at h1
    have hm : (S.map φ).det = φ S.det := (RingHom.map_det φ S).symm
    rw [hm] at h1
    have : φ S.det ≠ 0 := left_ne_zero_of_mul_eq_one h1
    exact isUnit_iff_ne_zero.mpr (fun h0 => this (by rw [h0, map_zero]))
  refine ⟨S⁻¹, Matrix.mul_nonsing_inv S hdet, Matrix.nonsing_inv_mul S hdet, ?_⟩
  have hl : (S⁻¹).map φ * S.map φ = 1 := by
    rw [← Matrix.map_mul, Matrix.nonsing_inv_mul S hdet, Matrix.map_one φ (map_zero φ) (map_one φ)]
  calc B = ((S⁻¹).map φ * S.map φ) * B := by rw [hl, Matrix.one_mul]
    _ = (S⁻¹).map φ := by rw [Matrix.mul_assoc, h, Matrix.mul_one]

/-- Two-sided inverses between rectangular index types force equal cardinality in characteristic
zero. -/
theorem card_eq_of_two_sided {K R C : Type*} [Field K] [CharZero K] [Fintype R] [DecidableEq R]
    [Fintype C] [DecidableEq C] (A : Matrix R C K) (B : Matrix C R K) (h1 : A * B = 1)
    (h2 : B * A = 1) : Fintype.card R = Fintype.card C := by
  have h := Matrix.trace_mul_comm A B
  rw [h1, h2, Matrix.trace_one, Matrix.trace_one] at h
  exact_mod_cast h

/-- A two-sided inverse of the image of a rectangular matrix is the image of a matrix. -/
theorem two_sided_inverse_in_subfield {L K R C : Type*} [Field L] [Field K] [CharZero K]
    [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C]
    (φ : L →+* K) (S : Matrix R C L) (B : Matrix C R K)
    (h1 : S.map φ * B = 1) (h2 : B * S.map φ = 1) :
    ∃ T : Matrix C R L, B = T.map φ := by
  obtain ⟨e⟩ : Nonempty (R ≃ C) :=
    Fintype.card_eq.mp (card_eq_of_two_sided (S.map φ) B h1 h2)
  have h : (S.submatrix id e).map φ * B.submatrix e id = 1 := by
    apply Matrix.ext
    intro i j
    have := congrArg (fun M : Matrix R R K => M i j) h1
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.map_apply, id] at this ⊢
    rw [Equiv.sum_comp e (fun c => φ (S i c) * B c j)]
    exact this
  obtain ⟨T, -, -, hT⟩ := right_inverse_in_subfield φ (S.submatrix id e) (B.submatrix e id) h
  refine ⟨T.submatrix e.symm id, ?_⟩
  apply Matrix.ext
  intro c j
  have := congrFun (congrFun hT (e.symm c)) j
  simpa using this

end SkewRestorationBash
