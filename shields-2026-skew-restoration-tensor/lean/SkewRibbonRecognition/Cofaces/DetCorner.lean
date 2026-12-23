-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/DetCorner.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/DetCorner.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/DetCorner.lean (dependency closure of the cell admission)
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The determinant is affine in a single corner entry

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:stationary-packet` ("the signed proper
corner is the actual coefficient of the top letter, so the complete whole determinant is
`κ [HG]_M`"): the top coarse letter `R_M` occurs once in the Jacobi-Trudi matrix, at the corner
`(0, last)`.  Adding `t` at one entry adds `(-1)^{i₀+j₀} t` times the complementary minor to the
determinant.

* `det_add_single`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix

variable {R : Type*} [CommRing R] {n : ℕ}

/-- **Laplace expansion at one entry.** -/
theorem det_add_single (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (t : R) (i₀ j₀ : Fin (n + 1)) :
    (A + Matrix.of fun i j => if i = i₀ ∧ j = j₀ then t else 0).det
      = A.det + (-1) ^ (i₀.val + j₀.val) * t * (A.submatrix i₀.succAbove j₀.succAbove).det := by
  classical
  rw [det_succ_row _ i₀, det_succ_row A i₀]
  have hminor : ∀ j : Fin (n + 1),
      ((A + Matrix.of fun i j => if i = i₀ ∧ j = j₀ then t else 0).submatrix
        i₀.succAbove j.succAbove) = A.submatrix i₀.succAbove j.succAbove := fun j => by
    ext a b
    simp [Matrix.submatrix_apply, Fin.succAbove_ne]
  simp only [hminor, Matrix.add_apply, Matrix.of_apply, true_and]
  have : ∀ j : Fin (n + 1),
      (-1) ^ (i₀.val + j.val) * (A i₀ j + if j = j₀ then t else 0) *
        (A.submatrix i₀.succAbove j.succAbove).det =
      (-1) ^ (i₀.val + j.val) * A i₀ j * (A.submatrix i₀.succAbove j.succAbove).det +
        (if j = j₀ then (-1) ^ (i₀.val + j₀.val) * t *
          (A.submatrix i₀.succAbove j₀.succAbove).det else 0) := fun j => by
    by_cases h : j = j₀
    · subst h; simp [mul_add, add_mul]
    · simp [h]
  rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_ite_eq' Finset.univ j₀]
  simp

end SkewRibbonRecognition
