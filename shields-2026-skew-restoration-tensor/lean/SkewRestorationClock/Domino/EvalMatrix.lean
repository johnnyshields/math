/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/EvalMatrix.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Domino.ExpAlgebra

/-!
# Evaluation of determinants, adjugates and inverses

Formalizes `shields-2026-skew-restoration-clock.tex`, «Collective generation on the pitch cycle»
(`sec:shifts`, `lem:order-two`): "All feasible sorted minors are nonzero there", in the form needed
to evaluate the entries of a padded inverse.

If every entry of a square matrix `N` over `LambdaField` evaluates (`Evaluates`) to the
corresponding entry of a rational matrix `Nq`, then `det N` evaluates to `det Nq`
(`Evaluates.det`), the adjugate entrywise to that of `Nq` (`Evaluates.adjugate`), and, if
`det Nq ≠ 0`, every entry of a right inverse of `N` evaluates (`Evaluates.inverse_entry`).

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Operators

variable {k : ℕ}

/-- A matrix of evaluable entries comes from a matrix over the localization. -/
theorem exists_lift_matrix {N : Matrix (Fin k) (Fin k) LambdaField}
    {Nq : Matrix (Fin k) (Fin k) ℚ} (h : ∀ u v, Evaluates (N u v) (Nq u v)) :
    ∃ Y : Matrix (Fin k) (Fin k) ExpLoc,
      Y.map expLocToField = N ∧ Y.map evalExpLoc = Nq := by
  choose y hy using h
  refine ⟨Matrix.of y, ?_, ?_⟩
  · ext u v; exact (hy u v).1
  · ext u v; exact (hy u v).2

theorem Evaluates.det {N : Matrix (Fin k) (Fin k) LambdaField} {Nq : Matrix (Fin k) (Fin k) ℚ}
    (h : ∀ u v, Evaluates (N u v) (Nq u v)) : Evaluates N.det Nq.det := by
  obtain ⟨Y, rfl, rfl⟩ := exists_lift_matrix h
  refine ⟨Y.det, ?_, ?_⟩
  · exact (RingHom.map_det expLocToField Y)
  · exact (RingHom.map_det evalExpLoc Y)

theorem Evaluates.adjugate {N : Matrix (Fin k) (Fin k) LambdaField} {Nq : Matrix (Fin k) (Fin k) ℚ}
    (h : ∀ u v, Evaluates (N u v) (Nq u v)) (u v : Fin k) :
    Evaluates (N.adjugate u v) (Nq.adjugate u v) := by
  obtain ⟨Y, rfl, rfl⟩ := exists_lift_matrix h
  refine ⟨Y.adjugate u v, ?_, ?_⟩
  · have := congrFun (congrFun (RingHom.map_adjugate expLocToField Y) u) v
    simpa [RingHom.mapMatrix_apply] using this
  · have := congrFun (congrFun (RingHom.map_adjugate evalExpLoc Y) u) v
    simpa [RingHom.mapMatrix_apply] using this

/-- Entries of a right inverse of an evaluable matrix with nonzero evaluated determinant. -/
theorem Evaluates.inverse_entry {N Lm : Matrix (Fin k) (Fin k) LambdaField}
    {Nq : Matrix (Fin k) (Fin k) ℚ} (h : ∀ u v, Evaluates (N u v) (Nq u v))
    (hdet : Nq.det ≠ 0) (hNL : N * Lm = 1) (u v : Fin k) :
    Evaluates (Lm u v) ((Nq.det)⁻¹ * Nq.adjugate u v) := by
  have hinv : Lm = N⁻¹ := (Matrix.inv_eq_right_inv hNL).symm
  have : Lm u v = (N.det)⁻¹ * N.adjugate u v := by
    rw [hinv, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  rw [this]
  exact (Evaluates.det h |>.inv hdet).mul (Evaluates.adjugate h u v)

end SkewRestorationClock.Domino
