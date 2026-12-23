-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingGradient3Current.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingGradient3Current.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingGradient3Current.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingGradient2Landing

/-!
# The current equality is invariant under the half-turn

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`, equation
`ph:ordinary-baseline` ("after summing the two coarse orientations"), and `ph:current`.

The raised Jacobi--Trudi matrix of the half-turn profile is the transpose of the raised matrix of
the profile with both index lists reversed (`jtMatrix_rotate`).  Hence the raised trace
`T_Q = tr (adj A * K_Q)` is unchanged (`raisedTrace_rotate`), and the current equality `ph:current`
of a landing holds exactly when it holds at its half-turn landing (`currentEq_rotate`).  This is
the `hcurE` field of the baseline hypotheses of the half-turn landing.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing Matrix

variable {n : ℕ}

theorem jtMatrix_rotate (P : Profile n) (Q : ℤ) :
    jtMatrix P.rotate Q = ((jtMatrix P Q).transpose).submatrix Fin.rev Fin.rev := by
  ext i j
  simp only [jtMatrix, Matrix.of_apply, Matrix.submatrix_apply, Matrix.transpose_apply,
    P.xi_rotate, P.zeta_rotate]
  congr 1
  ring_nf

/-- The raised trace of the half-turn profile equals that of the profile. -/
theorem raisedTrace_rotate (P : Profile n) (Q : ℤ) :
    raisedTrace P.rotate Q = raisedTrace P Q := by
  unfold raisedTrace
  rw [jtMatrix_rotate, jtMatrix_rotate]
  have e : ∀ A : Matrix (Fin (n + 1)) (Fin (n + 1)) Lambda,
      adjugate (A.transpose.submatrix Fin.rev Fin.rev) =
        (adjugate A).transpose.submatrix Fin.rev Fin.rev := by
    intro A
    exact (Matrix.adjugate_submatrix_equiv_self Fin.revPerm A.transpose).trans
      (by rw [Matrix.adjugate_transpose]; rfl)
  rw [e]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.submatrix_apply,
    Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun j _ => Equiv.sum_comp Fin.revPerm
    (fun i => (jtMatrix P 0).adjugate j.rev i * jtMatrix P Q i j.rev)).trans ?_
  exact Equiv.sum_comp Fin.revPerm (fun j => ∑ i, (jtMatrix P 0).adjugate j i * jtMatrix P Q i j)

end SkewRibbonRecognition.Comparison

namespace SkewRibbonRecognition.Comparison

open SkewGluing

/-- The raised trace of a connected diagram is unchanged by its half-turn. -/
theorem diagramRaisedTrace_rotate {D : Diagram} (hD : IsConnectedSkew D) (Q : ℤ) :
    diagramRaisedTrace (SkewGluing.rotate D) Q = diagramRaisedTrace D Q := by
  unfold diagramRaisedTrace
  rw [cellProfile_rotate hD]
  exact raisedTrace_rotate _ Q

/-- **The current equality `ph:current` of a landing is the current equality of its half-turn
landing.** -/
theorem currentEq_rotate (L : LandingData) : CurrentEq L.rotate ↔ CurrentEq L := by
  have hQ : L.rotate.Q = L.Q := by
    unfold LandingData.Q LandingData.S
    rw [LandingData.rotate_E, SkewGluing.span_rotate]
    rfl
  unfold CurrentEq
  rw [hQ, LandingData.rotate_E, LandingData.rotate_U,
    diagramRaisedTrace_rotate (D := L.E) (L.legal.isConnectedSkew_compose L.connV),
    diagramRaisedTrace_rotate (D := L.U) (L.legal.isConnectedSkew_compose L.connV')]

end SkewRibbonRecognition.Comparison
