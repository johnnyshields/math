/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.PrivateRawForm
import SkewRestorationBash.Exit.PoleExistence
import CornerGluing.InteriorCofactor
import SkewRibbonPeriod.Aligned.FreshPrimitive

/-!
# The proper determinant is a product of connected Schur primes

The determinant of the proper Jacobi–Trudi matrix of a read is the Schur function of the interior of
its diagram (`minorDet_eq_interiorSchur`), which is the product of the Schur functions of the
connected components of that interior (`cellSchur_eq_prod`).  Each is a prime of `Λ` with a
selected coordinate.

Sorry-free; the statement is unconditional.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate

/-- **The factorization of the proper determinant.** -/
theorem properDet_factor {N : ℕ} (D : NoTailRead N) :
    ∃ (comps : Finset Diagram) (p : Diagram → Lambda),
      (properJT D).det = ∏ C ∈ comps, p C ∧ (∀ C ∈ comps, Prime (p C)) ∧
      (∀ C ∈ comps, ∃ (E : CornerGluing.Diagram) (hE : CornerGluing.IsConnectedSkew E)
        (_ : SelectedCoordinate E hE), CornerGluing.cellSchur E hE.1 = p C) ∧
      (properJT D).det ≠ 0 := by
  classical
  let P := (cellProfile D.diagram).2
  have hI : CornerGluing.IsSkew (CornerGluing.diagramInterior P.cells) :=
    CornerGluing.IsSkew.interior P.isSkew_cells
  have h1 := CornerGluing.Profile.minorDet_eq_interiorSchur (SkewRibbonPeriod.toCornerProfile P)
  have hdet : (properJT D).det =
      CornerGluing.cellSchur (CornerGluing.diagramInterior P.cells) hI := h1
  let comps := CornerGluing.edgeComponents (CornerGluing.diagramInterior P.cells)
  have hconn : ∀ C ∈ comps, CornerGluing.IsConnectedSkew C := fun C hC =>
    CornerGluing.isConnectedSkew_component hI hC
  let p : Diagram → Lambda := fun C =>
    if h : C ∈ comps then CornerGluing.cellSchur C (hconn C h).1 else 1
  have hp : ∀ C (h : C ∈ comps), p C = CornerGluing.cellSchur C (hconn C h).1 := fun C h => by
    simp [p, h]
  have hprime : ∀ C ∈ comps, Prime (p C) := fun C h => by
    rw [hp C h]
    exact (CornerGluing.irreducible_cellSchur (hconn C h)).prime
  have hprod : (properJT D).det = ∏ C ∈ comps, p C := by
    rw [hdet]
    unfold CornerGluing.cellSchur
    rw [← Finset.prod_attach comps p]
    refine Finset.prod_congr rfl fun C _ => ?_
    rw [hp C.1 C.2, CornerGluing.cellSchur_eq_connected (hconn C.1 C.2)]
  refine ⟨comps, p, hprod, hprime, fun C hC => ?_, ?_⟩
  · obtain ⟨c⟩ := exists_selectedCoordinate (hconn C hC)
    exact ⟨C, hconn C hC, c, (hp C hC).symm⟩
  · rw [hprod]
    exact Finset.prod_ne_zero_iff.2 fun C hC => (hprime C hC).ne_zero

end SkewRestorationBash
