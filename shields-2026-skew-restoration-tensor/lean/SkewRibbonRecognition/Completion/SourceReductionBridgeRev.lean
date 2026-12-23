-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionBridgeRev.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionBridgeRev.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionBridgeRev.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionJTBlocks
import SkewRibbonRecognition.Comparison.Currents

/-!
# Ascending against descending Jacobi--Trudi matrices, and the matrix of a profile

The paper writes its native lists in decreasing order, the tree in increasing order, and the tree's
profile matrix `jtMatrix P 0` lists `ξ` (strictly decreasing) in the descending order.  Reversing
the rows and the columns together is conjugation by `Fin.revPerm`: it leaves the determinant
unchanged (`jtDetK_rev`, `jtDet_rev`).  The matrix of a profile is the descending matrix of its
beta sets (`jtMatrix_eq_jtMatDesc`), so `P.schur = jtDet hh (image ξ) (image ζ)`
(`profile_schur_eq_jtDet`) and every keyed adjugate entry is an entry of the adjugate of the
sorted matrix up to the order reversal.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix Finset SkewGluing

variable {R : Type*} [CommRing R]

/-- The Jacobi--Trudi matrix of two sets listed in decreasing order, as the paper writes it. -/
noncomputable def jtMatDesc (h : ℤ → R) {k : ℕ} (I C : Finset ℤ) (hI : I.card = k)
    (hC : C.card = k) : Matrix (Fin k) (Fin k) R :=
  Matrix.of fun i j => h (I.orderEmbOfFin hI (Fin.rev i) - C.orderEmbOfFin hC (Fin.rev j))

omit [CommRing R] in
/-- The descending matrix is the ascending one conjugated by the order-reversing permutation. -/
theorem jtMatDesc_eq_submatrix (h : ℤ → R) {k : ℕ} (I C : Finset ℤ) (hI : I.card = k)
    (hC : C.card = k) :
    jtMatDesc h I C hI hC =
      (Matrix.of fun i j : Fin k => h (I.orderEmbOfFin hI i - C.orderEmbOfFin hC j)).submatrix
        Fin.rev Fin.rev := rfl

/-- Reversing rows and columns together leaves the determinant unchanged. -/
theorem jtDetK_rev (h : ℤ → R) {k : ℕ} (I C : Finset ℤ) (hI : I.card = k) (hC : C.card = k) :
    (jtMatDesc h I C hI hC).det = jtDetK h k I C hI hC := by
  rw [jtMatDesc_eq_submatrix]
  exact Matrix.det_submatrix_equiv_self Fin.revPerm _

/-- **`jtDet_rev`.**  The descending determinant of two finite integer sets equals the ascending
one. -/
theorem jtDet_rev (h : ℤ → R) (I C : Finset ℤ) (hc : I.card = C.card) :
    (jtMatDesc h I C rfl hc.symm).det = jtDet h I C := by
  rw [jtDetK_rev, jtDet_eq h rfl hc.symm]

/-- The sorted list of the image of a strictly decreasing list is that list reversed. -/
theorem orderEmbOfFin_image_strictAnti {k : ℕ} {f : Fin k → ℤ} (hf : StrictAnti f)
    (hc : (Finset.univ.image f).card = k) (i : Fin k) :
    (Finset.univ.image f).orderEmbOfFin hc i = f (Fin.rev i) := by
  have hmono : StrictMono (fun i => f (Fin.rev i)) := fun a b hab =>
    hf (Fin.rev_lt_rev.mpr hab)
  have := Finset.orderEmbOfFin_unique hc (f := fun i => f (Fin.rev i))
    (fun x => Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩) hmono
  exact (congrFun this i).symm

omit [CommRing R] in
/-- The matrix `(h (ξ i - ζ j))` of two strictly decreasing lists is the descending matrix of their
value sets. -/
theorem matrix_eq_jtMatDesc (h : ℤ → R) {k : ℕ} {ξ ζ : Fin k → ℤ} (hξ : StrictAnti ξ)
    (hζ : StrictAnti ζ) (hcξ : (Finset.univ.image ξ).card = k)
    (hcζ : (Finset.univ.image ζ).card = k) :
    (Matrix.of fun i j : Fin k => h (ξ i - ζ j)) =
      jtMatDesc h (Finset.univ.image ξ) (Finset.univ.image ζ) hcξ hcζ := by
  refine Matrix.ext fun i j => ?_
  simp only [jtMatDesc, Matrix.of_apply, orderEmbOfFin_image_strictAnti hξ hcξ,
    orderEmbOfFin_image_strictAnti hζ hcζ, Fin.rev_rev]

/-- The matrix `jtMatrix P 0` of a profile is the descending Jacobi--Trudi matrix of the sets
`{ξ_i}`, `{ζ_j}`. -/
theorem jtMatrix_eq_jtMatDesc {n : ℕ} (P : Profile n)
    (hcξ : (Finset.univ.image P.xi).card = n + 1) (hcζ : (Finset.univ.image P.zeta).card = n + 1) :
    Comparison.jtMatrix P 0 =
      jtMatDesc hh (Finset.univ.image P.xi) (Finset.univ.image P.zeta) hcξ hcζ := by
  refine Matrix.ext fun i j => ?_
  have := congrFun (congrFun
    (matrix_eq_jtMatDesc hh P.xi_strictAnti P.zeta_strictAnti hcξ hcζ) i) j
  simpa [Comparison.jtMatrix] using this

/-- The Schur function of a profile is the Jacobi--Trudi determinant of its beta sets. -/
theorem profile_schur_eq_jtDet {n : ℕ} (P : Profile n) :
    P.schur = jtDet hh (Finset.univ.image P.xi) (Finset.univ.image P.zeta) := by
  have hcξ : (Finset.univ.image P.xi).card = n + 1 := by
    rw [Finset.card_image_of_injective _ P.xi_strictAnti.injective]; simp
  have hcζ : (Finset.univ.image P.zeta).card = n + 1 := by
    rw [Finset.card_image_of_injective _ P.zeta_strictAnti.injective]; simp
  rw [← Comparison.det_jtMatrix_zero, jtMatrix_eq_jtMatDesc P hcξ hcζ,
    jtDet_eq hh hcξ hcζ, ← jtDetK_rev]

end SkewRibbonRecognition
