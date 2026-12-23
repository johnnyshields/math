-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionEndInverse.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionEndInverse.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionEndInverse.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionJTBlocks
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# The extreme blocks of the inverse of a block-triangular Jacobi--Trudi matrix

Formalizes the step of `shields-2026-skew-ribbon-recognition.tex` (`rt:principal-star`, "The
actual source blocks and endpoint records") that the native seeds `p_N`, `q_N` use only the
extreme diagonal blocks: for `N = JT(I₁ ∪ I₂, C₁ ∪ C₂)` with the entries from `I₁` to `C₂`
vanishing, the inverse is block triangular, its first diagonal block is the inverse of the first
diagonal block of `N`, and its last diagonal block is the inverse of the last one.  In the
ascending convention of this tree the first block is the lowest one.

`jtMat h I C` is the Jacobi--Trudi matrix of two sorted integer sets, indexed by `Fin k`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix Finset

variable {K : Type*} [Field K]

/-- The Jacobi--Trudi matrix `(h (b - c))` of the sorted sets `I` (rows) and `C` (columns). -/
noncomputable def jtMat (h : ℤ → K) {k : ℕ} (I C : Finset ℤ) (hI : I.card = k) (hC : C.card = k) :
    Matrix (Fin k) (Fin k) K :=
  Matrix.of fun i j => h (I.orderEmbOfFin hI i - C.orderEmbOfFin hC j)

theorem det_jtMat (h : ℤ → K) {k : ℕ} (I C : Finset ℤ) (hI : I.card = k) (hC : C.card = k) :
    (jtMat h I C hI hC).det = jtDet h I C := by
  rw [jtDet_eq h hI hC]; rfl

section separated

variable (h : ℤ → K) {I₁ I₂ C₁ C₂ : Finset ℤ}

/-- Cardinality data of a separated union. -/
theorem union_cards (hI : ∀ x ∈ I₁, ∀ y ∈ I₂, x < y) (hC : ∀ x ∈ C₁, ∀ y ∈ C₂, x < y)
    (h1 : I₁.card = C₁.card) (h2 : I₂.card = C₂.card) :
    (I₁ ∪ I₂).card = I₁.card + I₂.card ∧ (C₁ ∪ C₂).card = I₁.card + I₂.card := by
  have hdI : Disjoint I₁ I₂ := Finset.disjoint_left.2 fun x hx hx' => lt_irrefl x (hI x hx x hx')
  have hdC : Disjoint C₁ C₂ := Finset.disjoint_left.2 fun x hx hx' => lt_irrefl x (hC x hx x hx')
  exact ⟨Finset.card_union_of_disjoint hdI, by
    rw [Finset.card_union_of_disjoint hdC, ← h1, ← h2]⟩

/-- A separated union, reindexed by `Fin a ⊕ Fin b`, is the block triangular matrix with diagonal
blocks the two Jacobi--Trudi matrices. -/
theorem jtMat_union_submatrix (hI : ∀ x ∈ I₁, ∀ y ∈ I₂, x < y) (hC : ∀ x ∈ C₁, ∀ y ∈ C₂, x < y)
    (h1 : I₁.card = C₁.card) (h2 : I₂.card = C₂.card)
    (hz : ∀ x ∈ I₁, ∀ y ∈ C₂, h (x - y) = 0) :
    (jtMat h (I₁ ∪ I₂) (C₁ ∪ C₂) (union_cards hI hC h1 h2).1 (union_cards hI hC h1 h2).2).submatrix
        finSumFinEquiv finSumFinEquiv =
      fromBlocks (jtMat h I₁ C₁ rfl h1.symm) 0
        (Matrix.of fun (i : Fin I₂.card) (j : Fin I₁.card) =>
          h (I₂.orderEmbOfFin rfl i - C₁.orderEmbOfFin h1.symm j))
        (jtMat h I₂ C₂ rfl h2.symm) := by
  obtain ⟨cI, cC⟩ := union_cards hI hC h1 h2
  unfold jtMat
  rw [orderEmbOfFin_union hI rfl rfl cI, orderEmbOfFin_union hC h1.symm h2.symm cC]
  ext (i | i) (j | j)
  · simp
  · simp only [Matrix.submatrix_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      Fin.append_left, Fin.append_right, Matrix.of_apply, fromBlocks_apply₁₂, Matrix.zero_apply]
    exact hz _ (I₁.orderEmbOfFin_mem rfl i) _ (C₂.orderEmbOfFin_mem h2.symm j)
  · simp
  · simp

/-- **The extreme blocks of the inverse** (`rt:principal-star`).  For a separated union whose
two diagonal blocks are invertible, the inverse of `JT(I₁ ∪ I₂, C₁ ∪ C₂)` has first diagonal
block the inverse of `JT(I₁, C₁)`, last diagonal block the inverse of `JT(I₂, C₂)`, and zero
off-diagonal block from the first to the last index range.  Rows of the inverse are indexed by
the columns `C`, columns by the rows `I`. -/
theorem jtMat_union_inv (hI : ∀ x ∈ I₁, ∀ y ∈ I₂, x < y) (hC : ∀ x ∈ C₁, ∀ y ∈ C₂, x < y)
    (h1 : I₁.card = C₁.card) (h2 : I₂.card = C₂.card)
    (hz : ∀ x ∈ I₁, ∀ y ∈ C₂, h (x - y) = 0)
    (hA : IsUnit (jtMat h I₁ C₁ rfl h1.symm).det) (hD : IsUnit (jtMat h I₂ C₂ rfl h2.symm).det) :
    (∀ i j, (jtMat h (I₁ ∪ I₂) (C₁ ∪ C₂) (union_cards hI hC h1 h2).1
        (union_cards hI hC h1 h2).2)⁻¹ (Fin.castAdd I₂.card i) (Fin.castAdd I₂.card j) =
        (jtMat h I₁ C₁ rfl h1.symm)⁻¹ i j) ∧
    (∀ i j, (jtMat h (I₁ ∪ I₂) (C₁ ∪ C₂) (union_cards hI hC h1 h2).1
        (union_cards hI hC h1 h2).2)⁻¹ (Fin.castAdd I₂.card i) (Fin.natAdd I₁.card j) = 0) ∧
    (∀ i j, (jtMat h (I₁ ∪ I₂) (C₁ ∪ C₂) (union_cards hI hC h1 h2).1
        (union_cards hI hC h1 h2).2)⁻¹ (Fin.natAdd I₁.card i) (Fin.natAdd I₁.card j) =
        (jtMat h I₂ C₂ rfl h2.symm)⁻¹ i j) := by
  have hsub := jtMat_union_submatrix h hI hC h1 h2 hz
  have hinv := Matrix.inv_submatrix_equiv
    (jtMat h (I₁ ∪ I₂) (C₁ ∪ C₂) (union_cards hI hC h1 h2).1 (union_cards hI hC h1 h2).2)
    finSumFinEquiv finSumFinEquiv
  rw [hsub, inv_fromBlocks_zero₁₂_of_isUnit_iff _ _ _ ⟨fun _ => (isUnit_iff_isUnit_det _).2 hD,
    fun _ => (isUnit_iff_isUnit_det _).2 hA⟩] at hinv
  refine ⟨fun i j => ?_, fun i j => ?_, fun i j => ?_⟩
  · have := congrFun (congrFun hinv (Sum.inl i)) (Sum.inl j)
    simpa using this.symm
  · have := congrFun (congrFun hinv (Sum.inl i)) (Sum.inr j)
    simpa using this.symm
  · have := congrFun (congrFun hinv (Sum.inr i)) (Sum.inr j)
    simpa using this.symm

end separated

end SkewRibbonRecognition
