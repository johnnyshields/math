-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionSubBlock.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionSubBlock.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionSubBlock.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionBlockDiag
import SkewRibbonRecognition.Completion.SourceReductionJTBlocks

/-!
# A diagonal block of a sorted Jacobi--Trudi matrix is a sorted Jacobi--Trudi matrix

`shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`, "The actual source
blocks and endpoint records"): the marked part and the private part of the native matrix
`N = JT(I_M, C_M)` are the Jacobi--Trudi matrices of the marked and the private sublists.  For
order embeddings `E`, `F` of `Fin k` into `ℤ` and a predicate `p` on positions, the block of the
matrix `(h (E a - F b))` on the positions satisfying `p` (or not satisfying it) has the determinant
`jtDet h (E '' p) (F '' p)` (`det_block_eq_jtDet`, `det_blockNot_eq_jtDet`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix Finset

section subblock

variable {R : Type*} [CommRing R]

/-- A sorted sublist of an order embedding is the order embedding of the image. -/
theorem orderEmbOfFin_image {k : ℕ} (E : Fin k ↪o ℤ) (S : Finset (Fin k)) {m : ℕ}
    (hS : S.card = m) (hI : (S.image E).card = m) (i : Fin m) :
    (S.image E).orderEmbOfFin hI i = E (S.orderEmbOfFin hS i) := by
  have := Finset.orderEmbOfFin_unique hI (f := fun i : Fin m => E (S.orderEmbOfFin hS i))
    (fun i => Finset.mem_image.2 ⟨_, S.orderEmbOfFin_mem hS i, rfl⟩)
    (fun i j hij => E.strictMono ((S.orderEmbOfFin hS).strictMono hij))
  exact (congrFun this i).symm

/-- **A diagonal block is a sorted Jacobi--Trudi determinant.** -/
theorem det_sub_eq_jtDet (h : ℤ → R) {k : ℕ} (E F : Fin k ↪o ℤ) (S : Finset (Fin k))
    (M : Matrix {a // a ∈ S} {a // a ∈ S} R)
    (hM : ∀ a b, M a b = h (E a - F b)) :
    M.det = jtDet h (S.image E) (S.image F) := by
  have hI : (S.image E).card = S.card := Finset.card_image_of_injective _ E.injective
  have hF : (S.image F).card = S.card := Finset.card_image_of_injective _ F.injective
  rw [jtDet_eq h hI hF]
  unfold jtDetK
  let e : Fin S.card ≃ {a // a ∈ S} := (S.orderIsoOfFin rfl).toEquiv
  rw [← Matrix.det_submatrix_equiv_self e]
  congr 1
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.of_apply, hM, orderEmbOfFin_image E S rfl hI,
    orderEmbOfFin_image F S rfl hF]
  rfl

/-- The diagonal block on the positions satisfying `p`. -/
theorem det_block_eq_jtDet (h : ℤ → R) {k : ℕ} (E F : Fin k ↪o ℤ) (p : Fin k → Prop)
    [DecidablePred p] (M : Matrix {a // p a} {a // p a} R)
    (hM : ∀ a b, M a b = h (E a - F b)) :
    M.det = jtDet h ((univ.filter p).image E) ((univ.filter p).image F) := by
  let eq : {a // p a} ≃ {a // a ∈ univ.filter p} :=
    Equiv.subtypeEquivRight (fun a => by simp)
  rw [← Matrix.det_submatrix_equiv_self eq.symm]
  exact det_sub_eq_jtDet h E F _ _ (fun a b => by
    simp only [Matrix.submatrix_apply]; rw [hM]; rfl)

/-- The diagonal block on the positions not satisfying `p`. -/
theorem det_blockNot_eq_jtDet (h : ℤ → R) {k : ℕ} (E F : Fin k ↪o ℤ) (p : Fin k → Prop)
    [DecidablePred p] (M : Matrix {a // ¬ p a} {a // ¬ p a} R)
    (hM : ∀ a b, M a b = h (E a - F b)) :
    M.det = jtDet h ((univ.filter fun a => ¬ p a).image E)
      ((univ.filter fun a => ¬ p a).image F) := by
  let eq : {a // ¬ p a} ≃ {a // a ∈ univ.filter fun a => ¬ p a} :=
    Equiv.subtypeEquivRight (fun a => by simp)
  rw [← Matrix.det_submatrix_equiv_self eq.symm]
  exact det_sub_eq_jtDet h E F _ _ (fun a b => by
    simp only [Matrix.submatrix_apply]; rw [hM]; rfl)

end subblock

end SkewRibbonRecognition
