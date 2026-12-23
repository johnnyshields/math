/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Completion.OrdPinBlockSolve

/-!
# Invertibility of the two diagonal blocks of a block-triangular matrix

Formalizes the determinant part of `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`: let `A`
be an invertible square matrix, `P` a set of rows and `C` a set of columns of the same size with
`A i j = 0` for `i ∉ P`, `j ∈ C`.  Then the block of the rows outside `P` against the columns outside
`C` is invertible, and so is the block of the rows `P` against the columns `C`.

For the rotated proper matrix the rows `P` are the leading `m` high rows and `C` the first `m` high
columns, with `m` the number of rows carrying a moved letter or one more; neither the threshold set of
columns nor the first `#{moved rows}` columns always works.

* `blockSplit_det_Q`, `blockSplit_det_P`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix

variable {K : Type*} [Field K] {n : ℕ}

theorem blockSplit_det_Q (A : Matrix (Fin n) (Fin n) K) (hA : A.det ≠ 0) (P C : Finset (Fin n))
    (hcard : P.card = C.card) (hz : ∀ i, i ∉ P → ∀ j ∈ C, A i j = 0) :
    (Matrix.of fun (a b : Fin Cᶜ.card) =>
      A ((((Pᶜ).equivFin.trans (finCongr (by
        rw [Finset.card_compl, Finset.card_compl, hcard]))).symm a : (Pᶜ : Finset (Fin n))) : Fin n)
        (((Cᶜ).equivFin.symm b : (Cᶜ : Finset (Fin n))) : Fin n)).det ≠ 0 :=
  block_det_ne_zero A hA _ _ (by rw [Finset.card_compl, Finset.card_compl, hcard])
    fun i hi j hj => by
      simp only [Finset.mem_compl, not_not] at hi hj
      exact hz i hi j hj

theorem blockSplit_det_P (A : Matrix (Fin n) (Fin n) K) (hA : A.det ≠ 0) (P C : Finset (Fin n))
    (hcard : C.card = P.card) (hz : ∀ i, i ∉ P → ∀ j ∈ C, A i j = 0) :
    (Matrix.of fun (a b : Fin P.card) =>
      Aᵀ (((C.equivFin.trans (finCongr hcard)).symm a : (C : Finset (Fin n))) : Fin n)
        ((P.equivFin.symm b : (P : Finset (Fin n))) : Fin n)).det ≠ 0 :=
  block_det_ne_zero Aᵀ (by rwa [Matrix.det_transpose]) _ _ hcard fun j hj i hi => by
    simp only [Matrix.transpose_apply]
    exact hz i hi j hj

end SkewRibbonRecognition
