-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/CellCut/BlockSplit.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/CellCut/BlockSplit.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/CellCut/BlockSplit.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.CellCut.BoardMatrix
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Splitting a board determinant at a cut

Supports the factorization of a strip remainder by connected components in
`shields-2026-skew-ribbon-period.tex`, section "Integral cuts with a cell-only proper interior"
(`app:cell-cut`, `thm:cell-cut`), the final paragraph of "Two actual strips and the connected
predecessor".

A matrix whose lower-left block vanishes has the product of its two diagonal block determinants.
For a board with beta lists `ξ, ζ`, the lower-left block vanishes at a cut `a` exactly when
`ξ_a < ζ_{a-1}`, since both lists decrease.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewJacobiNegative

/-- Block-triangular splitting of a determinant over `Fin (a + b)`. -/
theorem det_split {R : Type*} [CommRing R] {a b : ℕ} (M : Matrix (Fin (a + b)) (Fin (a + b)) R)
    (h : ∀ (i : Fin a) (j : Fin b), M (Fin.natAdd a j) (Fin.castAdd b i) = 0) :
    M.det = (M.submatrix (Fin.castAdd b) (Fin.castAdd b)).det *
      (M.submatrix (Fin.natAdd a) (Fin.natAdd a)).det := by
  have e : M.submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks (M.submatrix (Fin.castAdd b) (Fin.castAdd b))
        (M.submatrix (Fin.castAdd b) (Fin.natAdd a)) 0
        (M.submatrix (Fin.natAdd a) (Fin.natAdd a)) := by
    ext x y
    rcases x with x | x <;> rcases y with y | y <;>
      simp [Matrix.fromBlocks, h, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
  rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv M, e, Matrix.det_fromBlocks_zero₂₁]

/-- Splitting the board determinant of strictly decreasing beta lists at a cut. -/
theorem boardDet_split {a b : ℕ} (ξ ζ : Fin (a + b) → ℤ) (hξ : Antitone ξ) (hζ : Antitone ζ)
    (hcut : ∀ (i : Fin a) (j : Fin b), ξ (Fin.natAdd a j) < ζ (Fin.castAdd b i)) :
    boardDet ξ ζ =
      boardDet (fun i : Fin a => ξ (Fin.castAdd b i)) (fun i : Fin a => ζ (Fin.castAdd b i)) *
        boardDet (fun j : Fin b => ξ (Fin.natAdd a j)) (fun j : Fin b => ζ (Fin.natAdd a j)) := by
  unfold boardDet
  rw [det_split (boardMat ξ ζ)]
  · rfl
  · intro i j
    simp only [boardMat, Matrix.of_apply]
    exact complete_of_neg (by have := hcut i j; omega)

end SkewRibbonPeriod
