/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CutForestTransport
import SkewRestorationBash.Exit.TerminalBlockInverse

/-!
# Restriction to the terminal diagonal block

The diagonal block of a product of block lower triangular matrices is the product of the
diagonal blocks.  A connected block `0..e` of a proper forest gives such a block structure on
its Jacobi–Trudi matrix, and `HasTerminalBlock` states the existence of the terminal component
of span `L` ending at `w`.
-/

namespace SkewRestorationBash

open Matrix SkewGluing SkewRibbonPeriod SkewRibbonPeriod.Response

/-- The diagonal block of a product, when the second factor has zero entries from the later
rows into the earlier columns, is the product of the diagonal blocks. -/
theorem diag_block_mul {ι K : Type*} [Fintype ι] [CommSemiring K] (p : ι → Prop)
    [DecidablePred p] (M N : Matrix ι ι K) (hN : ∀ i j, ¬ p i → p j → N i j = 0) :
    (M * N).toSquareBlockProp p = M.toSquareBlockProp p * N.toSquareBlockProp p := by
  classical
  ext a b
  simp only [toSquareBlockProp, Matrix.toBlock_apply, Matrix.mul_apply]
  rw [← Finset.sum_subtype (Finset.univ.filter p) (by simp) (fun k => M a.1 k * N k b.1),
    Finset.sum_filter_of_ne]
  intro k _ hne
  by_contra hk
  exact hne (by rw [hN k b.1 hk b.2, mul_zero])

/-- The terminal component: a connected block of the proper forest starting at the first row,
whose top row is `w` and whose span is `L`. -/
def HasTerminalBlock {n : ℕ} (F : ProperForest n) (w L : ℤ) : Prop :=
  ∃ s e : Fin n, (s : ℕ) = 0 ∧ IsBlock F.I F.C s e ∧ F.I s = w ∧ F.I s - F.C e + 1 = L

/-- The Jacobi–Trudi matrix of a proper forest is block lower triangular at the end of a block:
rows after the block see no column of the block. -/
theorem srcMat_block_zero {n : ℕ} (F : ProperForest n) {s e : Fin n} (hb : IsBlock F.I F.C s e)
    (i j : Fin n) (hi : ¬ (i : ℕ) ≤ e) (hj : (j : ℕ) ≤ e) :
    srcMat F.I F.C i j = 0 := by
  have h := hb.bot i j (by omega) (by omega)
  simp only [srcMat, Matrix.map_apply, jtMatrix, Matrix.of_apply]
  rw [hh_of_neg (by omega), map_zero]

end SkewRestorationBash
