import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Fin.Rev

/-!
# Reversal invariance behind exact exterior Edrei duality

Formalizes `shields-2026-edrei-spectral-classification.tex`, §4
«Exact exterior Edrei duality» (`sec:duality`) — the structural symmetry the duality
identities `eq:D-duality` and `eq:P-duality` rest on.

The staircase determinant `𝒟_{n,k}` is built from a Toeplitz matrix whose entries
depend only on `k + j - i`.  Its duality partner is obtained by reversing the index
order in both rows and columns.  What is proved here is that this reversal leaves the
determinant unchanged, over any commutative ring: `det_rev_rev`.  Reindexing by *any*
permutation applied to both rows and columns is determinant-preserving, and the
Edrei-duality reversal is the special case `Fin.revPerm`.

What is NOT proved here is the duality identity itself, which additionally needs the
symbol-level involution `D ↦ D^∨` and the pencil's coefficient combinatorics.  Both are
proved elsewhere in the development: the involution in `Symbol` (`SESymbol.dual`,
`dual_dual`), and `eq:D-duality` / `eq:P-duality` in `EdreiDuality`
(`det_staircase_dual`, `det_staircase_P_duality`, `pPoly_duality`).

Sorry-free.
-/

namespace EdreiClass

variable {R : Type*} [CommRing R]

/-- The Edrei-duality reversal `i ↦ k - 1 - i`, applied to both rows and columns,
leaves a determinant unchanged.  This is the index symmetry that makes the two
staircase determinants of `eq:D-duality` comparable at all.  Reindexing by *any*
permutation on both sides is determinant-preserving, which is `Matrix.det_reindex_self`. -/
theorem det_rev_rev {k : ℕ} (A : Matrix (Fin k) (Fin k) R) :
    (Matrix.reindex (Fin.revPerm : Fin k ≃ Fin k) Fin.revPerm A).det = A.det :=
  Matrix.det_reindex_self _ A

/-- A Toeplitz matrix in the paper's staircase convention: the `(i, j)` entry depends
only on `k + j - i`, read off a two-sided coefficient sequence `c : ℤ → R`. -/
def toeplitz (c : ℤ → R) (k n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => c ((k : ℤ) + (j.val : ℤ) - (i.val : ℤ))

omit [CommRing R] in
/-- Reversing both indices of a staircase Toeplitz matrix transposes it: the reversal
sends `k + j - i` to `k + (n-1-j) - (n-1-i) = k + i - j`.  Together with
`Matrix.det_transpose` this is the elementary half of the duality. -/
theorem toeplitz_rev_eq_transpose (c : ℤ → R) (k n : ℕ) :
    Matrix.reindex (Fin.revPerm : Fin n ≃ Fin n) Fin.revPerm (toeplitz c k n)
      = Matrix.transpose (toeplitz c k n) := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.transpose_apply,
    toeplitz, Matrix.of_apply, Fin.revPerm_symm, Fin.revPerm_apply, Fin.val_rev]
  congr 1
  omega

/-- Consequence: a staircase Toeplitz determinant equals that of its transpose by the
reversal, so the two orientations of `eq:D-duality` agree. -/
theorem toeplitz_det_transpose (c : ℤ → R) (k n : ℕ) :
    (Matrix.transpose (toeplitz c k n)).det = (toeplitz c k n).det := by
  rw [← toeplitz_rev_eq_transpose, det_rev_rev]

end EdreiClass
