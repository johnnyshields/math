import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Sylvester's identity for bordered minors

Mathlib carries the `2 × 2` corner case of Sylvester's determinant identity under the name
`Matrix.det_fromBlocks₁₁`, and Desnanot--Jacobi is the further specialization in which the
retained block has codimension two.  The general form borders a fixed invertible block `P` by
one row and one column at a time: the matrix of those bordered minors has determinant
`det P ^ (card m - 1)` times the determinant of the whole.

The route is the Schur complement.  A bordered minor is the determinant of a block matrix whose
lower-right corner is a single entry, so `Matrix.det_fromBlocks₁₁` evaluates it as `det P` times
one entry of `Q - C P⁻¹ B`.  The matrix of bordered minors is therefore `det P • (Q - C P⁻¹ B)`,
and its determinant follows from `Matrix.det_smul`.

This is stated over a commutative ring for an arbitrary retained block, with the leading-block
form over `Fin` as a corollary.
-/

namespace EdreiRecon

open Matrix

variable {R : Type*} [CommRing R] {p m : Type*} [Fintype p] [DecidableEq p] [Fintype m]
  [DecidableEq m]

/-- The minor obtained by bordering `P` with the `k`-th column of `B`, the `i`-th row of `C`,
and the entry `Q i k`. -/
def borderedMinor (P : Matrix p p R) (B : Matrix p m R) (C : Matrix m p R) (Q : Matrix m m R)
    (i k : m) : R :=
  (fromBlocks P (Matrix.of fun a (_ : Unit) => B a k) (Matrix.of fun (_ : Unit) b => C i b)
    (Matrix.of fun (_ : Unit) (_ : Unit) => Q i k)).det

/-- The matrix assembled from the bordered minors. -/
def borderedMinorMatrix (P : Matrix p p R) (B : Matrix p m R) (C : Matrix m p R)
    (Q : Matrix m m R) : Matrix m m R :=
  Matrix.of fun i k => borderedMinor P B C Q i k

omit [Fintype m] [DecidableEq m] in
/-- A bordered minor is `det P` times the corresponding entry of the Schur complement. -/
theorem borderedMinor_eq (P : Matrix p p R) (B : Matrix p m R) (C : Matrix m p R)
    (Q : Matrix m m R) [Invertible P] (i k : m) :
    borderedMinor P B C Q i k = P.det * (Q - C * ⅟P * B) i k := by
  have h := det_fromBlocks₁₁ P (Matrix.of fun a (_ : Unit) => B a k)
    (Matrix.of fun (_ : Unit) b => C i b) (Matrix.of fun (_ : Unit) (_ : Unit) => Q i k)
  rw [borderedMinor, h]
  congr 1
  rw [det_unique, Matrix.sub_apply, Matrix.mul_apply]
  simp [Matrix.mul_apply]

omit [Fintype m] [DecidableEq m] in
theorem borderedMinorMatrix_eq (P : Matrix p p R) (B : Matrix p m R) (C : Matrix m p R)
    (Q : Matrix m m R) [Invertible P] :
    borderedMinorMatrix P B C Q = P.det • (Q - C * ⅟P * B) := by
  ext i k
  simp only [borderedMinorMatrix, of_apply, Matrix.smul_apply, smul_eq_mul]
  exact borderedMinor_eq P B C Q i k

/-- **Sylvester's identity for bordered minors.**  The determinant of the matrix of minors
bordering an invertible block `P`, taken one row and one column at a time, is `det P` raised to
the number of borders, times the determinant of the whole matrix, divided by one factor of
`det P`.  Stated without division. -/
theorem det_borderedMinorMatrix_mul (P : Matrix p p R) (B : Matrix p m R) (C : Matrix m p R)
    (Q : Matrix m m R) [Invertible P] :
    (borderedMinorMatrix P B C Q).det * P.det
      = P.det ^ Fintype.card m * (fromBlocks P B C Q).det := by
  rw [borderedMinorMatrix_eq, det_smul, det_fromBlocks₁₁]
  ring

/-- The divided form, available once `det P` is a nonzerodivisor.  With `card m = q + 1` the
exponent is the classical `q`. -/
theorem det_borderedMinorMatrix (P : Matrix p p R) (B : Matrix p m R) (C : Matrix m p R)
    (Q : Matrix m m R) [Invertible P] {q : ℕ} (hq : Fintype.card m = q + 1) :
    (borderedMinorMatrix P B C Q).det = P.det ^ q * (fromBlocks P B C Q).det := by
  have h := det_borderedMinorMatrix_mul P B C Q
  rw [hq, pow_succ] at h
  have hunit : IsUnit P.det := Matrix.isUnit_det_of_invertible P
  refine hunit.mul_left_cancel ?_
  calc P.det * (borderedMinorMatrix P B C Q).det
      = (borderedMinorMatrix P B C Q).det * P.det := by ring
    _ = P.det ^ q * P.det * (fromBlocks P B C Q).det := h
    _ = P.det * (P.det ^ q * (fromBlocks P B C Q).det) := by ring

omit [Fintype m] [DecidableEq m] in
/-- **The minor form.**  Any square selection from the matrix of bordered minors is itself a
matrix of bordered minors, over the selected borders, so Sylvester's identity applies to it:
the determinant of the selection is `det P` raised to one less than its size, times the
determinant of the block matrix bordering `P` by exactly the selected rows and columns.  This
is the form the classical determinantal inequality consumes, where the retained block is fixed
and the borders range over subsets. -/
theorem det_submatrix_borderedMinorMatrix (P : Matrix p p R) (B : Matrix p m R)
    (C : Matrix m p R) (Q : Matrix m m R) [Invertible P] {g : Type*} [Fintype g] [DecidableEq g]
    (I K : g → m) {e : ℕ} (he : Fintype.card g = e + 1) :
    ((borderedMinorMatrix P B C Q).submatrix I K).det
      = P.det ^ e *
        (fromBlocks P (B.submatrix id K) (C.submatrix I id) (Q.submatrix I K)).det := by
  have hsub : (borderedMinorMatrix P B C Q).submatrix I K
      = borderedMinorMatrix P (B.submatrix id K) (C.submatrix I id) (Q.submatrix I K) := rfl
  rw [hsub, det_borderedMinorMatrix _ _ _ _ he]

/-- The leading-block form over `Fin`.  Bordering the leading `a x a` block of an
`(a + b) x (a + b)` matrix, one row and one column at a time, gives a `b x b` matrix of minors
whose determinant is `det P ^ (b - 1)` times `det A`. -/
theorem det_borderedMinorMatrix_fin {a b q : ℕ} (A : Matrix (Fin (a + b)) (Fin (a + b)) R)
    (hb : b = q + 1)
    [Invertible (A.submatrix finSumFinEquiv finSumFinEquiv).toBlocks₁₁] :
    (borderedMinorMatrix
        (A.submatrix finSumFinEquiv finSumFinEquiv).toBlocks₁₁
        (A.submatrix finSumFinEquiv finSumFinEquiv).toBlocks₁₂
        (A.submatrix finSumFinEquiv finSumFinEquiv).toBlocks₂₁
        (A.submatrix finSumFinEquiv finSumFinEquiv).toBlocks₂₂).det
      = (A.submatrix finSumFinEquiv finSumFinEquiv).toBlocks₁₁.det ^ q * A.det := by
  have hcard : Fintype.card (Fin b) = q + 1 := by simp [hb]
  have hdet : (A.submatrix finSumFinEquiv finSumFinEquiv).det = A.det :=
    det_submatrix_equiv_self _ _
  rw [det_borderedMinorMatrix _ _ _ _ hcard, fromBlocks_toBlocks, hdet]

end EdreiRecon
