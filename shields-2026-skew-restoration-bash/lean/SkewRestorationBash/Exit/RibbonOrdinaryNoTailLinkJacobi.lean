/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryNoTailBordered

/-!
# The inverse of a minor of an indexed matrix

For mutually inverse matrices \(A, D\) indexed by one type, a row \(t\) and a column \(b\), and a
nonzero corner \(D_{b t}\), the minor of \(A\) with row \(t\) and column \(b\) deleted has
inverse \(D_{ji}-D_{bt}^{-1}D_{jt}D_{bi}\) on the remaining indices.  This is the form needed
for the live window, where the deleted row and the deleted column sit at different positions.
-/

open scoped Matrix

namespace SkewRestorationBash

section Minor

variable {s : Type*} [Fintype s] [DecidableEq s] {K : Type*} [Field K]

/-- The index type with one point split off. -/
def splitEquiv (x : s) : {i // i ≠ x} ⊕ Unit ≃ s where
  toFun := Sum.elim Subtype.val (fun _ => x)
  invFun i := if h : i = x then Sum.inr () else Sum.inl ⟨i, h⟩
  left_inv := by
    rintro (⟨i, hi⟩ | ⟨⟩)
    · simp [hi]
    · simp
  right_inv := by
    intro i
    by_cases h : i = x <;> simp [h]

/-- The inverse of the minor with row `top` and column `bot` deleted. -/
def minorInverse (D : Matrix s s K) (top bot : s) :
    Matrix {i // i ≠ bot} {i // i ≠ top} K :=
  Matrix.of fun j i => D j i - (D bot top)⁻¹ * (D j top * D bot i)

/-- The minor itself. -/
def minorOf (A : Matrix s s K) (top bot : s) : Matrix {i // i ≠ top} {i // i ≠ bot} K :=
  Matrix.of fun i j => A i j

/-- The minor inverse is a two-sided inverse of the minor. -/
theorem minorOf_mul_minorInverse (A D : Matrix s s K) (hAD : A * D = 1) (hDA : D * A = 1)
    (top bot : s) (hc : D bot top ≠ 0) :
    minorOf A top bot * minorInverse D top bot = 1 ∧
      minorInverse D top bot * minorOf A top bot = 1 := by
  have h1 : (A.submatrix (splitEquiv top) (splitEquiv bot)) *
      (D.submatrix (splitEquiv bot) (splitEquiv top)) = 1 := by
    rw [Matrix.submatrix_mul_equiv, hAD, Matrix.submatrix_one_equiv]
  have h2 : (D.submatrix (splitEquiv bot) (splitEquiv top)) *
      (A.submatrix (splitEquiv top) (splitEquiv bot)) = 1 := by
    rw [Matrix.submatrix_mul_equiv, hDA, Matrix.submatrix_one_equiv]
  have hx : (D.submatrix (splitEquiv bot) (splitEquiv top)) (Sum.inr ()) (Sum.inr ()) ≠ 0 := by
    simpa [splitEquiv] using hc
  obtain ⟨k1, k2⟩ := minor_inverse_of_corner_ne_zero _ _ h1 h2 hx
  have eA : (A.submatrix (splitEquiv top) (splitEquiv bot)).toBlocks₁₁ = minorOf A top bot := by
    ext i j; simp [Matrix.toBlocks₁₁, minorOf, splitEquiv]
  have eN : ((D.submatrix (splitEquiv bot) (splitEquiv top)).toBlocks₁₁ -
      ((D.submatrix (splitEquiv bot) (splitEquiv top)) (Sum.inr ()) (Sum.inr ()))⁻¹ •
        ((D.submatrix (splitEquiv bot) (splitEquiv top)).toBlocks₁₂ *
          (D.submatrix (splitEquiv bot) (splitEquiv top)).toBlocks₂₁)) = minorInverse D top bot := by
    ext j i
    simp [Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, minorInverse, splitEquiv,
      Matrix.mul_apply]
  rw [eA, eN] at k1 k2
  exact ⟨k1, k2⟩

end Minor

end SkewRestorationBash
