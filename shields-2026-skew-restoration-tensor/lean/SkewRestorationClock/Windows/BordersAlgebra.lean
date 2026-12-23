/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersAlgebra.lean (border matching and window readout)
import Mathlib

/-!
# The algebra of the border calculation

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`eq:borders`): "After reduction at `f` the full retained matrix has only these entries on its
diagonal and zeros above it."

`hessenberg_det_sub_prod_mem`: a square matrix `T` over a commutative ring, zero above the first
superdiagonal and with superdiagonal in the ideal `(f)`, has `det T` congruent to the product of its
diagonal modulo `f`: modulo `f` it is lower triangular.  `schur_mul_det_eq`: for a block matrix with
invertible upper left block `Q` over a field,
`det Q · det (D - C Q⁻¹ B) = det (fromBlocks Q B C D)`.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open Matrix

/-- **A matrix that is upper Hessenberg with superdiagonal in `(f)` has the diagonal product as
determinant modulo `f`.** -/
theorem hessenberg_det_sub_prod_mem {R : Type*} [CommRing R] {n : ℕ} (f : R)
    (T : Matrix (Fin n) (Fin n) R) (hz : ∀ i j : Fin n, (i : ℕ) + 1 < j → T i j = 0)
    (hs : ∀ i j : Fin n, (i : ℕ) + 1 = j → T i j ∈ Ideal.span {f}) :
    T.det - ∏ i, T i i ∈ Ideal.span {f} := by
  let π := Ideal.Quotient.mk (Ideal.span {f})
  have hlow : (T.map π).BlockTriangular OrderDual.toDual := by
    intro i j hij
    simp only [Matrix.map_apply]
    have : (i : ℕ) + 1 ≤ j := hij
    rcases this.lt_or_eq with h | h
    · rw [hz i j h, map_zero]
    · rw [Ideal.Quotient.eq_zero_iff_mem]; exact hs i j h
  have := Matrix.det_of_isLowerTriangular (T.map π) hlow
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_prod]
  have e : π T.det = (T.map π).det := (RingHom.map_det π T).symm ▸ rfl
  rw [e, this]
  exact sub_eq_zero.mpr rfl

/-- The Schur complement factorization of the determinant over a field. -/
theorem schur_mul_det_eq {K : Type*} [Field K] {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (Q : Matrix α α K) (B : Matrix α β K) (C : Matrix β α K)
    (D : Matrix β β K) (hQ : IsUnit Q.det) :
    (fromBlocks Q B C D).det = Q.det * (D - C * Q⁻¹ * B).det := by
  have hinv : Invertible Q := Matrix.invertibleOfIsUnitDet Q hQ
  have := Matrix.det_fromBlocks₁₁ Q B C D
  rwa [Matrix.invOf_eq_nonsing_inv] at this

end SkewRestorationClock.Windows
