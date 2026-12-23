/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/LogDet.lean (proper square)
import SkewRestorationClock.Operators.Jacobi
import SkewRestorationClock.Operators.Motion

/-!
# The logarithmic derivative of the local determinant

Formalizes `shields-2026-skew-restoration-clock.tex`, «The two readings of the Jacobi--Trudi
determinant» (`sec:clock`, `lem:paired`): on a cut square, with `d` the determinant of the local
square and `P_loc` the local projection,
`tr (M_{z^i} P_loc) = ∂_{z^i} log d` and `tr P_loc = rank L_loc`.

The selected square of a matrix `M` with rows `I` and columns `C` is `squareOf M e`, for a
bijection `e : C ≃ I` pairing each column with a row; a different pairing changes `d` by a sign
only.  `det_derivation_square` gives `D d = d tr (L D M)` for the padded inverse `L`, and
`partial_log_det` specializes to `D d = d tr (M_f P)` for a variation of the letters.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open PowerSeries Matrix Finset

section Square

variable {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
  {M L : Matrix n n R} {C I : Finset n}

/-- The selected square of `M`: rows `I`, columns `C`, rows identified with columns by `e`. -/
def squareOf (M : Matrix n n R) (e : C ≃ I) : Matrix C C R := Matrix.of fun c c' => M (e c) c'

/-- The padded inverse restricted to the selected square. -/
def squareInv (L : Matrix n n R) (e : C ≃ I) : Matrix C C R := Matrix.of fun c c' => L c (e c')

omit [Fintype n] in
theorem IsPaddedInverse.squareInv_mul (h : IsPaddedInverse M L C I) (e : C ≃ I) :
    squareInv L e * squareOf M e = 1 := by
  ext c c'
  simp only [Matrix.mul_apply, squareInv, squareOf, Matrix.of_apply]
  have h1 : ∑ c'' : C, L c (e c'') * M (e c'') c' =
      ∑ i : I, L c i * M i c' := Equiv.sum_comp e (fun i : I => L c i * M i c')
  rw [h1, Finset.sum_coe_sort I (fun i => L c i * M i c'), h.left c c.2 c' c'.2,
    Matrix.one_apply]
  simp only [Subtype.coe_inj]

/-- `tr (L X) = ∑_{c ∈ C} ∑_{i ∈ I} L c i X i c` for `L` supported on `C × I`. -/
theorem trace_mul_supported (h : IsPaddedInverse M L C I) (X : Matrix n n R) :
    Matrix.trace (L * X) = ∑ c ∈ C, ∑ i ∈ I, L c i * X i c := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [← Finset.sum_subset (Finset.subset_univ C)]
  · refine Finset.sum_congr rfl fun c _ => ?_
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    rw [h.col_eq_zero c i hi, zero_mul]
  · intro c _ hc
    exact Finset.sum_eq_zero fun i _ => by rw [h.row_eq_zero c hc i, zero_mul]

theorem trace_mul_congr (h : IsPaddedInverse M L C I) {X Y : Matrix n n R}
    (hXY : ∀ i ∈ I, ∀ c ∈ C, X i c = Y i c) : Matrix.trace (L * X) = Matrix.trace (L * Y) := by
  rw [trace_mul_supported h, trace_mul_supported h]
  exact Finset.sum_congr rfl fun c hc => Finset.sum_congr rfl fun i hi => by rw [hXY i hi c hc]

/-- **`D d = d tr (L D M)`** for the determinant `d` of the selected square. -/
theorem det_derivation_square (D : Derivation ℤ R R) (h : IsPaddedInverse M L C I) (e : C ≃ I) :
    D (squareOf M e).det = (squareOf M e).det * Matrix.trace (L * matD D M) := by
  rw [derivation_det_of_leftInverse D (h.squareInv_mul e), trace_mul_supported h]
  congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, squareInv, matD_apply, squareOf,
    Matrix.of_apply]
  rw [← Finset.sum_coe_sort C]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.sum_coe_sort I (fun i => L c i * D (M i c))]
  exact Equiv.sum_comp e (fun i : I => L c i * D (M i c))

end Square

section Variation

variable {K : Type*} [Field K] (D : Derivation ℤ K K) {m : ℕ} {H f : K⟦X⟧}
  {L : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {C I : Finset (Fin (m + 1))}

/-- The selected square is invertible. -/
theorem det_square_ne_zero {n : Type*} [Finite n] [DecidableEq n] {M L : Matrix n n K}
    {C I : Finset n} (h : IsPaddedInverse M L C I) (e : C ≃ I) : (squareOf M e).det ≠ 0 := by
  have := Fintype.ofFinite n
  have := Matrix.isUnit_det_of_left_inverse (h.squareInv_mul e)
  exact this.ne_zero

/-- **`∂_f log d = tr (M_f P)`** (`lem:paired`, with `f = z^i` the identity
`tr (M_{z^i} P_loc) = ∂_{z^i} log d`): the determinant `d` of the selected square satisfies
`D d = d tr (M_f P)` when `D H = H f` in the proper degrees. -/
theorem partial_log_det (hL : IsPaddedInverse (mulMat m H) L C I) (hlast : Fin.last m ∉ I)
    (h0 : 0 ∉ C) (hD : IsVariation D m H f) (e : C ≃ I) :
    D (squareOf (mulMat m H) e).det =
      (squareOf (mulMat m H) e).det * Matrix.trace (mulMat m f * projOp m L H) := by
  rw [det_derivation_square D hL e, trace_mulMat_projOp hL h0 f]
  congr 1
  refine trace_mul_congr hL fun i hi c _ => ?_
  rw [matD_mulMat, mulMat_apply, mulMat_apply]
  have hi' := lt_of_mem hlast hi
  split_ifs with hh
  · rw [coeff_serD]
    simpa using hD _ (by omega)
  · rfl

/-- The logarithmic derivative form: `(D d) / d = tr (M_f P)`. -/
theorem partial_log_det_div (hL : IsPaddedInverse (mulMat m H) L C I) (hlast : Fin.last m ∉ I)
    (h0 : 0 ∉ C) (hD : IsVariation D m H f) (e : C ≃ I) :
    D (squareOf (mulMat m H) e).det / (squareOf (mulMat m H) e).det =
      Matrix.trace (mulMat m f * projOp m L H) := by
  rw [partial_log_det D hL hlast h0 hD e, mul_div_cancel_left₀ _ (det_square_ne_zero hL e)]

end Variation

end SkewRestorationClock.Operators
