-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsKernel.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsKernel.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsKernel.lean (dependency closure of the cell admission)
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-!
# The one-dimensional left kernel of a window

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "An empty upper over a mixed
inner" (`app:mixed-empty`, `rt:mixed-empty`), the window cofactor equation
`rt:mixed-window-cofactor`: a window with `m + 1` rows and `m` columns whose first row-deleted
minor is nonzero has a one-dimensional left kernel, spanned by the signed row-deleted minors.

* `signedMinor_vecMul`: the signed minors `(-1)^i det W_{-i}` annihilate every column of `W`
  (Laplace expansion of the determinant with a repeated column).
* `leftKernel_prop`: a vector `ℓ` with `ℓ W = 0` is proportional to the signed minors,
  `ℓ_i c_0 = ℓ_0 c_i`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix

variable {K : Type*} [Field K] {m : ℕ}

/-- The signed row-deleted minors of a window with one more row than columns. -/
def signedMinor (W : Matrix (Fin (m + 1)) (Fin m) K) (i : Fin (m + 1)) : K :=
  (-1) ^ (i : ℕ) * (W.submatrix i.succAbove id).det

/-- **The signed minors annihilate every column.** -/
theorem signedMinor_vecMul (W : Matrix (Fin (m + 1)) (Fin m) K) :
    signedMinor W ᵥ* W = 0 := by
  funext j
  let B : Matrix (Fin (m + 1)) (Fin (m + 1)) K := fun i k => (Fin.cons (W i j) (W i) : Fin (m + 1) → K) k
  have hB : B.det = 0 := by
    refine det_zero_of_column_eq (i := 0) (j := j.succ) (Fin.succ_ne_zero j).symm ?_
    intro i; simp [B]
  rw [det_succ_column B 0] at hB
  simp only [Pi.zero_apply, vecMul, dotProduct, signedMinor]
  rw [← hB]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : B.submatrix i.succAbove (Fin.succAbove 0) = W.submatrix i.succAbove id := by
    ext a b
    simp only [B, Matrix.submatrix_apply, Fin.succAbove_zero, id]
    exact Fin.cons_succ (α := fun _ => K) (W (i.succAbove a) j) (W (i.succAbove a)) b
  rw [this]
  simp [B]; ring

/-- **A vector in the left kernel of the window is proportional to the signed minors.** -/
theorem leftKernel_prop (W : Matrix (Fin (m + 1)) (Fin m) K)
    (h0 : (W.submatrix Fin.succ id).det ≠ 0) (ℓ : Fin (m + 1) → K) (hℓ : ℓ ᵥ* W = 0)
    (i : Fin (m + 1)) : ℓ i * signedMinor W 0 = ℓ 0 * signedMinor W i := by
  have hc0 : signedMinor W 0 ≠ 0 := by
    simpa [signedMinor, Fin.succAbove_zero] using h0
  set c := signedMinor W with hc
  set ℓ' : Fin (m + 1) → K := fun k => ℓ k - ℓ 0 / c 0 * c k with hℓ'
  have hℓ'W : ℓ' ᵥ* W = 0 := by
    have : ℓ' = ℓ - (ℓ 0 / c 0) • c := by funext k; simp [hℓ']
    rw [this, sub_vecMul, smul_vecMul, hc, signedMinor_vecMul, hℓ]; simp
  have h00 : ℓ' 0 = 0 := by simp [hℓ', hc0]
  have htail : (fun k : Fin m => ℓ' k.succ) ᵥ* (W.submatrix Fin.succ id) = 0 := by
    funext j
    have := congrFun hℓ'W j
    simp only [vecMul, dotProduct, Pi.zero_apply] at this ⊢
    rw [Fin.sum_univ_succ, h00, zero_mul, zero_add] at this
    exact this
  have hz := Matrix.eq_zero_of_vecMul_eq_zero h0 htail
  have hi : ℓ' i = 0 := by
    cases i using Fin.cases with
    | zero => exact h00
    | succ k => exact congrFun hz k
  have : ℓ i = ℓ 0 / c 0 * c i := by
    have := hi; simp only [hℓ'] at this; exact sub_eq_zero.mp this
  rw [this, mul_assoc, mul_comm (c i), ← mul_assoc, div_mul_cancel₀ _ hc0]

end SkewRibbonRecognition
