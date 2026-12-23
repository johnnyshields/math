/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TerminalSpectrumActual

/-!
# The residual of the block solve (`a12terminal:spectrum`)

For a square board `(rows, cols)` with `H_{rows,cols} B = 1`, the vector `y = P V` with
`P = embeddedNegativeInverse rows cols B` solves the retained row equations of the input `V`: the
residual `V + H P V` vanishes at every retained row.  At any other row it is a fixed linear form
in `V`.  For the terminal row `w` that form is `r V` with `r = e_wᵗ + e_wᵗ H P`.
-/

namespace SkewRestorationBash

open Matrix

variable {ι I C K : Type*} [Fintype ι] [DecidableEq ι] [Fintype I] [Fintype C] [DecidableEq I]
  [Field K]

omit [DecidableEq I] in
theorem raw_mul_embedded_eq (rows : I ↪ ι) (cols : C ↪ ι) (H : Matrix ι ι K)
    (B : Matrix C I K) :
    H * embeddedNegativeInverse rows cols B =
      -((H.submatrix id cols * B) * Matrix.submatrix (1 : Matrix ι ι K) rows id) := by
  rw [embedded_eq']
  have hS : H * (Matrix.submatrix (1 : Matrix ι ι K) cols id).transpose = H.submatrix id cols := by
    ext a c
    simp [Matrix.mul_apply, Matrix.one_apply]
  rw [Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hS]

theorem raw_mul_embedded_apply' (rows : I ↪ ι) (cols : C ↪ ι) (H : Matrix ι ι K)
    (B : Matrix C I K) (hAB : H.submatrix rows cols * B = 1) (r : I) (j : ι) :
    (H * embeddedNegativeInverse rows cols B) (rows r) j = -(1 : Matrix ι ι K) (rows r) j := by
  rw [raw_mul_embedded_eq]
  have hM : ∀ r', (H.submatrix id cols * B) (rows r) r' = (1 : Matrix I I K) r r' := by
    intro r'
    have := congrFun (congrFun hAB r) r'
    simpa [Matrix.mul_apply] using this
  simp only [Matrix.neg_apply, Matrix.mul_apply, Matrix.submatrix_apply, id] at hM ⊢
  rw [Finset.sum_congr rfl (fun r' _ => by rw [hM r'])]
  rw [Finset.sum_eq_single r]
  · simp [Matrix.one_apply]
  · intro r' _ hr'
    simp [Matrix.one_apply, Ne.symm hr']
  · intro h
    exact absurd (Finset.mem_univ r) h

/-- The residual of the block solve vanishes at every retained row. -/
theorem block_residual_retained (rows : I ↪ ι) (cols : C ↪ ι) (H : Matrix ι ι K)
    (B : Matrix C I K) (hAB : H.submatrix rows cols * B = 1) (V : ι → K) (r : I) :
    V (rows r) + (H *ᵥ (embeddedNegativeInverse rows cols B *ᵥ V)) (rows r) = 0 := by
  rw [Matrix.mulVec_mulVec]
  have h : ((H * embeddedNegativeInverse rows cols B) *ᵥ V) (rows r) = ∑ j,
      (H * embeddedNegativeInverse rows cols B) (rows r) j * V j := rfl
  rw [h]
  simp only [raw_mul_embedded_apply' rows cols H B hAB, Matrix.one_apply,
    neg_mul, Finset.sum_neg_distrib]
  simp

omit [DecidableEq I] in
/-- At an arbitrary row `a` the residual is the fixed linear form `e_a + e_a H P` applied to `V`. -/
theorem block_residual_form (rows : I ↪ ι) (cols : C ↪ ι) (H : Matrix ι ι K)
    (B : Matrix C I K) (V : ι → K) (a : ι) :
    V a + (H *ᵥ (embeddedNegativeInverse rows cols B *ᵥ V)) a =
      ((1 + H * embeddedNegativeInverse rows cols B) *ᵥ V) a := by
  rw [Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.one_mulVec]
  rfl

end SkewRestorationBash
