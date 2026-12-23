/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/EulerPadded.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.PaddedMem
import SkewRestorationClock.Ribbon.Letters
import SkewRestorationClock.Operators.Variation

/-!
# Homogeneity of a padded inverse under a weight derivation

Formalizes `shields-2026-skew-restoration-clock.tex`, «Collective generation on the pitch cycle»
(`sec:shifts`, `lem:order-two`): the entries of the padded proper inverse are homogeneous of the
weight of their position.

Let `D` be a derivation with `D M = N M - M N` for a diagonal matrix `N = diag d` (for the Euler
derivation of the letters and the heat matrix, `d i = i`).  Then every padded inverse `L` of `M`
satisfies `D L = N L - L N` (`matD_paddedInverse_diag`).  For the input-seat signal
`e_s - L M e_s` and the output-seat signal `L e_r` the coordinatewise derivative is
`(N - d_s) û` and `(N - d_r) û` (`vecD_inSignal`, `vecD_outSignal`).

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Operators Finset Matrix

variable {p : ℕ}

theorem L_N_M_L {M L : Matrix (Fin p) (Fin p) LambdaField} {C I : Finset (Fin p)}
    (h : IsPaddedInverse M L C I) (d : Fin p → LambdaField) :
    L * diagonal d * (M * L) = L * diagonal d := by
  classical
  ext c i'
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]
  by_cases hi' : i' ∈ I
  · rw [Finset.sum_eq_single i']
    · have : (M * L) i' i' = 1 := by
        rw [h.mul_apply_right, h.right i' hi' i' hi', if_pos rfl]
      rw [this, mul_one]
    · intro k _ hk
      by_cases hkI : k ∈ I
      · have : (M * L) k i' = 0 := by
          rw [h.mul_apply_right, h.right k hkI i' hi', if_neg hk]
        rw [this, mul_zero]
      · rw [h.col_eq_zero c k hkI, zero_mul, zero_mul]
    · simp
  · rw [h.col_eq_zero c i' hi', zero_mul]
    refine Finset.sum_eq_zero fun k _ => ?_
    have : (M * L) k i' = 0 := by
      rw [h.mul_apply_right]
      exact Finset.sum_eq_zero fun c' _ => by rw [h.col_eq_zero c' i' hi', mul_zero]
    rw [this, mul_zero]

theorem L_M_N_L {M L : Matrix (Fin p) (Fin p) LambdaField} {C I : Finset (Fin p)}
    (h : IsPaddedInverse M L C I) (d : Fin p → LambdaField) :
    L * M * (diagonal d * L) = diagonal d * L := by
  classical
  ext c i'
  rw [Matrix.mul_apply]
  simp only [Matrix.diagonal_mul]
  by_cases hc : c ∈ C
  · rw [Finset.sum_eq_single c]
    · have : (L * M) c c = 1 := by
        rw [h.mul_apply_left, h.left c hc c hc, if_pos rfl]
      rw [this, one_mul]
    · intro k _ hk
      by_cases hkC : k ∈ C
      · have : (L * M) c k = 0 := by
          rw [h.mul_apply_left, h.left c hc k hkC, if_neg (Ne.symm hk)]
        rw [this, zero_mul]
      · rw [h.row_eq_zero k hkC i', mul_zero, mul_zero]
    · simp
  · rw [h.row_eq_zero c hc i', mul_zero]
    refine Finset.sum_eq_zero fun k _ => ?_
    have : (L * M) c k = 0 := by
      rw [h.mul_apply_left]
      exact Finset.sum_eq_zero fun i _ => by rw [h.row_eq_zero c hc i, zero_mul]
    rw [this, zero_mul]

/-- **`D L = N L - L N`** for a padded inverse of a matrix with `D M = N M - M N`. -/
theorem matD_paddedInverse_diag (D : SkewRestorationClock.Ribbon.DerOn LambdaField)
    {M L : Matrix (Fin p) (Fin p) LambdaField} {C I : Finset (Fin p)}
    (h : IsPaddedInverse M L C I) (d : Fin p → LambdaField)
    (hM : matD D M = diagonal d * M - M * diagonal d) :
    matD D L = diagonal d * L - L * diagonal d := by
  rw [h.matD_eq D, hM, Matrix.mul_sub, Matrix.sub_mul, neg_sub]
  have e1 : L * (diagonal d * M) * L = L * diagonal d := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc L (diagonal d) M, ← L_N_M_L h d]
    simp only [Matrix.mul_assoc]
  have e2 : L * (M * diagonal d) * L = diagonal d * L := by
    rw [← L_M_N_L h d]
    simp only [Matrix.mul_assoc]
  rw [e1, e2]

end SkewRestorationClock.Domino
