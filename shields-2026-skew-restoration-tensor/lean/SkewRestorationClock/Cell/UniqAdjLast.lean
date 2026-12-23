/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/UniqAdjLast.lean (dependency closure of the cell admission)
import SkewRestorationClock.Operators.StarDuality

/-!
# The last column of an adjoint from the first row

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy» (`prop:admission`):
"This column starts no earlier than `c` by the terminal extremes and the displacement bound", with
`T_σ = (A_{-σ})^*`.

`lastCol_adj_formula`: for `D = adj (gram w W) D'` the last column of `D` is the convolution of the reversed first
row of `D'` with `1/W`.  `lastCol_adj_zero`: a zero first row of `D'` gives a zero last column of `D`.
`lastCol_adj_below`: a first row of `D'` vanishing above `d` gives a last column of `D` vanishing at the rows
`i < w - d`.  (`lastCol_of_dual` is the same statement for `D = -adj D'`, with the exact order.)

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open PowerSeries Matrix

variable {K : Type*} [Field K] {w : ℕ}

theorem lastCol_adj_formula {W : K⟦X⟧} (hW : constantCoeff W ≠ 0)
    (D D' : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (hD : D = adj (gram w W) D') (i : Fin (w + 1)) :
    D i (Fin.last w) = constantCoeff W * ∑ k : Fin (w + 1),
        (if (k : ℕ) ≤ i then coeff ((i : ℕ) - k) W⁻¹ else 0) * D' 0 (Fin.rev k) := by
  rw [hD, adj_eq_antiT hW, Matrix.mul_apply]
  rw [Finset.sum_eq_single (Fin.last w)]
  · rw [mulMat_apply, if_pos le_rfl, Fin.val_last, Nat.sub_self, coeff_zero_eq_constantCoeff_apply,
      mul_comm, Matrix.mul_apply]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [antiT_apply]
  · intro l _ hl
    rw [mulMat_apply, if_neg, mul_zero]
    have : (l : ℕ) < w := by
      have := l.2
      have h2 : (l : ℕ) ≠ w := fun h => hl (Fin.ext (by simpa using h))
      omega
    rw [Fin.val_last]; omega
  · intro h; exact absurd (Finset.mem_univ _) h

theorem lastCol_adj_zero {W : K⟦X⟧} (hW : constantCoeff W ≠ 0)
    (D D' : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (hD : D = adj (gram w W) D')
    (hz : ∀ y : Fin (w + 1), D' 0 y = 0) (i : Fin (w + 1)) : D i (Fin.last w) = 0 := by
  rw [lastCol_adj_formula hW D D' hD i, Finset.sum_eq_zero, mul_zero]
  intro k _
  rw [hz, mul_zero]

theorem lastCol_adj_below {W : K⟦X⟧} (hW : constantCoeff W ≠ 0)
    (D D' : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (hD : D = adj (gram w W) D') {d : ℕ}
    (hz : ∀ y : Fin (w + 1), d < (y : ℕ) → D' 0 y = 0) (i : Fin (w + 1)) (hi : (i : ℕ) + d < w) :
    D i (Fin.last w) = 0 := by
  rw [lastCol_adj_formula hW D D' hD i, Finset.sum_eq_zero, mul_zero]
  intro k _
  by_cases hk : (k : ℕ) ≤ i
  · rw [hz _ (by simp only [Fin.val_rev]; omega), mul_zero]
  · rw [if_neg hk, zero_mul]

end SkewRestorationClock.Operators
