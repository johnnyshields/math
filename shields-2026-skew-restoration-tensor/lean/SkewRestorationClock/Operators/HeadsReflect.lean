/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/HeadsReflect.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.HeadsOfHeads
import SkewRestorationClock.Operators.StarDuality

/-!
# The reflection of the deviations from the star duality of the heads

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `eq:head-split`): "`X_{M-i} = -X_i^*`".

For heads with `B_{M-i}^+ = (B_i^-)^*` (`blk_projOp_antiT_adj`) and paired sums
`B_i^+ + B_i^- = A + A^* + μ_i E_0`, the deviations of `HeadSplit.ofHeads` satisfy
`X_{M-i} = -X_i^*` (`ofHeads_refl`).  `adj_E0`, `corner_adj`: the adjoint fixes `E_0` and the corner.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open PowerSeries Matrix

variable {K : Type*} [Field K] {w : ℕ}

theorem adj_smul {n : Type*} [Fintype n] [DecidableEq n] (G : Matrix n n K) (c : K)
    (X : Matrix n n K) : adj G (c • X) = c • adj G X := by
  simp [adj, Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul]

/-- The adjoint fixes `E_0`. -/
theorem adj_E0 {W : K⟦X⟧} (hW : constantCoeff W ≠ 0) : adj (gram w W) (E0 w W) = E0 w W := by
  have hGu := isUnit_det_gram (w := w) hW
  have key : gram w W * E0 w W = (E0 w W).transpose * gram w W := by
    ext i j
    simp only [Matrix.mul_apply, E0, e0, Matrix.vecMulVec_apply, Matrix.transpose_apply, gram,
      Matrix.of_apply, rhoRow]
    rw [Finset.sum_eq_single (0 : Fin (w + 1)), Finset.sum_eq_single (0 : Fin (w + 1))]
    · simp only [Pi.single_eq_same, mul_one, Fin.val_zero, add_zero, zero_add, one_mul,
        Finset.sum_const]
      by_cases h1 : (i : ℕ) ≤ w
      · by_cases h2 : (j : ℕ) ≤ w
        · simp [h1, h2, mul_comm]
        · exact absurd j.2 (by omega)
      · exact absurd i.2 (by omega)
    · intro b _ hb
      simp [Pi.single_apply, hb]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro b _ hb
      simp [Pi.single_apply, hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  have : adj (gram w W) (E0 w W) = (gram w W)⁻¹ * ((E0 w W).transpose * gram w W) := by
    unfold adj; rw [Matrix.mul_assoc]
  rw [this, ← key, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hGu, Matrix.one_mul]


/-- The adjoint preserves the corner. -/
theorem corner_adj {W : K⟦X⟧} (hW : constantCoeff W ≠ 0) (Y : Matrix (Fin (w + 1)) (Fin (w + 1)) K) :
    corner (adj (gram w W) Y) = corner Y := by
  unfold corner
  rw [adj_eq_antiT hW, Matrix.mul_apply, Finset.sum_eq_single (Fin.last w)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (0 : Fin (w + 1))]
    · simp only [mulMat_apply, Fin.val_zero, Fin.val_last, le_refl, if_true, Nat.sub_self,
        coeff_zero_eq_constantCoeff_apply, antiT_apply, Fin.rev_zero, Fin.rev_last,
        PowerSeries.constantCoeff_inv, Nat.zero_le, Nat.sub_zero]
      field_simp
    · intro b _ hb
      have : ¬ ((b : ℕ) ≤ 0) := fun h => hb (Fin.ext (by simp only [Fin.val_zero]; omega))
      simp [mulMat_apply, this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro l _ hl
    have : ¬ (w ≤ (l : ℕ)) := by
      have := l.2
      have h2 : (l : ℕ) ≠ w := fun h => hl (Fin.ext (by simpa using h))
      omega
    simp [mulMat_apply, this]
  · intro h; exact absurd (Finset.mem_univ _) h


/-- **`X_{M-i} = -X_i^*` for the deviations of a family of heads with the star duality
`B_{M-i}^+ = (B_i^-)^*`.** -/
theorem ofHeads_refl {W : K⟦X⟧} (hW : constantCoeff W ≠ 0) (M : ℕ)
    (A : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (Bp Bm : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) K) (μ : ℕ → K)
    (hpair : ∀ i, Bp i + Bm i = A + adj (gram w W) A + μ i • E0 w W)
    (hstar : ∀ i, i ≤ M → Bp (M - i) = adj (gram w W) (Bm i)) {i : ℕ} (hi : i ≤ M) :
    (HeadSplit.ofHeads hW M A Bp Bm μ hpair).X (M - i) =
      -adj (gram w W) ((HeadSplit.ofHeads hW M A Bp Bm μ hpair).X i) := by
  have hGu := isUnit_det_gram (w := w) hW
  have hsym := gram_symm (w := w) W
  simp only [HeadSplit.ofHeads]
  have h1 : Bp (M - i) - A = -adj (gram w W) (Bp i - A) + μ i • E0 w W := by
    have h2 : Bm i = A + adj (gram w W) A + μ i • E0 w W - Bp i := by
      rw [← hpair i]; abel
    rw [hstar i hi, h2, adj_sub, adj_add, adj_add, adj_adj hGu hsym, adj_smul, adj_E0 hW, adj_sub]
    abel
  have hc : corner (Bp (M - i) - A) = -corner (Bp i - A) + μ i * constantCoeff W := by
    rw [h1]
    have : corner (-adj (gram w W) (Bp i - A) + μ i • E0 w W) =
        -corner (adj (gram w W) (Bp i - A)) + μ i * corner (E0 w W) := by
      simp [corner]
    rw [this, corner_adj hW, corner_E0]
  have hc' : corner (Bp (M - i) - A) / constantCoeff W =
      -(corner (Bp i - A) / constantCoeff W) + μ i := by
    rw [hc]; field_simp
  have e1 : adj (gram w W) (Bp i - A - (corner (Bp i - A) / constantCoeff W) • E0 w W) =
      adj (gram w W) (Bp i - A) - (corner (Bp i - A) / constantCoeff W) • E0 w W := by
    rw [adj_sub, adj_smul, adj_E0 hW]
  rw [hc', h1, e1]
  module

end SkewRestorationClock.Operators
