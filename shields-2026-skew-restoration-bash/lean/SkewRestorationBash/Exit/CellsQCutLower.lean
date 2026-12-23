/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsCutLabel
import SkewRestorationBash.CoframeProductGradient

/-!
# Normalized inverses are block lower triangular for a set of cuts

A matrix is `CutLower` for a set of cuts when no entry runs from a position at or after a cut
back to a position before it.  The property is closed under products and holds for every lower
triangular matrix, so the normalized inverse `G⁻¹ P G` of a cap inherits it from `P`.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohField)

/-- No entry from a position at or after a cut of `Cs` to one before it. -/
def CutLower {N : ℕ} (Cs : Finset ℕ) (M : Matrix (Fin N) (Fin N) CohField) : Prop :=
  ∀ x z : Fin N, (∃ c ∈ Cs, x.val < c ∧ c ≤ z.val) → M x z = 0

theorem CutLower.mul {N : ℕ} {Cs : Finset ℕ} {A B : Matrix (Fin N) (Fin N) CohField}
    (hA : CutLower Cs A) (hB : CutLower Cs B) : CutLower Cs (A * B) := by
  intro x z ⟨c, hc, hxc, hcz⟩
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun y _ => ?_
  by_cases hy : y.val < c
  · rw [hB y z ⟨c, hc, hy, hcz⟩, mul_zero]
  · rw [hA x y ⟨c, hc, hxc, not_lt.mp hy⟩, zero_mul]

theorem cutLower_toeplitz {N : ℕ} (Cs : Finset ℕ) (a : ℕ → CohField) :
    CutLower Cs (Shields.toeplitzLower a N) := by
  intro x z ⟨c, _, hxc, hcz⟩
  rw [Shields.toeplitzLower_apply, ite_eq_right (by omega)]

theorem cutLabel_lt_of_cut {N : ℕ} (Cs : Finset ℕ) (x z : Fin N) {c : ℕ} (hc : c ∈ Cs)
    (hxc : x.val < c) (hcz : c ≤ z.val) : cutLabel Cs x < cutLabel Cs z := by
  unfold cutLabel
  apply Finset.card_lt_card
  refine ⟨?_, ?_⟩
  · intro L hL
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hL
    exact Finset.mem_filter.mpr ⟨h1, by omega⟩
  · intro hsub
    have := hsub (Finset.mem_filter.mpr ⟨hc, hcz⟩)
    have := (Finset.mem_filter.mp this).2
    omega

theorem cutLower_of_label {N : ℕ} {Cs : Finset ℕ} {M : Matrix (Fin N) (Fin N) CohField}
    (h : ∀ x z : Fin N, cutLabel Cs x < cutLabel Cs z → M x z = 0) : CutLower Cs M := by
  intro x z ⟨c, hc, hxc, hcz⟩
  exact h x z (cutLabel_lt_of_cut Cs x z hc hxc hcz)

/-- The normalized inverse of a cap is block lower triangular for the cuts of its inverse. -/
theorem cap_normalized_cutLower {n : ℕ} (B : PhysicalCoframeCap n) {Cs : Finset ℕ}
    (hP : CutLower Cs B.negativeInverse) : CutLower Cs B.normalized := by
  have hG : ((B.gauge : Matrix (Fin (n + 1)) (Fin (n + 1)) CohField)) =
      Shields.toeplitzLower B.coefficients (n + 1) := rfl
  have hGi : ((↑B.gauge⁻¹ : Matrix (Fin (n + 1)) (Fin (n + 1)) CohField)) =
      Shields.toeplitzLower (Shields.recipCoeff B.coefficients) (n + 1) := rfl
  unfold PhysicalCoframeCap.normalized normalizedInverse
  rw [hG, hGi]
  exact ((cutLower_toeplitz Cs _).mul hP).mul (cutLower_toeplitz Cs _)

end SkewRestorationBash
