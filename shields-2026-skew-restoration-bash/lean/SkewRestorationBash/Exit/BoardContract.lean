/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: proofs of `finite_convolution_comm` and `finite_toeplitz_commute` in
-- `PhysicalRawShift.lean`, where they are private.
import SkewRestorationBash.OrdinaryBalancedEnergy
import SkewRestorationBash.PhysicalRawShift

/-!
# The contraction identity for the normalized inverse of an actual board

The normalized inverse of any board of the physical raw matrix, under any lower Toeplitz gauge with
unit constant term, satisfies `Q H Q = -Q`.  Together with the positive-shift paired traces and the
paired sum, it gives the paired zero-shift self trace.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohField)

private theorem bc_convolution_comm {K : Type*} [CommRing K] (a b : ℕ → K) :
    Shields.convCoeff a b = Shields.convCoeff b a := by
  funext n
  simp only [Shields.convCoeff]
  rw [← Finset.sum_range_reflect (fun k => b (n - k) * a k) (n + 1)]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn := Finset.mem_range_succ_iff.1 hk
  rw [show n + 1 - 1 - k = n - k from by omega, show n - (n - k) = k from by omega, mul_comm]

private theorem bc_toeplitz_commute {K : Type*} [CommRing K] (a b : ℕ → K) (n : ℕ) :
    Commute (Shields.toeplitzLower a n) (Shields.toeplitzLower b n) := by
  change Shields.toeplitzLower a n * Shields.toeplitzLower b n = _
  rw [Shields.toeplitzLower_mul, Shields.toeplitzLower_mul, bc_convolution_comm]

/-- **`Q H Q = -Q` for a board and any lower Toeplitz gauge.** -/
theorem board_contract {w : ℕ} {I C : Type} [Fintype I] [Fintype C] [DecidableEq I]
    [DecidableEq C] (r : I ↪ Fin (w + 1)) (c : C ↪ Fin (w + 1)) (V : Matrix C I CohField)
    (iAB : (physicalRawMatrix (w + 1)).submatrix r c * V = 1) (a : ℕ → CohField) (ha : a 0 = 1) :
    normalizedInverse (toeplitzGaugeUnit (w + 1) ha) (embeddedNegativeInverse r c V) *
        Shields.toeplitzLower physicalLetters (w + 1) *
        normalizedInverse (toeplitzGaugeUnit (w + 1) ha) (embeddedNegativeInverse r c V) =
      -normalizedInverse (toeplitzGaugeUnit (w + 1) ha) (embeddedNegativeInverse r c V) :=
  normalized_inverse_contract _ _ _ (bc_toeplitz_commute a physicalLetters (w + 1))
    (embedded_negative_inverse_contract r c _ V iAB)

/-- **The paired zero-shift self trace of four normalized boards.**  If the four normalized
inverses have equal paired sums and equal paired positive-shift self traces, their paired zero-shift
self traces agree. -/
theorem boards_paired_zero_shift_trace {w : ℕ} {I₁ C₁ I₂ C₂ I₃ C₃ I₄ C₄ : Type}
    [Fintype I₁] [Fintype C₁] [DecidableEq I₁] [DecidableEq C₁]
    [Fintype I₂] [Fintype C₂] [DecidableEq I₂] [DecidableEq C₂]
    [Fintype I₃] [Fintype C₃] [DecidableEq I₃] [DecidableEq C₃]
    [Fintype I₄] [Fintype C₄] [DecidableEq I₄] [DecidableEq C₄]
    (r₁ : I₁ ↪ Fin (w + 1)) (c₁ : C₁ ↪ Fin (w + 1)) (V₁ : Matrix C₁ I₁ CohField)
    (r₂ : I₂ ↪ Fin (w + 1)) (c₂ : C₂ ↪ Fin (w + 1)) (V₂ : Matrix C₂ I₂ CohField)
    (r₃ : I₃ ↪ Fin (w + 1)) (c₃ : C₃ ↪ Fin (w + 1)) (V₃ : Matrix C₃ I₃ CohField)
    (r₄ : I₄ ↪ Fin (w + 1)) (c₄ : C₄ ↪ Fin (w + 1)) (V₄ : Matrix C₄ I₄ CohField)
    (i₁ : (physicalRawMatrix (w + 1)).submatrix r₁ c₁ * V₁ = 1)
    (i₂ : (physicalRawMatrix (w + 1)).submatrix r₂ c₂ * V₂ = 1)
    (i₃ : (physicalRawMatrix (w + 1)).submatrix r₃ c₃ * V₃ = 1)
    (i₄ : (physicalRawMatrix (w + 1)).submatrix r₄ c₄ * V₄ = 1)
    (a₁ a₂ a₃ a₄ : ℕ → CohField) (h₁ : a₁ 0 = 1) (h₂ : a₂ 0 = 1) (h₃ : a₃ 0 = 1)
    (h₄ : a₄ 0 = 1)
    (T : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (hs : normalizedInverse (toeplitzGaugeUnit (w + 1) h₁) (embeddedNegativeInverse r₁ c₁ V₁) +
        normalizedInverse (toeplitzGaugeUnit (w + 1) h₂) (embeddedNegativeInverse r₂ c₂ V₂) =
      normalizedInverse (toeplitzGaugeUnit (w + 1) h₃) (embeddedNegativeInverse r₃ c₃ V₃) +
        normalizedInverse (toeplitzGaugeUnit (w + 1) h₄) (embeddedNegativeInverse r₄ c₄ V₄))
    (hp : ∀ q, 0 < q → q ≤ w →
      tracePair T (ordinaryStrideShift CohField (w + 1) q)
          (normalizedInverse (toeplitzGaugeUnit (w + 1) h₁) (embeddedNegativeInverse r₁ c₁ V₁))
          (normalizedInverse (toeplitzGaugeUnit (w + 1) h₁) (embeddedNegativeInverse r₁ c₁ V₁)) +
        tracePair T (ordinaryStrideShift CohField (w + 1) q)
          (normalizedInverse (toeplitzGaugeUnit (w + 1) h₂) (embeddedNegativeInverse r₂ c₂ V₂))
          (normalizedInverse (toeplitzGaugeUnit (w + 1) h₂) (embeddedNegativeInverse r₂ c₂ V₂)) =
      tracePair T (ordinaryStrideShift CohField (w + 1) q)
          (normalizedInverse (toeplitzGaugeUnit (w + 1) h₃) (embeddedNegativeInverse r₃ c₃ V₃))
          (normalizedInverse (toeplitzGaugeUnit (w + 1) h₃) (embeddedNegativeInverse r₃ c₃ V₃)) +
        tracePair T (ordinaryStrideShift CohField (w + 1) q)
          (normalizedInverse (toeplitzGaugeUnit (w + 1) h₄) (embeddedNegativeInverse r₄ c₄ V₄))
          (normalizedInverse (toeplitzGaugeUnit (w + 1) h₄) (embeddedNegativeInverse r₄ c₄ V₄))) :
    tracePair T (ordinaryStrideShift CohField (w + 1) 0)
          (normalizedInverse (toeplitzGaugeUnit (w + 1) h₁) (embeddedNegativeInverse r₁ c₁ V₁))
          (normalizedInverse (toeplitzGaugeUnit (w + 1) h₁) (embeddedNegativeInverse r₁ c₁ V₁)) +
        tracePair T (ordinaryStrideShift CohField (w + 1) 0)
          (normalizedInverse (toeplitzGaugeUnit (w + 1) h₂) (embeddedNegativeInverse r₂ c₂ V₂))
          (normalizedInverse (toeplitzGaugeUnit (w + 1) h₂) (embeddedNegativeInverse r₂ c₂ V₂)) =
      tracePair T (ordinaryStrideShift CohField (w + 1) 0)
          (normalizedInverse (toeplitzGaugeUnit (w + 1) h₃) (embeddedNegativeInverse r₃ c₃ V₃))
          (normalizedInverse (toeplitzGaugeUnit (w + 1) h₃) (embeddedNegativeInverse r₃ c₃ V₃)) +
        tracePair T (ordinaryStrideShift CohField (w + 1) 0)
          (normalizedInverse (toeplitzGaugeUnit (w + 1) h₄) (embeddedNegativeInverse r₄ c₄ V₄))
          (normalizedInverse (toeplitzGaugeUnit (w + 1) h₄) (embeddedNegativeInverse r₄ c₄ V₄)) :=
  balanced_fixed_unit_trace T _ _ _ _ (board_contract r₁ c₁ V₁ i₁ a₁ h₁)
    (board_contract r₂ c₂ V₂ i₂ a₂ h₂) (board_contract r₃ c₃ V₃ i₃ a₃ h₃)
    (board_contract r₄ c₄ V₄ i₄ a₄ h₄) hs hp

end SkewRestorationBash
