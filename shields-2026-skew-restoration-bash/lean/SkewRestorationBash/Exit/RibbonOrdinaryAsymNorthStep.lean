/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryAsymmetricChart
import SkewRibbonPeriod.Empty.ZeroRemainderHeights

/-!
# The ribbon outer has a north step

A north step of a connected diagram \(D\) is an interior position \(k\) with \(A_k=1\).  A live
site of the ribbon outer, a position with \(X_D(k)=1\), is a north step, and so is a live site of
the half-turn.  The asymmetric source pair therefore carries a north step.
-/

namespace SkewRestorationBash

open SkewGluing SkewRibbonPeriod

/-- The ribbon outer has at least one north step. -/
def NorthStep (D : Diagram) : Prop :=
  ∃ k : ℤ, 1 ≤ k ∧ k < (span D : ℤ) ∧ wordA D k = 1

/-- A live site of a ribbon outer is a north step. -/
theorem northStep_of_live {D : Diagram} (hD : IsConnectedSkew D) (hI : interior D = ∅) {j : ℤ}
    (h1 : 1 ≤ j) (h2 : j < (span D : ℤ)) (hX : Xw D j = 1) : NorthStep D := by
  refine ⟨j, h1, h2, ?_⟩
  rw [words_eq_of_ribbon hD hI h1 h2]
  rwa [Xw_of_mem h1 h2] at hX

/-- A live site of the half-turn is a north step of the ribbon outer. -/
theorem northStep_of_live_rotate {D : Diagram} (hD : IsConnectedSkew D) {j : ℤ}
    (h1 : 1 ≤ j) (h2 : j < (span D : ℤ)) (hX : Xw (rotate D) j = 1) : NorthStep D := by
  have hs : span (rotate D) = span D := span_rotate
  refine ⟨(span D : ℤ) - j, by omega, by omega, ?_⟩
  rw [Xw_of_mem h1 (by rw [hs]; exact h2), wordB_rotate hD] at hX
  exact hX

/-- An asymmetric pair of source bits at an interior position gives a north step. -/
theorem northStep_of_asymmetric {D : Diagram} (hD : IsConnectedSkew D) (hI : interior D = ∅)
    {j : ℕ} (hj : 0 < j) (hjM : j < span D)
    (hAs : ordinarySourceLiveBit D j ≠ ordinarySourceLiveBit (rotate D) j) : NorthStep D := by
  have h1 : (1 : ℤ) ≤ j := by exact_mod_cast hj
  have h2 : (j : ℤ) < span D := by exact_mod_cast hjM
  unfold ordinarySourceLiveBit at hAs
  by_cases hX : Xw D j = 1
  · exact northStep_of_live hD hI h1 h2 hX
  · by_cases hY : Xw (rotate D) j = 1
    · exact northStep_of_live_rotate hD h1 h2 hY
    · exact absurd (by simp [hX, hY]) hAs

end SkewRestorationBash
