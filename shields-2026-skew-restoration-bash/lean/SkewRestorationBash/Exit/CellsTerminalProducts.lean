/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.MixedCalibratedTopCorners
import SkewRestorationBash.Exit.CellsThreeBandStatement
import SkewRestorationBash.Exit.ConnectionBias

/-!
# Equal terminal corners give equal intrinsic coframe products

The terminal block of a head window is a head of width `L` at its own position `a`: a window with
strict cuts at both ends whose words are those of a connected diagram `U` of span `L`.  The corner of
the normalized window is then `-1 / monic U` (`mixed_native_head_corner_of_actual`).  Two such blocks
with equal corners therefore have equal monics, and the products of the physical coframe of `U` and
that of its rotation agree through degree `L`
(`ordinary_no_tail_same_monic_inclusive`).  This is `hprod` of
`terminal_native_of_matrix_energy` for the nodes of a run, whose block corners agree because the
difference `X_j` has zero corner.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- **Equal block corners give equal coframe products.** -/
theorem terminal_block_products {n a₁ a₂ L : ℕ} (D₁ D₂ : NoTailRead n)
    (hD₁ : IsConnectedSkew D₁.diagram) (hD₂ : IsConnectedSkew D₂.diagram) (hL : 0 < L)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (h₁ : a₁ + (L + 1) ≤ n + 1) (h₂ : a₂ + (L + 1) ≤ n + 1)
    (c₀₁ : HasPhysicalSquareCutBefore D₁.diagram a₁)
    (c₁₁ : HasPhysicalSquareCutBefore D₁.diagram (a₁ + (L + 1)))
    (c₀₂ : HasPhysicalSquareCutBefore D₂.diagram a₂)
    (c₁₂ : HasPhysicalSquareCutBefore D₂.diagram (a₂ + (L + 1)))
    {U₁ U₂ : Diagram} (hU₁ : IsConnectedSkew U₁) (hs₁ : span U₁ = L)
    (hW₁ : ∀ k : ℕ, k ≤ L → Xw D₁.diagram ((a₁ + k : ℕ) : ℤ) = Xw U₁ k ∧
      Yw D₁.diagram ((a₁ + k : ℕ) : ℤ) = Yw U₁ k)
    (hU₂ : IsConnectedSkew U₂) (hs₂ : span U₂ = L)
    (hW₂ : ∀ k : ℕ, k ≤ L → Xw D₂.diagram ((a₂ + k : ℕ) : ℤ) = Xw U₂ k ∧
      Yw D₂.diagram ((a₂ + k : ℕ) : ℤ) = Yw U₂ k)
    (hcorner : D₁.Q (strideWindow h₁ 0) (strideWindow h₁ (Fin.last L)) =
      D₂.Q (strideWindow h₂ 0) (strideWindow h₂ (Fin.last L))) :
    ∀ k ≤ L, (cellPhysicalCoframe U₁ * cellPhysicalCoframe (rotate U₁)).coeff k =
      (cellPhysicalCoframe U₂ * cellPhysicalCoframe (rotate U₂)).coeff k := by
  have e₁ := mixed_native_head_corner_of_actual D₁ hD₁ ha₁ h₁ c₀₁ c₁₁
    (MixedNativeHeadRead.spanning hU₁ hs₁ hW₁)
  have e₂ := mixed_native_head_corner_of_actual D₂ hD₂ ha₂ h₂ c₀₂ c₁₂
    (MixedNativeHeadRead.spanning hU₂ hs₂ hW₂)
  have hq₁ : a₁ + L < n + 1 := by omega
  have hq₂ : a₂ + L < n + 1 := by omega
  have hd₁ := noTailConnection_eq_Q D₁ hq₁
  have hd₂ := noTailConnection_eq_Q D₂ hq₂
  have hc : mixedNativeCorner (some U₁) = mixedNativeCorner (some U₂) := by
    rw [← e₁, ← e₂, hd₁, hd₂]
    exact hcorner
  have hm : noTailPanelMonic (cellProfile U₁).2 = noTailPanelMonic (cellProfile U₂).2 := by
    have := neg_inj.mp hc
    exact inv_injective this
  exact ordinary_no_tail_same_monic_inclusive hU₁ hU₂ hL hs₁ hs₂ hm

end SkewRestorationBash
