/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.BalancedOffsetCounts
import SkewRestorationBash.Exit.LiveSiteGradient

/-!
# The counts of a changing prime, for the cap log-gradient of two actual caps

`balanced_offset_counts` with the two cap determinants taken to be the coherent determinants of two
caps over the raw matrix before the pole, mapped to the physical raws, and the stride-one
coefficient equal to their log-gradient `capLogGradient`.  The nonvanishing of the fixed-unit
determinants is supplied.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewCornerDescent.Matrix
open SkewCornerDescent.Matrix.SelectedCoordinate
open SkewCoframeRigidity.Coframe (CohField)

/-- The fixed-unit coherent determinant of a mapped cap is nonzero. -/
theorem cap_fixUnit_ne_zero {w : ℕ} (C : OrdinaryGapBoard (rawBeforePole w)) :
    biasFixUnit w (C.mapBy (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
      (one_tail_raw_before_pole_map w)).toBias.coherentDet ≠ 0 := by
  intro h
  have := BiasBoard.map_fixUnit_ne_zero
    (C.mapBy (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
      (one_tail_raw_before_pole_map w)).toBias ℚ
  rw [h, map_zero] at this
  exact this rfl

/-- **The counts of a changing prime, for the cap log-gradient of two caps.** -/
theorem balanced_offset_counts_cap {D : CornerGluing.Diagram}
    {hD : CornerGluing.IsConnectedSkew D}
    (c : SelectedCoordinate D hD) {N M w' w : ℕ} (R : NoTailRead N)
    (hR : IsConnectedSkew R.diagram) (a : ℕ → ℕ)
    (ha : ∀ j < M, a j + (w' + 1) ≤ N + 1) (ha0 : ∀ j < M, 0 < a j)
    (hc0 : ∀ j < M, HasPhysicalSquareCutBefore R.diagram (a j))
    (hc1 : ∀ j < M, HasPhysicalSquareCutBefore R.diagram (a j + (w' + 1)))
    (hB : CornerGluing.span D < w' + 1) (cc : ℕ → ℕ → CohField)
    (obs : BalancedPrivateTraces (fun j => noTailWindow R (a j) (w' + 1)) cc M w)
    (hUpper : ∀ j, j + 1 < M → BalancedPrivateUpperCut (CornerGluing.span D)
      (noTailWindow R (a (j + 1)) (w' + 1) - noTailWindow R (a j) (w' + 1)))
    (Ca Cb : OrdinaryGapBoard (rawBeforePole w)) (i : Fin (w + 1)) (hi : c.top.val = i.val)
    (hcc : cc 1 (CornerGluing.span D) = capLogGradient Ca Cb i)
    (hChange : ∃ (j : Fin (M - 1)) (k : Fin (w' + 1)),
      windowBit R (CornerGluing.cellSchur D hD.1) (a j.val) (CornerGluing.span D) k.val ≠
        windowBit R (CornerGluing.cellSchur D hD.1) (a (j.val + 1)) (CornerGluing.span D) k.val)
    (n : ℤ) (hPair : windowCount R (CornerGluing.cellSchur D hD.1) (a 0) (CornerGluing.span D) w' +
      windowCount R (CornerGluing.cellSchur D hD.1) (a (M - 1)) (CornerGluing.span D) w' = 2 * n) :
    ∃ (rK rL : ℕ) (K' L' : Lambda),
      capRational (Ca.mapBy (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
          (one_tail_raw_before_pole_map w)).toBias.coherentDet =
          CornerGluing.cellSchur D hD.1 ^ rK * K' ∧
        ¬ CornerGluing.cellSchur D hD.1 ∣ K' ∧
        capRational (Cb.mapBy (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
          (one_tail_raw_before_pole_map w)).toBias.coherentDet =
          CornerGluing.cellSchur D hD.1 ^ rL * L' ∧
        ¬ CornerGluing.cellSchur D hD.1 ∣ L' ∧
        ((rL < rK ∧ n < (privatePlacedCount R (CornerGluing.cellSchur D hD.1) (a 0)
            (a 0 + w' - CornerGluing.span D) : ℤ) ∧
            windowCount R (CornerGluing.cellSchur D hD.1) (a (M - 1)) (CornerGluing.span D) w' <
              windowCount R (CornerGluing.cellSchur D hD.1) (a 0) (CornerGluing.span D) w') ∨
          (rK < rL ∧ n < (privatePlacedCount R (CornerGluing.cellSchur D hD.1) (a (M - 1))
            (a (M - 1) + w' - CornerGluing.span D) : ℤ) ∧
            windowCount R (CornerGluing.cellSchur D hD.1) (a 0) (CornerGluing.span D) w' <
              windowCount R (CornerGluing.cellSchur D hD.1) (a (M - 1)) (CornerGluing.span D)
                w')) :=
  balanced_offset_counts c R hR a ha ha0 hc0 hc1 hB cc obs hUpper _ _ (cap_fixUnit_ne_zero Ca)
    (cap_fixUnit_ne_zero Cb) i hi hcc hChange n hPair

end SkewRestorationBash
