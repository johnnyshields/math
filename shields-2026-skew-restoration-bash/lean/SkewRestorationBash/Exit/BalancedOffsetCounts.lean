/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.BalancedLocalCount
import SkewRestorationBash.Exit.BalancedCapMultiplicity

/-!
# The orientation and the counts of a changing prime at the active offset

Let `π` be a selected connected prime of span `B`, the stride-one connection coefficient
`cc 1 B` the logarithmic gradient of the ratio of two cap determinants `K` and `L` in the top raw
`h_B`, and some placed-prime indicator change between two adjacent private windows.  Then
`π` has different multiplicities `rK ≠ rL` in the two cap determinants, and either `rL < rK` and the
first private window carries more than `n` placed copies of `π`, all in a window of starts, or
`rK < rL` and the last private window does, where `n` is the common source count with
`first + last = 2 n`.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate
open SkewCoframeRigidity.Coframe (CohField)

/-- **The counts of a changing prime at the active offset.** -/
theorem balanced_offset_counts {D : CornerGluing.Diagram} {hD : CornerGluing.IsConnectedSkew D}
    (c : SelectedCoordinate D hD) {N M w' w : ℕ} (R : NoTailRead N)
    (hR : IsConnectedSkew R.diagram) (a : ℕ → ℕ)
    (ha : ∀ j < M, a j + (w' + 1) ≤ N + 1) (ha0 : ∀ j < M, 0 < a j)
    (hc0 : ∀ j < M, HasPhysicalSquareCutBefore R.diagram (a j))
    (hc1 : ∀ j < M, HasPhysicalSquareCutBefore R.diagram (a j + (w' + 1)))
    (hB : CornerGluing.span D < w' + 1) (cc : ℕ → ℕ → CohField)
    (obs : BalancedPrivateTraces (fun j => noTailWindow R (a j) (w' + 1)) cc M w)
    (hUpper : ∀ j, j + 1 < M → BalancedPrivateUpperCut (CornerGluing.span D)
      (noTailWindow R (a (j + 1)) (w' + 1) - noTailWindow R (a j) (w' + 1)))
    (K L : MvPolynomial (Fin (w + 1)) ℤ) (hK : biasFixUnit w K ≠ 0) (hL : biasFixUnit w L ≠ 0)
    (i : Fin (w + 1)) (hi : c.top.val = i.val)
    (hcc : cc 1 (CornerGluing.span D) =
      biasLogGradient (ordinaryPhysicalBiasEval.comp (biasFixUnit w)) K L i)
    (hChange : ∃ (j : Fin (M - 1)) (k : Fin (w' + 1)),
      windowBit R (CornerGluing.cellSchur D hD.1) (a j.val) (CornerGluing.span D) k.val ≠
        windowBit R (CornerGluing.cellSchur D hD.1) (a (j.val + 1)) (CornerGluing.span D) k.val)
    (n : ℤ) (hPair : windowCount R (CornerGluing.cellSchur D hD.1) (a 0) (CornerGluing.span D) w' +
      windowCount R (CornerGluing.cellSchur D hD.1) (a (M - 1)) (CornerGluing.span D) w' = 2 * n) :
    ∃ (rK rL : ℕ) (K' L' : Lambda),
      capRational K = CornerGluing.cellSchur D hD.1 ^ rK * K' ∧
        ¬ CornerGluing.cellSchur D hD.1 ∣ K' ∧
        capRational L = CornerGluing.cellSchur D hD.1 ^ rL * L' ∧
        ¬ CornerGluing.cellSchur D hD.1 ∣ L' ∧
        ((rL < rK ∧ n < (privatePlacedCount R (CornerGluing.cellSchur D hD.1) (a 0)
            (a 0 + w' - CornerGluing.span D) : ℤ) ∧
            windowCount R (CornerGluing.cellSchur D hD.1) (a (M - 1)) (CornerGluing.span D) w' <
              windowCount R (CornerGluing.cellSchur D hD.1) (a 0) (CornerGluing.span D) w') ∨
          (rK < rL ∧ n < (privatePlacedCount R (CornerGluing.cellSchur D hD.1) (a (M - 1))
            (a (M - 1) + w' - CornerGluing.span D) : ℤ) ∧
            windowCount R (CornerGluing.cellSchur D hD.1) (a 0) (CornerGluing.span D) w' <
              windowCount R (CornerGluing.cellSchur D hD.1) (a (M - 1)) (CornerGluing.span D)
                w')) := by
  have hM : 0 < M - 1 := by
    obtain ⟨j, -⟩ := hChange
    have := j.isLt
    omega
  obtain ⟨rK, rL, K', L', z, hKe, hKn, hLe, hLn, hz1, hz2⟩ :=
    cap_log_gradient_local c K L hK hL i hi
  refine ⟨rK, rL, K', L', hKe, hKn, hLe, hLn, ?_⟩
  have hzc : privatePhysicalLocal c z =
      privatePhysicalLocal c (selectedBirthMonic c) * cc 1 (CornerGluing.span D) := by
    rw [hz1, hcc]
  have hres : c.regularResidue z = (((rK : ℤ) - rL : ℤ) : OtherField c.top) := by
    rw [hz2]; push_cast; rfl
  rcases local_signed_count c R hR a ha ha0 hc0 hc1 hB cc obs hUpper z hzc ((rK : ℤ) - rL) hres
    hChange n hPair with ⟨hμ, h1, h2⟩ | ⟨hμ, h1, h2⟩
  · left
    refine ⟨by omega, ?_, h1⟩
    exact h2.trans_le (windowCount_le_privatePlaced R _ (a 0) _ w'
      (ha0 0 (by omega)))
  · right
    refine ⟨by omega, ?_, h1⟩
    exact h2.trans_le (windowCount_le_privatePlaced R _ (a (M - 1)) _ w'
      (ha0 (M - 1) (by omega)))

end SkewRestorationBash
