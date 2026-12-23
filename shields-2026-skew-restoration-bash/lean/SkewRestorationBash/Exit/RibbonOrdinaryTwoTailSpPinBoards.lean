/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpWindowBoard
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpCandidateGap
import SkewRestorationBash.OrdinaryOneTailEntrance

/-!
# The boards of the mate at every interior pin

For every interior pin of either reading of the mate there is a literal board whose flags are the
closed words of the window and whose cap-gauge normalized physical inverse is the band of the
pin.  The two readings use the two creation gauges of the whole.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)
open SkewRibbonPeriod (betaX betaY)

/-- **The pin boards.** -/
theorem tts_pin_boards {H : Diagram} (hH : IsConnectedSkew H) {N M p w : ℕ}
    (hNH : span H = N + 1) (hN : N + 1 = M * p + w) (hpw : w < p)
    (cH : OrdinaryRibbonGridCuts H M p w) (cHr : OrdinaryRibbonGridCuts (rotate H) M p w)
    (V : OrdinaryGapBoard (physicalRawMatrix (w + 1)))
    (hgF : wholeCreationCoefficients (cellProfile H).2
      (oneTailOriginalRead H hH hNH false).top 0 = 1)
    (hgR : wholeCreationCoefficients (cellProfile (rotate H)).2
      (oneTailOriginalRead H hH hNH true).top 0 = 1) :
    ∃ L Lo : ℤ → OrdinaryGapBoard (physicalRawMatrix (w + 1)),
      ∀ j : ℤ, 0 < j → j < M →
        (∀ x : Fin (w + 1),
          (x ∈ (L j).rows ↔ Xw H ((j.toNat * p + x.val : ℕ) : ℤ) = 1) ∧
          (x ∈ (L j).cols ↔ Yw H ((j.toNat * p + x.val : ℕ) : ℤ) = 1)) ∧
        (∀ x : Fin (w + 1),
          (x ∈ (Lo j).rows ↔ Xw (rotate H) ((j.toNat * p + x.val : ℕ) : ℤ) = 1) ∧
          (x ∈ (Lo j).cols ↔ Yw (rotate H) ((j.toNat * p + x.val : ℕ) : ℤ) = 1)) ∧
        oneTailBand (oneTailOriginalRead H hH hNH false) p w j.toNat =
          normalizedInverse (toeplitzGaugeUnit (w + 1) hgF) (L j).physicalInverse ∧
        oneTailBand (oneTailOriginalRead H hH hNH true) p w j.toNat =
          normalizedInverse (toeplitzGaugeUnit (w + 1) hgR) (Lo j).physicalInverse := by
  classical
  have hp0 : 0 < p := by omega
  have hfit : ∀ j : ℕ, j < M → j * p + (w + 1) ≤ N + 1 := by
    intro j hj
    have hMul := Nat.mul_le_mul_right p (show j + 1 ≤ M by omega)
    rw [Nat.add_mul, one_mul] at hMul
    omega
  have hHr : IsConnectedSkew (rotate H) := isConnectedSkew_rotate hH
  have hTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ) := (oneTailOriginalRead H hH hNH false).top
  have hTopR : (cellProfile (rotate H)).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (oneTailOriginalRead H hH hNH true).top
  have hex : ∀ j : ℤ, ∃ B B' : OrdinaryGapBoard (physicalRawMatrix (w + 1)), 0 < j → j < M →
      (∀ x : Fin (w + 1),
          (x ∈ B.rows ↔ Xw H ((j.toNat * p + x.val : ℕ) : ℤ) = 1) ∧
          (x ∈ B.cols ↔ Yw H ((j.toNat * p + x.val : ℕ) : ℤ) = 1)) ∧
        (∀ x : Fin (w + 1),
          (x ∈ B'.rows ↔ Xw (rotate H) ((j.toNat * p + x.val : ℕ) : ℤ) = 1) ∧
          (x ∈ B'.cols ↔ Yw (rotate H) ((j.toNat * p + x.val : ℕ) : ℤ) = 1)) ∧
        oneTailBand (oneTailOriginalRead H hH hNH false) p w j.toNat =
          normalizedInverse (toeplitzGaugeUnit (w + 1) hgF) B.physicalInverse ∧
        oneTailBand (oneTailOriginalRead H hH hNH true) p w j.toNat =
          normalizedInverse (toeplitzGaugeUnit (w + 1) hgR) B'.physicalInverse := by
    intro j
    by_cases hj : 0 < j ∧ j < M
    · have hj0 : 0 < j.toNat := by omega
      have hjM : j.toNat < M := by omega
      have hf := hfit j.toNat hjM
      have hlf : HasPhysicalSquareCutBefore H (j.toNat * p) := cH.1 j.toNat hj0 hjM.le
      have hrf : HasPhysicalSquareCutBefore H (j.toNat * p + (w + 1)) := by
        rw [← Nat.add_assoc]; exact cH.2 j.toNat hjM
      have hlr : HasPhysicalSquareCutBefore (rotate H) (j.toNat * p) := cHr.1 j.toNat hj0 hjM.le
      have hrr : HasPhysicalSquareCutBefore (rotate H) (j.toNat * p + (w + 1)) := by
        rw [← Nat.add_assoc]; exact cHr.2 j.toNat hjM
      have h1 : 1 ≤ j.toNat * p := Nat.mul_pos hj0 hp0
      obtain ⟨hg, B, hB, hQ⟩ := tts_window_board hH hTop h1 hf hlf hrf
      obtain ⟨hg', B', hB', hQ'⟩ := tts_window_board hHr hTopR h1 hf hlr hrr
      refine ⟨B, B', fun _ _ => ⟨hB, hB', ?_, ?_⟩⟩
      · rw [show oneTailBand (oneTailOriginalRead H hH hNH false) p w j.toNat =
          (emptyRibbonPhysicalQ H hTop).submatrix (strideWindow hf) (strideWindow hf) from
            dite_eq_left hf]
        exact hQ
      · rw [show oneTailBand (oneTailOriginalRead H hH hNH true) p w j.toNat =
          (emptyRibbonPhysicalQ (rotate H) hTopR).submatrix (strideWindow hf) (strideWindow hf) from
            dite_eq_left hf]
        exact hQ'
    · exact ⟨V, V, fun h1 h2 => absurd ⟨h1, h2⟩ hj⟩
  choose L Lo hL using hex
  exact ⟨L, Lo, fun j hj hjM => hL j hj hjM⟩

end SkewRestorationBash
