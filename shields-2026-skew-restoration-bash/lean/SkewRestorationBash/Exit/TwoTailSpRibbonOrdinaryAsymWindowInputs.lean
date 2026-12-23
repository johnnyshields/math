/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymWindowInputs
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSectorSp
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailLiveCornerBits
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpanningCalibration
import SkewRestorationBash.OrdinaryOneTailOriginal

/-!
TODO-COPIED: mechanical TwoTail copy of `Exit/RibbonOrdinaryAsymWindowInputs.lean` in the nonspanning-zero two-tail sector
(phases `(s,t)` with `s < w`, `0 < t`, bundled as `TwoTailSectorSp`); declarations are renamed with a
`tt_` prefix.
-/

/-!
# The window inputs from the single tensor of the mate

For the forward reading (`τ = false`) of the mate at the asymmetric pin, the single tensor
supplies the head `Q`, the zero residue of the other head, the occupied corner, and the pair
equation, in the form the matching theorem takes them.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction

/-- Inputs of `matching_occurrence_coframes_of_window` from the mate's single tensor, forward
reading. -/
theorem tts_window_inputs_of_single_tensor {zc : SkewCoframeRigidity.Coframe.CohField} {H : Diagram} {N w p j : ℕ}
    (hH : IsConnectedSkew H) (hNH : span H = N + 1) {α : markedCapLowerField w}
    {g : Bool → (PowerSeries (markedCapLowerField w))ˣ}
    (hJ : j * p + (w + 1) ≤ N + 1)
    (hχ : noTailTopEval w (X - C α) ≠ 0)
    (T : TTSingleTensor α zc g (oneTailOriginalRead H hH hNH) p j hJ false) :
    oneTailBand (oneTailOriginalRead H hH hNH false) p w j 0 (Fin.last w) =
      -(noTailTopEval w (X - C α))⁻¹ ∧
    (T.head false).map positiveRawEmbedding =
      oneTailBand (oneTailOriginalRead H hH hNH false) p w j ∧
    HasClearedLiveMatrix (markedCapRawEval w) α (T.head true) 0 := by
  refine ⟨?_, T.maps_to_original false, ?_⟩
  · exact T.corners.1
  · simpa using T.regular

/-- The source's cleared residue in the form `-coframeTensor w 1 f`, from its single tensor and
the equality of the cap gauge with the anchor output through degree `w`. -/
theorem tts_source_residue_of_single_tensor {zc : SkewCoframeRigidity.Coframe.CohField} {w p j N : ℕ} {D : Bool → NoTailRead N}
    {α : markedCapLowerField w} {g : Bool → (PowerSeries (markedCapLowerField w))ˣ}
    {hJ : j * p + (w + 1) ≤ N + 1} {σ : Bool}
    (S : TTSingleTensor α zc g D p j hJ σ)
    (hg : PowerSeries.trunc (w + 1) (g σ : PowerSeries (markedCapLowerField w)) =
      PowerSeries.trunc (w + 1) S.right) :
    PowerSeries.constantCoeff (S.right * S.left) = 1 ∧
      HasClearedLiveMatrix (markedCapRawEval w) α (S.head σ + S.head (!σ))
        (-coframeTensor w 1 (S.right * S.left)) := by
  refine ⟨?_, ?_⟩
  · have h0 : PowerSeries.constantCoeff (g σ : PowerSeries (markedCapLowerField w)) =
        PowerSeries.constantCoeff S.right := by
      have := congrArg (fun q => Polynomial.coeff q 0) hg
      simpa [PowerSeries.coeff_trunc] using this
    have h1 := S.input_one
    rw [map_mul] at h1 ⊢
    rw [← h0, mul_comm]
    exact h1
  · have h1 := native_live_reference_of_cap_eq (markedCapRawEval w) α (S.head σ) (g σ) S.right
      S.left (S.right * S.left) hg rfl S.live
    have h2 := cleared_live_matrix_add (markedCapRawEval w) α h1 S.regular
    simpa using h2

/-- The source's live head has the residue `-coframeTensor w 1 (right * left)`, from the cap
multiplier identity. -/
theorem tts_source_live_residue_of_single_tensor {zc : SkewCoframeRigidity.Coframe.CohField} {w p j N : ℕ} {D : Bool → NoTailRead N}
    {α : markedCapLowerField w} {g : Bool → (PowerSeries (markedCapLowerField w))ˣ}
    {hJ : j * p + (w + 1) ≤ N + 1} {σ : Bool}
    (S : TTSingleTensor α zc g D p j hJ σ)
    (hg : PowerSeries.trunc (w + 1) (g σ : PowerSeries (markedCapLowerField w)) =
      PowerSeries.trunc (w + 1) S.right) :
    HasClearedLiveMatrix (markedCapRawEval w) α (S.head σ)
      (-coframeTensor w 1 (S.right * S.left)) :=
  native_live_reference_of_cap_eq (markedCapRawEval w) α (S.head σ) (g σ) S.right S.left
    (S.right * S.left) hg rfl S.live

end SkewRestorationBash
