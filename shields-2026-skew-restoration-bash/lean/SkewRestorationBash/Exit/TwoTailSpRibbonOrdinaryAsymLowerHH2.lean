/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymLowerHH2
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSectorSp
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailLiveCornerBits
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpanningCalibration
import SkewRestorationBash.Exit.TwoTailSpRibbonOrdinaryAsymChain4
import SkewRestorationBash.Exit.TwoTailSpRibbonOrdinaryOneTailAssembly
import SkewRestorationBash.Exit.TwoTailSpRibbonOrdinaryAsymLowerHH
import SkewRestorationBash.Exit.TwoTailSpRibbonOrdinaryAsymSourceBits

/-!
TODO-COPIED: mechanical TwoTail copy of `Exit/RibbonOrdinaryAsymLowerHH2.lean` in the nonspanning-zero two-tail sector
(phases `(s,t)` with `s < w`, `0 < t`, bundled as `TwoTailSectorSp`); declarations are renamed with a
`tt_` prefix.
-/

/-!
# The lower-only HH exit with the source corner bits and the pole embedding derived

Compared with `tts_ordinary_one_tail_lowerHH_exit_of_chain`, the source corner bits are derived in the
lower-only phase, and the pole embedding is fixed: the lower field `markedCapLowerField w` with
`noTailTopEval w`, injective for positive width.  What `hData` still supplies is the calibrated
root, the polynomial row of the tensor, the outgoing row, the defect and the named chain inputs.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing
open SkewCoframeRigidity.Coframe (CohField)

theorem tts_ordinary_one_tail_lowerHH_exit_of_chain'
    (hData : ∀ (F H : Diagram) (χ : Chart) (s t : ℤ), χ.IsSourceMinimal F → IsConnectedSkew H →
      cellSchur F = cellSchur H → SkewRibbonPeriod.interior χ.D = ∅ → χ.ω.W.Nonempty →
      χ.ω.case = .a → χ.ω.IsPhases s t → TwoTailSectorSp χ.ω s t →
      ∀ (j : ℕ), 0 < j → j < span χ.D →
        ordinarySourceLiveBit χ.D j ≠ ordinarySourceLiveBit (rotate χ.D) j →
      ∀ (N : ℕ) (hNF : span F = N + 1) (hH : IsConnectedSkew H) (hNH : span H = N + 1),
      ∃ (α : markedCapLowerField χ.ω.width)
        (r : Fin (χ.ω.width + 1) → (markedCapLowerField χ.ω.width)[X])
        (_ : (fun i => noTailTopEval χ.ω.width (r i)) (Fin.last χ.ω.width) = 1)
        (_ : (fun i => (r i).eval α) (Fin.last χ.ω.width) = 1)
        (R : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField)
        (X : ℕ → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField),
        -- the corner of the defect at every interior pin
        (∀ k, 0 < k → k < span χ.D → X k 0 (Fin.last χ.ω.width) = 0) ∧
        -- the known-site zero defect
        OrdinaryKnownSitesZeroDefect (span χ.D)
          (ttReadingCornerBits χ.ω.W (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width) X ∧
        -- the weak-board data at the pole
        (OrdinaryKnownSitesZeroDefect (span χ.D)
          (ttReadingCornerBits χ.ω.W (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width) X →
          ∃ X₀ : ℕ → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1))
              (markedCapLowerField χ.ω.width),
            (∀ k, 0 < k → k < span χ.D →
              RemoteMatrixValue (w := χ.ω.width) (noTailTopEval χ.ω.width) α (X k) (X₀ k)) ∧
            Nonempty (RemoteOriginalWeakLift (w := χ.ω.width) (span χ.D)
              (fun k => ttReadingCornerBits χ.ω.W (oneTailOriginalRead H hH hNH) χ.ω.period.toNat
                  χ.ω.width false k = true ∨
                ttReadingCornerBits χ.ω.W (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width
                  true k = true) X₀ X)) ∧
        -- the calibrated native edge frames
        (∀ (hF : IsConnectedSkew F),
          OrdinaryCalibratedPinFrames (M := span χ.D) (p := χ.ω.period.toNat) hF hH hNF hNH
            (noTailTopEval χ.ω.width) α (fun i => noTailTopEval χ.ω.width (r i)) R
            (ttReadingCornerBits χ.ω.W (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width)
            (sourceBits χ.D) X) ∧
        -- from a vanishing northeast defect to the pin words
        ((∀ j, 0 < j → j < span χ.D → ∀ i k : Fin (χ.ω.width + 1), i ≤ k → X j i k = 0) →
          ∀ (U : Diagram) (x y : ℤ), IsConnectedSkew U → span U = χ.ω.width →
            OrdinaryCapCalibratedWords H U (span χ.D) χ.ω.period.toNat χ.ω.width x y →
            OrdinaryPinWords H U (span χ.D) χ.ω.period.toNat χ.ω.width x y)) :
    tts_RibbonOrdinaryOneTailLowerHHExit := by
  intro F H χ s t hχ hH hEq hI hW hHH hph hTT hAsym
  have hshort := hTT.1
  obtain ⟨j, hj, hjM, hAs⟩ := hAsym
  have hF : IsConnectedSkew F := SkewAreaInduction.isConnectedSkew_of_isSourceMinimal hχ
  obtain ⟨N, hNF⟩ : ∃ N, span F = N + 1 := ⟨span F - 1, by have := span_pos hF; omega⟩
  have hgrid := ordinary_one_tail_original_grid hχ hW hI hH hEq
  dsimp only at hgrid
  obtain ⟨-, hw0, -, hSF, hSH, cF, cFr, -⟩ := hgrid
  have hNH : span H = N + 1 := by omega
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := by omega
  have he : Function.Injective (noTailTopEval χ.ω.width) :=
    positiveRawEmbedding.injective.comp (marked_cap_raw_eval_injective hw0)
  obtain ⟨α, r, hr, hr₀, R, X, hCL, hKn, hWk, hFr, hWd⟩ :=
    hData F H χ s t hχ hH hEq hI hW hHH hph hTT j hj hjM hAs N hNF hH hNH
  exact tts_ordinary_one_tail_chart_of_asymmetric_nonempty hχ hW hHH hI hH hEq hph hTT hshort hj hjM hAs
    rfl hNF hNH (noTailTopEval χ.ω.width) he α r hr hr₀ R X
    (fun hF' => tts_sourceCornerBitsAreLive_of_lower hχ hW hHH hI hph hTT hF' hNF hN cF cFr)
    hCL hKn hWk hFr hWd

end SkewRestorationBash
