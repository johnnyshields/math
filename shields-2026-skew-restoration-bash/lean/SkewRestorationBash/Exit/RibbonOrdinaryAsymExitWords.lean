/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymMateOutgoing
import SkewRestorationBash.Exit.RibbonOrdinaryAsymLowerHH5

/-!
# The lower-only HH exit from the interior pin words

The root, the tensor row, the outgoing matrix, the defect and the frames of the exit are produced
from the source data and the mate's zero references.  The one input left is the passage from zero
upper defects and the calibrated cap words to the interior pin words.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- **The lower-only HH exit, modulo the pin words.** -/
theorem ordinary_one_tail_lowerHH_exit_of_words
    (hWords : ∀ (H : Diagram) (χ : Chart) (s : ℤ) (N : ℕ),
      χ.IsSourceMinimal (χ.ω.compose χ.D) → IsConnectedSkew H →
      cellSchur (χ.ω.compose χ.D) = cellSchur H → SkewRibbonPeriod.interior χ.D = ∅ →
      χ.ω.W.Nonempty → χ.ω.case = .a → χ.ω.IsPhases s 0 → s < χ.ω.widthZ →
      ∀ (j : ℕ), 0 < j → j < span χ.D →
        ordinarySourceLiveBit χ.D j ≠ ordinarySourceLiveBit (rotate χ.D) j →
      ∀ (hNF : span (χ.ω.compose χ.D) = N + 1) (hNH : span H = N + 1) (hH : IsConnectedSkew H)
        (α : markedCapLowerField χ.ω.width)
        (r : Fin (χ.ω.width + 1) → Polynomial (markedCapLowerField χ.ω.width))
        (ZF : Bool → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField)
        (hF : IsConnectedSkew (χ.ω.compose χ.D))
        (Zm : Bool → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField),
        noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile χ.ω.W).2 →
        noTailTopEval χ.ω.width (r (Fin.last χ.ω.width)) = 1 →
        OrdinarySourceBandDecomposition hF hNF (span χ.D) χ.ω.period.toNat χ.ω.width
          (poleTensor α r) ZF (sourceBits χ.D) →
        ZeroBitPairSum ZF Zm →
        (∀ σ k, 0 < k → k < span χ.D →
          readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width σ k =
            true →
          oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width k =
            Zm σ - poleTensor α r) →
        ∀ (X : ℕ → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField),
        MateDecomposition (M := span χ.D) (p := χ.ω.period.toNat) hH hNH α r Zm
          (readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width) X →
          ((∀ j, 0 < j → j < span χ.D → ∀ i k : Fin (χ.ω.width + 1), i ≤ k → X j i k = 0) →
            ∀ (U : Diagram) (x y : ℤ), IsConnectedSkew U → span U = χ.ω.width →
              OrdinaryCapCalibratedWords H U (span χ.D) χ.ω.period.toNat χ.ω.width x y →
              OrdinaryPinWords H U (span χ.D) χ.ω.period.toNat χ.ω.width x y)) :
    RibbonOrdinaryOneTailLowerHHExit := by
  apply ordinary_one_tail_lowerHH_exit_of_chain_free
  intro H χ s hχ hH hEq hI hW hHH hph hshort j hj hjM hAs N hNF hH' hNH
  exact hX_of_sources_zm_final hχ hH hEq hI hW hHH hph hshort hj hjM hAs hNF hNH
    (fun α r ZF hF Zm hα hr hdec hsum hKB X hMD =>
      hWords H χ s N hχ hH hEq hI hW hHH hph hshort j hj hjM hAs hNF hNH hH α r ZF hF Zm hα hr hdec hsum hKB X hMD)

end SkewRestorationBash
