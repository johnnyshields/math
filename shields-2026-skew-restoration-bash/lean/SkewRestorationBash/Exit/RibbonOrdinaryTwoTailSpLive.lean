/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpPair
import SkewRestorationBash.OrdinaryBoardFlags

/-!
# The live hypotheses of the pin words, from the live band identification

At a pin where a reading is live, its window band is the normalized physical inverse of the
candidate live board.  Granting that identification, the three live hypotheses of
`tts_pin_words_of_comparisons` follow without further input:

* `hlive`: the window board of the pin has the flags of the candidate (equal normalized inverses in
  one gauge have equal flags);
* `hliveOpp`: the opposite reading's window board has the candidate's normalized inverse;
* `href`: the sum of the source's live bands is the sum of the two candidates' normalized inverses,
  since it is the sum of the mate's live bands.

The identification itself, that the live window of a reading is the candidate `V` (its flags are
those of `U`), is the live-corner recognition: the live window head is the proper directed head of
the mark's end window.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohField)

variable {w : ℕ}

/-- **`hlive` at a pin.**  A window board and the candidate with the same normalized inverse have
the same flags. -/
theorem tts_hlive_of_live_band
    (G : (Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)ˣ)
    (V Lj : OrdinaryGapBoard (physicalRawMatrix (w + 1)))
    (band : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (hV : band = normalizedInverse G V.physicalInverse)
    (hL : band = normalizedInverse G Lj.physicalInverse) :
    Lj.rows = V.rows ∧ Lj.cols = V.cols :=
  gapBoard_flags_of_normalized_eq Lj V G (hL.symm.trans hV)

/-- **`hliveOpp` at a pin.** -/
theorem tts_hliveOpp_of_live_band
    (Go : (Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)ˣ)
    (Vo Loj : OrdinaryGapBoard (physicalRawMatrix (w + 1)))
    (band : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (hV : band = normalizedInverse Go Vo.physicalInverse)
    (hL : band = normalizedInverse Go Loj.physicalInverse) :
    normalizedInverse Go Loj.physicalInverse = normalizedInverse Go Vo.physicalInverse :=
  hL.symm.trans hV

/-- **`href`.**  The source's live bands sum to the mate's live bands, which are the normalized
inverses of the two candidates. -/
theorem tts_href_of_live_sum
    (G Go : (Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)ˣ)
    (V Vo : OrdinaryGapBoard (physicalRawMatrix (w + 1)))
    (Lm : Bool → Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (F₁ F₂ : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (hsum : Lm false + Lm true = F₁ + F₂)
    (hLm : Lm false = normalizedInverse G V.physicalInverse)
    (hLmo : Lm true = normalizedInverse Go Vo.physicalInverse) :
    F₁ + F₂ = normalizedInverse G V.physicalInverse + normalizedInverse Go Vo.physicalInverse := by
  rw [← hsum, hLm, hLmo]

end SkewRestorationBash
