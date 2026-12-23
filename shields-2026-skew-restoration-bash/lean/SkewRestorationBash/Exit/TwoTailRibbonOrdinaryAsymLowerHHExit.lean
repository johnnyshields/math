/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymLowerHHExit
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSector
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSourceBits
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailCalibration
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailReferenceProducts
import SkewRestorationBash.Exit.TwoTailRibbonOrdinaryAsymWordsAssemble
import SkewRestorationBash.Exit.TwoTailRibbonOrdinaryOneTailAssembly
import SkewRestorationBash.Exit.TwoTailRibbonOrdinaryAsymZeroWire

/-!
TODO-COPIED: mechanical TwoTail copy of `Exit/RibbonOrdinaryAsymLowerHHExit.lean` in the nonspanning-zero two-tail sector
(phases `(s,t)` with `s < w`, `0 < t`, bundled as `TwoTailSector`); declarations are renamed with a
`tt_` prefix.
-/

/-!
# The lower-only HH exit

The lower-only attachment-(a) exit of the ordinary one-tail case with an asymmetric pair, proved
from the chain: the source data, the mate's zero references, the live and zero reference words, and
the zero upper defects.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction

/-- **The lower-only HH exit.** -/
theorem tt_ordinary_one_tail_lowerHH_exit : tt_RibbonOrdinaryOneTailLowerHHExit :=
  tt_ordinary_one_tail_lowerHH_exit_of_zero_words
    (fun H χ s t N hχ hH hEq hI hW hHH hph hTT j hj hjM hAs hNF hNH _ α r ZF hF Zm hα hr hdec hsum
        hKB U x y hU hUw hcal k hk hkM hb0 hb1 c hc =>
      tt_zero_pin_words hχ hW hHH hI hH hEq hph hTT hTT.1 hNF hNH hj hjM hAs α hα r hr ZF hF hdec Zm hsum
        hKB U x y hU hUw hcal hk hkM hb0 hb1 c hc)

end SkewRestorationBash
