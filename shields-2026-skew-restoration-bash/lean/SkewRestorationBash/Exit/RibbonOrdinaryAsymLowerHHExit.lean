/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymZeroWire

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
theorem ordinary_one_tail_lowerHH_exit : RibbonOrdinaryOneTailLowerHHExit :=
  ordinary_one_tail_lowerHH_exit_of_zero_words
    (fun H χ s N hχ hH hEq hI hW hHH hph hshort j hj hjM hAs hNF hNH _ α r ZF hF Zm hα hr hdec hsum
        hKB U x y hU hUw hcal k hk hkM hb0 hb1 c hc =>
      zero_pin_words hχ hW hHH hI hH hEq hph hshort hNF hNH hj hjM hAs α hα r hr ZF hF hdec Zm hsum
        hKB U x y hU hUw hcal hk hkM hb0 hb1 c hc)

end SkewRestorationBash
