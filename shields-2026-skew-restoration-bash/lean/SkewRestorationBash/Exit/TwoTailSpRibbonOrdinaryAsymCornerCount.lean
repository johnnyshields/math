/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymCornerCount
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSectorSp
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailLiveCornerBits
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpanningCalibration
import SkewRestorationBash.Exit.TwoTailSpRibbonOrdinaryAsymCornerBits

/-!
TODO-COPIED: mechanical TwoTail copy of `Exit/RibbonOrdinaryAsymCornerCount.lean` in the nonspanning-zero two-tail sector
(phases `(s,t)` with `s < w`, `0 < t`, bundled as `TwoTailSectorSp`); declarations are renamed with a
`tt_` prefix.
-/

/-!
# The number of occupied corners at a pin

If the mate's corner bits at a pin equal the source's, in the same or the reversed order, the
number of occupied mate corners is the number of occupied source corners.
-/

namespace SkewRestorationBash

variable (W : SkewGluing.Diagram)
include W

open Classical in
/-- The number of occupied mate corners at the pin `k` is the number of occupied source corners. -/
theorem tts_corner_card_eq {n n' : ℕ} (read : Bool → NoTailRead n) (readF : Bool → NoTailRead n')
    (p w M k : ℕ) (hk : 0 < k) (hkM : k < M)
    (hm : OrdinaryBitPairsMatch M (ttReadingCornerBits W read p w) (ttReadingCornerBits W readF p w)) :
    (Finset.univ.filter fun σ : Bool => ttCornerBit W (read σ) p w k = true).card =
      (if ttCornerBit W (readF false) p w k = true then 1 else 0) +
        (if ttCornerBit W (readF true) p w k = true then 1 else 0) := by
  have h := card_true_of_bit_match (fun σ => ttCornerBit W (read σ) p w k)
    (fun σ => ttCornerBit W (readF σ) p w k) (hm k hk hkM)
  have e : (Finset.univ.filter fun σ : Bool => ttCornerBit W (read σ) p w k = true) =
      Finset.univ.filter fun σ : Bool => ttCornerBit W (read σ) p w k = true := by
    ext σ
    simp [ttCornerBit]
  rw [e]
  exact h

end SkewRestorationBash
