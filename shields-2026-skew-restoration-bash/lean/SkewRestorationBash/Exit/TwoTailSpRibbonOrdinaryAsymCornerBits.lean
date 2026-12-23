/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymCornerBits
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSectorSp
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailLiveCornerBits
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpanningCalibration
import SkewRestorationBash.Exit.TwoTailSpRibbonOrdinaryAsymChain

/-!
TODO-COPIED: mechanical TwoTail copy of `Exit/RibbonOrdinaryAsymCornerBits.lean` in the nonspanning-zero two-tail sector
(phases `(s,t)` with `s < w`, `0 < t`, bundled as `TwoTailSectorSp`); declarations are renamed with a
`tt_` prefix.
-/

/-!
# Bits read from the top corners of the marked bands

The bit of a reading at an interior pin is whether the top corner of its marked band is occupied.
The original top inventory says the mate's corner pair is the source's, in the same or the
opposite order, so the mate's corner bits match the source's corner bits.  What this does not
supply is the identification of the source's corner bits with `ordinarySourceLiveBit` and the
value of an occupied corner; those are stated as propositions.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing
open SkewCoframeRigidity.Coframe (CohField)

/-- The mate's corner bits match the source's at every interior pin. -/
theorem tts_ordinary_cornerBits_match (W : Diagram) {F H : Diagram} {N M p w : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hs : cellSchur F = cellSchur H)
    (hNF : span F = N + 1) (hNH : span H = N + 1) (hN : N + 1 = M * p + w) (hw : 0 < w)
    (hp : w < p)
    (cf : OrdinaryRibbonGridCuts F M p w) (cfr : OrdinaryRibbonGridCuts (rotate F) M p w)
    (ch : OrdinaryRibbonGridCuts H M p w) (chr : OrdinaryRibbonGridCuts (rotate H) M p w) :
    OrdinaryBitPairsMatch M (ttReadingCornerBits W (oneTailOriginalRead H hH hNH) p w)
      (ttReadingCornerBits W (oneTailOriginalRead F hF hNF) p w) := by
  intro k hk hkM
  have h := ordinary_one_tail_original_top_inventory hF hH hs hNF hNH hN hw hp cf cfr ch chr hk hkM
  dsimp only at h
  unfold ttReadingCornerBits ttCornerBit
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · left
    intro σ
    cases σ <;> simp only [h0, h1]
  · right
    intro σ
    cases σ <;> simp only [h0, h1, Bool.not_false, Bool.not_true]

end SkewRestorationBash
