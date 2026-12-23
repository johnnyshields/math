/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymCornerBits

/-!
# The other reading of the mate has no corner at an asymmetric pin

The mate's corner bits at a pin are the source's, in the same or the reversed order, and the
source's two bits differ at an asymmetric pin.  So when one reading of the mate has an occupied
corner, the other has none.
-/

namespace SkewRestorationBash

open SkewGluing

/-- At an asymmetric pin exactly one reading of the mate has an occupied top corner. -/
theorem mate_other_corner_zero {F H D : Diagram} {N M p w j : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hs : cellSchur F = cellSchur H)
    (hNF : span F = N + 1) (hNH : span H = N + 1) (hN : N + 1 = M * p + w) (hw : 0 < w)
    (hp : w < p)
    (cf : OrdinaryRibbonGridCuts F M p w) (cfr : OrdinaryRibbonGridCuts (rotate F) M p w)
    (ch : OrdinaryRibbonGridCuts H M p w) (chr : OrdinaryRibbonGridCuts (rotate H) M p w)
    (hSrc : SourceCornerBitsAreLive F D hF hNF p w M) (hj : 0 < j) (hjM : j < M)
    (hAs : ordinarySourceLiveBit D j ≠ ordinarySourceLiveBit (rotate D) j) (σ : Bool)
    (hlive : oneTailBand (oneTailOriginalRead H hH hNH σ) p w j 0 (Fin.last w) ≠ 0) :
    oneTailBand (oneTailOriginalRead H hH hNH (!σ)) p w j 0 (Fin.last w) = 0 := by
  have hm := ordinary_cornerBits_match hF hH hs hNF hNH hN hw hp cf cfr ch chr j hj hjM
  have hs0 := hSrc false j hj hjM
  have hs1 := hSrc true j hj hjM
  have hne : readingCornerBits (oneTailOriginalRead F hF hNF) p w false j ≠
      readingCornerBits (oneTailOriginalRead F hF hNF) p w true j := by
    rw [hs0, hs1]
    simpa [sourceBits] using hAs
  have hbσ : readingCornerBits (oneTailOriginalRead H hH hNH) p w σ j = true := by
    simp only [readingCornerBits, cornerBit]
    exact decide_eq_true hlive
  have hdiff : readingCornerBits (oneTailOriginalRead H hH hNH) p w false j ≠
      readingCornerBits (oneTailOriginalRead H hH hNH) p w true j := by
    rcases hm with h | h
    · rw [h false, h true]; exact hne
    · rw [h false, h true]
      simp only [Bool.not_false, Bool.not_true]
      exact hne.symm
  have hb : readingCornerBits (oneTailOriginalRead H hH hNH) p w (!σ) j = false := by
    cases σ
    · simp only [Bool.not_false]
      cases h : readingCornerBits (oneTailOriginalRead H hH hNH) p w true j
      · rfl
      · exact absurd (hbσ.trans h.symm) hdiff
    · simp only [Bool.not_true]
      cases h : readingCornerBits (oneTailOriginalRead H hH hNH) p w false j
      · rfl
      · exact absurd (h.trans hbσ.symm) hdiff
  simp only [readingCornerBits, cornerBit] at hb
  exact not_not.mp (of_decide_eq_false hb)

end SkewRestorationBash
