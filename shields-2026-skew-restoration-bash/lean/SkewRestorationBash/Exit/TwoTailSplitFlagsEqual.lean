/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TwoTailSplitTrailFlags

/-!
# The flag moves of the equal-prime split zero, from the middle block

The window of each mate reading at the first interior pin agrees with the cap on `x ≤ B` (the
end flags), on `c ≤ x ≤ w` (the trailing end block, `tts_EqTrailFlags`), and the remaining part,
the middle `B < x < c`, is the single premise `TtsEqMiddleFlags`.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction

/-- **The middle block of the pin window against the cap.**  For `B = width − cf.val`, the rows
and columns of the pin-1 window of each reading of the mate agree with those of the cap on
`B < x < cf.val`.  This is the part of the equal-end argument that the middle mark supplies; the
leading block `x ≤ B` is `tts_split_end_flags` and the trailing block `cf.val ≤ x ≤ width` is
`tts_EqTrailFlags`. -/
def TtsEqMiddleFlags : Prop :=
  ∀ (H : Diagram) (χ : Chart) (N : ℕ) (s t : ℤ),
    χ.IsSourceMinimal (χ.ω.compose χ.D) → χ.ω.W.Nonempty → χ.ω.case = .a →
    SkewRibbonPeriod.interior χ.D = ∅ → ∀ (hH : IsConnectedSkew H),
    cellSchur (χ.ω.compose χ.D) = cellSchur H → χ.ω.IsPhases s t → TwoTailSector χ.ω s t →
    span (χ.ω.compose χ.D) = N + 1 → ∀ (hNH : span H = N + 1),
    (∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false) →
    (∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit (rotate χ.D) j = false) →
    ∀ (hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
      (hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1))
      (cf ct : Fin (χ.ω.width + 1)),
    BlockCorner.ReaderStart (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut) cf →
    BlockCorner.ReaderStart (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr)
      ct →
    t < (cf.val : ℤ) → (χ.ω.width : ℤ) - s < ct.val → cf.val = ct.val →
    TtsSplitCuts χ cf ct →
    (¬ ∀ (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF' : span (χ.ω.compose χ.D) = N + 1),
      TtsEndDistinct χ hF hNF' cf.val) →
    ∀ (σ : Bool) (x : ℕ), χ.ω.width - cf.val < x → x < cf.val →
      (Xw (oneTailOriginalRead H hH hNH σ).diagram ((1 * χ.ω.period.toNat + x : ℕ) : ℤ) = 1 ↔
        Xw (oneTailOriginalRead H hH hNH σ).diagram (x : ℤ) = 1) ∧
      (Yw (oneTailOriginalRead H hH hNH σ).diagram ((1 * χ.ω.period.toNat + x : ℕ) : ℤ) = 1 ↔
        Yw (oneTailOriginalRead H hH hNH σ).diagram (x : ℤ) = 1)

/-- The outer block is the middle block and the trailing block. -/
theorem tts_EqOuterFlags_of_middle (h : TtsEqMiddleFlags) : TtsEqOuterFlags := by
  intro H χ N s t hχ hW hHH hI hH hs hph hTT hNF hNH hz0 hz1 hcut hcutr cf ct hcf hct htf hst hcc
    hcuts hnd σ x hx hxw
  by_cases hxc : x < cf.val
  · exact h H χ N s t hχ hW hHH hI hH hs hph hTT hNF hNH hz0 hz1 hcut hcutr cf ct hcf hct htf hst
      hcc hcuts hnd σ x hx hxc
  · exact tts_EqTrailFlags H χ N s t hχ hW hHH hI hH hs hph hTT hNF hNH hz0 hz1 hcut hcutr cf ct
      hcf hct htf hst hcc hcuts hnd σ x (by omega) hxw

/-- **The flag moves at an equal-start split-zero entrance whose end primes coincide, from the
middle block.** -/
theorem tts_SplitZeroFlagsEqualSame_of_middle (h : TtsEqMiddleFlags) :
    tts_SplitZeroFlagsEqualSame :=
  tts_SplitZeroFlagsEqualSame_of_outer (tts_EqOuterFlags_of_middle h)

end SkewRestorationBash
