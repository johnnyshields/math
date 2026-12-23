/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TwoTailSplitEqCases

/-!
# The wide equal-start mark, as a named statement

The paper's middle-window argument runs on the `M + 1` grid `0 ≤ j ≤ M` of the middle blocks, caps
included, so its conclusion is wider than `tts_SplitZeroMarkEqual`, which compares the pins
`1 ≤ j, k < M` only.  `TtsSplitZeroMarkEqualWide` states the wider conclusion on the middle block
`J × J` (`w - cf < x ≤ y < cf`), with the cap window `j = 0` admitted.  It is a statement only, not
a theorem, and is not asserted to hold until its data is re-derived.

What is carried over from the interior route: the greatest-offset engine is generic in the family of
windows; the shape and the exclusion at `d = w - cf` are proved for the family `p + j p`
(`tts_eq_marked_shape`, `tts_eq_marked_exclusion2`).  What must be re-derived for the family
`j p`, `0 ≤ j < M`, restricted to `J`: (a) the source windows at the cap and at the pins agree on
`J × J` (the source increments bound the support of the cap-to-pin difference at offset `d` but do
not give vanishing there); (b) the traces for the shifted family.  Of the two cuts of a window, the
cut after it holds at the cap (the grid cut at `w + 1`) and the cut before it is vacuous at position
`0`; what the double-residue traces use beyond the cuts is that the window start is positive
(`0 < a`), which fails at the cap, whose window contains the unit raw `h_0 = 1`.  So the half of the
traces that avoids the unit raw is available and the half that differentiates it is not.

The trailing block `x ≥ c` of the cap against pin 1 is not a mark statement; it is obtained from the
residue on the terminal component of the cap.

Sorry-free (the file contains a definition only).
-/

namespace SkewRestorationBash

open SkewGluing

/-- **The wide mark at equal reader starts.**  The bands of the mate in both readings at the cap
(`j = 0`) and at every pin agree on the middle block `J × J`. -/
def TtsSplitZeroMarkEqualWide : Prop :=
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
    ∀ (σ : Bool) (j k : ℕ), j < span χ.D → k < span χ.D →
      ∀ x y : Fin (χ.ω.width + 1), χ.ω.width - cf.val < x.val → x ≤ y → y.val < cf.val →
        oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width j x y =
          oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width k x y

end SkewRestorationBash
