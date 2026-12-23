/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TwoTailSplitLowerExit
import SkewRestorationBash.Exit.TwoTailSplitMarkExit
import SkewRestorationBash.Exit.TwoTailSplitEqOwnerData

/-!
# The equal-start case split by the two end primes

The equal-start statements `tts_SplitZeroLowerEqual` and `tts_SplitZeroMarkEqual` split according to
whether the two end primes coincide.  `TtsEndDistinct` says that no connected diagram has its Schur
function placed at the corner `(c, w)` of both source reads.  The `...Distinct` statements are the
equal-start statements under that hypothesis, and the `...Same` statements are the equal-start
statements under its negation, which is the same-prime case.

The strictly lower change statements are not consumed on the equal-case path, which needs the flag
moves and the stationarity of the interior bands directly; the stationarity statements are.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction

/-- **The strictly lower change at an equal-start entrance whose end primes are distinct.** It is not consumed on the equal-case path: the flag moves and the stationarity of the interior bands are stated directly there (`tts_SplitZeroFlagsEqual`, `tts_SplitZeroMarkEqual`). -/
def tts_SplitZeroLowerEqualDistinct : Prop :=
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
    (∀ (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF' : span (χ.ω.compose χ.D) = N + 1),
       TtsEndDistinct χ hF hNF' cf.val) →
    ∀ (σ : Bool) (i j : Fin (χ.ω.width + 1)), i ≠ 0 → i ≤ j →
      (oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width 1 -
        oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width 0) i j = 0

/-- **The strictly lower change at an equal-start entrance whose end primes coincide.** It is not consumed on the equal-case path: the flag moves and the stationarity of the interior bands are stated directly there (`tts_SplitZeroFlagsEqual`, `tts_SplitZeroMarkEqual`). -/
def tts_SplitZeroLowerEqualSame : Prop :=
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
    ∀ (σ : Bool) (i j : Fin (χ.ω.width + 1)), i ≠ 0 → i ≤ j →
      (oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width 1 -
        oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width 0) i j = 0

/-- **The stationarity of the interior bands at an equal-start entrance whose end primes are
distinct.** -/
def tts_SplitZeroMarkEqualDistinct : Prop :=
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
    (∀ (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF' : span (χ.ω.compose χ.D) = N + 1),
       TtsEndDistinct χ hF hNF' cf.val) →
    ∀ (σ : Bool) (j k : ℕ), 0 < j → j < span χ.D → 0 < k → k < span χ.D →
      ∀ x y : Fin (χ.ω.width + 1), x ≤ y →
        oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width j x y =
          oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width k x y

/-- **The stationarity of the interior bands at an equal-start entrance whose end primes
coincide.** -/
def tts_SplitZeroMarkEqualSame : Prop :=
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
    ∀ (σ : Bool) (j k : ℕ), 0 < j → j < span χ.D → 0 < k → k < span χ.D →
      ∀ x y : Fin (χ.ω.width + 1), x ≤ y →
        oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width j x y =
          oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width k x y

/-- **The equal-start strictly lower change from the distinct-prime and the same-prime cases.** It is not consumed on the equal-case path: the flag moves and the stationarity of the interior bands are stated directly there (`tts_SplitZeroFlagsEqual`, `tts_SplitZeroMarkEqual`). -/
theorem tts_splitZeroLowerEqual_of_cases (hd : tts_SplitZeroLowerEqualDistinct)
    (hs : tts_SplitZeroLowerEqualSame) : tts_SplitZeroLowerEqual := by
  intro H χ N s t hχ hW hHH hI hH hs' hph hTT hNF hNH hz0 hz1 hcut hcutr cf ct hcf hct htf hst hq
    hS
  by_cases hD : ∀ (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF' : span (χ.ω.compose χ.D) = N + 1),
      TtsEndDistinct χ hF hNF' cf.val
  · exact hd H χ N s t hχ hW hHH hI hH hs' hph hTT hNF hNH hz0 hz1 hcut hcutr cf ct hcf hct htf hst
      hq hS hD
  · exact hs H χ N s t hχ hW hHH hI hH hs' hph hTT hNF hNH hz0 hz1 hcut hcutr cf ct hcf hct htf hst
      hq hS hD

/-- **The equal-start stationarity from the distinct-prime and the same-prime cases.** -/
theorem tts_splitZeroMarkEqual_of_cases (hd : tts_SplitZeroMarkEqualDistinct)
    (hs : tts_SplitZeroMarkEqualSame) : tts_SplitZeroMarkEqual := by
  intro H χ N s t hχ hW hHH hI hH hs' hph hTT hNF hNH hz0 hz1 hcut hcutr cf ct hcf hct htf hst hq
    hS
  by_cases hD : ∀ (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF' : span (χ.ω.compose χ.D) = N + 1),
      TtsEndDistinct χ hF hNF' cf.val
  · exact hd H χ N s t hχ hW hHH hI hH hs' hph hTT hNF hNH hz0 hz1 hcut hcutr cf ct hcf hct htf hst
      hq hS hD
  · exact hs H χ N s t hχ hW hHH hI hH hs' hph hTT hNF hNH hz0 hz1 hcut hcutr cf ct hcf hct htf hst
      hq hS hD

end SkewRestorationBash
