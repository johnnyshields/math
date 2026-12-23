/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TwoTailSplitEqMarkedReduce
import SkewRestorationBash.Exit.LiveSiteGradient

/-!
# The stationarity of the interior bands at equal starts with a common end prime

The case `¬ TtsEndDistinct` of `tts_SplitZeroMarkEqual`.  With coinciding end primes the two mate
corners at the offset `d = w - cf` carry the same prime in both readings, so the owner argument of
the distinct case gives nothing at `d`: the corner difference is regular at every prime
(`tts_eq_corner_regular`) and the gradient sum vanishes at `d`.  What remains is the paper's
same-prime branch of `rs:equal-end-middle` ("The original middle-window response").

## What the literal entrances show

`scripts/check_same_prime_branches.py` computes the gradient sum `G` exactly on every literal
equal-start entrance of span 11, period 6, width 5 (14 entrances, mate `H = F`).  Both branches of
`TtsEqMarkedSameData` occur at same-prime entrances: 8 of the 10 have `G = 0` on `[0, w]`; 2 have
greatest nonzero index `b = 1 < d = 2`.  And at all 14, for `q ≥ 1`, the first-row difference of the
two pin windows is the cap log-gradient `capLogGradient` of the two actual caps: this is
`TtsEqMarkedLink`.

## The marked-window variant of `BalancedChangingPrimeBirth` (step list, not built)

Aim: `BalancedOffsetExcluded (ttsMarkedFamily …) (span D - 1) b` for the greatest nonzero index
`b > 0` of `grad = capLogGradient`.  The balanced chain proves the corresponding exclusion for the
private windows (`balanced_cap_gradient_excluded` from `BalancedChangingPrimeBirth`); the steps for
the marked windows are:

* (S3) identify `grad q = capLogGradient q` for `q ≥ 1` (`TtsEqMarkedLink`, which is the `hlink`
  premise of `balanced_cap_gradient_excluded` at every index), and exclude the greatest index `0` by
  the Euler identity `capLogGradient_zero_of_pos_zero` (the two actual caps have equal rank).
* (S6) a nonzero entry of an adjacent marked change at the offset `b` is a pole at a connected prime
  `P` of span `b` (`entry_eq_of_regular_at_components`: an offset-`b` entry that is regular at every
  selected prime vanishes); the residue at `P` yields placed copies of `P` in the two mate readings
  and the orientation of the greater count (`placedCount`, `placedBit`, as in
  `balanced_excess_false_of_placed`), with the first marked window exceeding the common native
  count.
* (S7) the product birth: the placed copies sit at positions with total at most `(c - 1 - b) +
  (B - b) = w - 2 b - 1`, against the source, whose pole order is at most `r + n` below `w - b`
  (`MixedSourceBirthWindows` with `privateMinus = []`, later lists starting at `w - b`; the engine
  `balanced_excess_false_of_placed` has the cutoff `p + w - b` with `w < p`, so it does not apply
  verbatim and its generalization to the marked cutoff `w - b` is the content of this step).

Sorry-free (definitions and one reduction).
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod
open SkewCoframeRigidity.Coframe (CohField)

/-- **The first-row link of the marked gradient to the cap log-gradient.**  At every index
`1 ≤ q ≤ w` the stride-one connection difference of the mate is the log-gradient of the ratio of the
determinants of its two actual caps.  Verified exactly on the 14 literal entrances of
`scripts/check_same_prime_branches.py`.  Not asserted as a theorem here. -/
def TtsEqMarkedLink (H : Diagram) (hH : IsConnectedSkew H) {N : ℕ} (hNH : span H = N + 1)
    (p w : ℕ) (hd₀ : HasPhysicalSquareCutBefore H (w + 1))
    (hd₁ : HasPhysicalSquareCutBefore (rotate H) (w + 1)) : Prop :=
  ∀ (q : ℕ) (hq1 : 1 ≤ q) (hqw : q ≤ w),
    noTailConnection (oneTailOriginalRead H hH hNH false) (1 * p) q 0 -
        noTailConnection (oneTailOriginalRead H hH hNH true) (1 * p) q 0 =
      capLogGradient (OneTailActualCap.ofCut H w hd₀).physicalBoard
        (OneTailActualCap.ofCut (rotate H) w hd₁).physicalBoard ⟨q, by omega⟩

/-- **The open statement of the same-prime branch.**  For every equal-start entrance whose end
primes coincide, either the gradient sum vanishes on the whole width, or it has a greatest nonzero
index `b` (below the owner span `d`, since `G d = 0` there) at which a change of the marked windows
is excluded.  Both alternatives occur at literal entrances (8 of 10, and 2 of 10 with `b = 1 < d =
2`; `scripts/check_same_prime_branches.py`), so neither can be dropped. -/
def TtsEqMarkedSameData : Prop :=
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
    (∀ q, q ≤ χ.ω.width → TtsMarkedGradSum H hH hNH χ.ω.period.toNat (span χ.D) q = 0) ∨
      ∃ b : ℕ, b ≤ χ.ω.width ∧
        TtsMarkedShape (TtsMarkedGradSum H hH hNH χ.ω.period.toNat (span χ.D)) b ∧
        BalancedOffsetExcluded
          (ttsMarkedFamily H hH hNH χ.ω.period.toNat χ.ω.width) (span χ.D - 1) b

set_option maxHeartbeats 3200000 in
-- The proof assembles the source constancy and the two alternatives in one context.
/-- **The same-prime equal-start stationarity from the open statement.** -/
theorem tts_splitZeroMarkEqualSame_of_sameData (hdata : TtsEqMarkedSameData) :
    tts_SplitZeroMarkEqualSame := by
  intro H χ N s t hχ hW hHH hI hH hs hph hTT hNF hNH hz0 hz1 hcut hcutr cf ct hcf hct htf hst hq
    hcuts hD
  classical
  have hF : IsConnectedSkew (χ.ω.compose χ.D) := isConnectedSkew_of_isSourceMinimal hχ
  have hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false).top
  obtain ⟨hTT0, ht0, hTT2⟩ := hTT
  have hsrc := tts_split_source_marked_const hχ hW hHH hI hph ht0 hF hNF hFTop hz0 hcuts
  rcases hdata H χ N s t hχ hW hHH hI hH hs hph ⟨hTT0, ht0, hTT2⟩ hNF hNH hz0 hz1 hcut hcutr cf ct
      hcf hct htf hst hq hcuts hD with hzero | ⟨b, hbw, hshape, hexcl⟩
  · exact tts_marked_stationary_of_zero hχ hW hI hF hNF hH hs hNH hsrc hzero
  · exact tts_marked_stationary_of_shape hχ hW hI hF hNF hH hs hNH hsrc hbw hshape hexcl

end SkewRestorationBash
