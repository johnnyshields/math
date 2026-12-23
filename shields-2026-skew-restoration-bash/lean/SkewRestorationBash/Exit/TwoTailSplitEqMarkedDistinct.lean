/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TwoTailSplitEqMarkedShape
import SkewRestorationBash.Exit.TwoTailSplitEqMarkedExclusion
import SkewRestorationBash.Exit.TwoTailSplitEqCornerRegular
import SkewRestorationBash.Exit.TwoTailSplitEqPolarity

/-!
# The stationarity of the interior bands at equal reader starts with distinct end primes

The two end primes `U` (forward cap) and `U'` (turned cap) of span `d = w - cf` each have constant
occupancy over the interior sites (`tts_eq_polarity_forward`, `tts_eq_polarity_turned`), and the
corner entry of the first-window difference is regular at every other prime
(`tts_eq_corner_regular`).  The two-owner exclusion (`tts_eq_marked_exclusion2`) therefore gives the
exclusion at the offset `d`, and `tts_splitZeroMarkEqualDistinct_of_excluded` the stationarity.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod

set_option maxHeartbeats 3200000 in
-- The proof assembles both owner primes, the corner regularity and the exclusion.
/-- **The exclusion of a change of the marked windows at the offset `d`, equal starts with distinct
end primes.** -/
theorem tts_eq_excluded_distinct : TtsEqExcludedDistinct := by
  intro H χ N s t hχ hW hHH hI hH hs hph hTT hNF hNH hz0 hz1 hcut hcutr cf ct hcf hct htf hst hq
    hcuts hD hM3
  classical
  have hF : IsConnectedSkew (χ.ω.compose χ.D) := isConnectedSkew_of_isSourceMinimal hχ
  have hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false).top
  have hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (oneTailOriginalRead H hH hNH false).top
  obtain ⟨hs0', ht0, hnon'⟩ := hTT
  have hsrc := tts_split_source_marked_const hχ hW hHH hI hph ht0 hF hNF hFTop hz0 hcuts
  have hDF := hD hF hNF
  have hDT : TtsEndDistinct χ hF hNF ct.val := by rw [← hq]; exact hDF
  obtain ⟨U, hU, hcN, hwN, hspanU, hprime, hint⟩ := tts_eq_polarity_forward hχ hW hHH hI hph ht0 hF
    hNF hFTop hH hs hNH hz0 hcut hcutr hcf hct htf hst hq hcuts hDF hHTop
  obtain ⟨U', hU', hcN', hwN', hspanU', hprime', hint'⟩ := tts_eq_polarity_turned hχ hW hHH hI hph
    ht0 hF hNF hFTop hH hs hNH hz0 hcut hcutr hcf hct htf hst hq hcuts hDT hHTop
  have hcf0 := hcf.pos
  have hcfw := hcf.lt
  have hspanU'' : span U' = χ.ω.width - cf.val := by rw [hspanU']; omega
  exact tts_eq_marked_exclusion2 hχ hW hI hF hNF hH hs hNH hsrc (d := χ.ω.width - cf.val)
    (by omega) (by omega) U hU hspanU hint U' hU' hspanU'' (by rw [← hq] at hint'; exact hint')
    (tts_eq_corner_regular hχ hW hHH hI hph ht0 hF hNF hFTop hH hs hNH hHTop hz0 hcut hcutr hcf hct
      htf hst hq hcuts U hU hcN hwN hspanU hprime U' hU' hcN' hspanU' hprime')

/-- **The stationarity of the interior bands at an equal-start entrance whose end primes are
distinct.** -/
theorem tts_splitZeroMarkEqualDistinct : tts_SplitZeroMarkEqualDistinct :=
  tts_splitZeroMarkEqualDistinct_of_excluded tts_eq_excluded_distinct

end SkewRestorationBash
