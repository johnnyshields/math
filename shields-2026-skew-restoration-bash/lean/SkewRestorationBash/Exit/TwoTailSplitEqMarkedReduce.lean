/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TwoTailSplitEqMarkedBias
import SkewRestorationBash.Exit.TwoTailSplitEqCases

/-!
# The equal-start stationarity from the gradient shape and the exclusion at its greatest index

At any reader starts, the stationarity of the interior bands follows from three inputs:

* the marked bias and its vanishing above the width, which are definitional
  (`tts_marked_bias_exists`);
* the shape of the sum `G` of the two outer-stride first-row connection differences, namely that
  `G` vanishes above an index `d ≤ w` and does not vanish at `d` (`TtsMarkedShape`);
* the exclusion of a change of the marked windows at the offset `d`.

The shape and the exclusion are the two genuinely open inputs at equal reader starts.  At unequal
starts, `d = w - cf` and both are proved by `mixed_marked_connection_data` (the shape, inside
`tts_split_marked_gradient_of_excluded_forward` and `_turned`) and `tts_split_marked_exclusion`
(the exclusion).  `TtsEqMarkedData` states the pair for every equal-start entrance, and
`tts_splitZeroMarkEqual_of_data` derives `tts_SplitZeroMarkEqual` from it for the distinct-prime
and the same-prime subcase at once.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod
open SkewCoframeRigidity.Coframe (CohField)

/-- The sum of the two outer-stride first-row connection differences of the mate (twice the
marked gradient). -/
noncomputable def TtsMarkedGradSum (H : Diagram) (hH : IsConnectedSkew H) {N : ℕ}
    (hNH : span H = N + 1) (p M q : ℕ) : CohField :=
  (noTailConnection (oneTailOriginalRead H hH hNH false) (1 * p) q 0 -
      noTailConnection (oneTailOriginalRead H hH hNH true) (1 * p) q 0) +
    (noTailConnection (oneTailOriginalRead H hH hNH false) ((M - 1 - 1) * p) q 0 -
      noTailConnection (oneTailOriginalRead H hH hNH true) ((M - 1 - 1) * p) q 0)

/-- **The shape of the marked gradient sum.**  It vanishes above the index `d` and does not
vanish at `d`, so `d` is its greatest nonzero index. -/
def TtsMarkedShape (G : ℕ → CohField) (d : ℕ) : Prop :=
  (∀ q, d < q → G q = 0) ∧ G d ≠ 0

/-- **The marked windows of the mate.** -/
noncomputable def ttsMarkedFamily (H : Diagram) (hH : IsConnectedSkew H) {N : ℕ}
    (hNH : span H = N + 1) (p w : ℕ) (j : ℕ) :=
  noTailWindow (oneTailOriginalRead H hH hNH false) (p + j * p) (w + 1)

/-- **The stationarity of the interior bands from the shape and the exclusion at the greatest
index.**  No hypothesis on the reader starts. -/
theorem tts_marked_stationary_of_shape {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hsrc : TtsSourceMarkedConst χ hF hNF)
    {d : ℕ} (hdw : d ≤ χ.ω.width)
    (hshape : TtsMarkedShape (TtsMarkedGradSum H hH hNH χ.ω.period.toNat (span χ.D)) d)
    (hexcl : BalancedOffsetExcluded
      (ttsMarkedFamily H hH hNH χ.ω.period.toNat χ.ω.width) (span χ.D - 1) d) :
    ∀ (σ : Bool) (j k : ℕ), 0 < j → j < span χ.D → 0 < k → k < span χ.D →
      ∀ x y : Fin (χ.ω.width + 1), x ≤ y →
        oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width j x y =
          oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width k x y := by
  classical
  obtain ⟨grad, hBias, hgz⟩ := tts_marked_bias_exists hχ hW hI hH hs hNH
  have hG : ∀ q, TtsMarkedGradSum H hH hNH χ.ω.period.toNat (span χ.D) q = 2 * grad q :=
    fun q => hBias q
  refine tts_split_marked_stationary_of_gradient hχ hW hI hF hNF hH hs hNH grad hBias hgz ?_ hsrc
  intro B hB hne habove
  have hBd : B = d := by
    by_contra hBd
    rcases lt_or_gt_of_ne hBd with hlt | hgt
    · apply hshape.2
      rw [hG d, habove d hlt, mul_zero]
    · apply hne
      have h0 := hshape.1 B hgt
      rw [hG B] at h0
      rcases mul_eq_zero.mp h0 with h2 | h2
      · exact absurd h2 two_ne_zero
      · exact h2
  subst hBd
  exact hexcl

/-- **The stationarity of the interior bands when the gradient sum vanishes on the whole width.**
No exclusion is needed: the greatest-offset argument has nothing to exclude.  No hypothesis on the
reader starts. -/
theorem tts_marked_stationary_of_zero {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hsrc : TtsSourceMarkedConst χ hF hNF)
    (hzero : ∀ q, q ≤ χ.ω.width →
      TtsMarkedGradSum H hH hNH χ.ω.period.toNat (span χ.D) q = 0) :
    ∀ (σ : Bool) (j k : ℕ), 0 < j → j < span χ.D → 0 < k → k < span χ.D →
      ∀ x y : Fin (χ.ω.width + 1), x ≤ y →
        oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width j x y =
          oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width k x y := by
  classical
  obtain ⟨grad, hBias, hgz⟩ := tts_marked_bias_exists hχ hW hI hH hs hNH
  refine tts_split_marked_stationary_of_gradient hχ hW hI hF hNF hH hs hNH grad hBias hgz ?_ hsrc
  intro B hB hne habove
  exfalso
  apply hne
  have h0 := hzero B hB
  have hG : TtsMarkedGradSum H hH hNH χ.ω.period.toNat (span χ.D) B = 2 * grad B := hBias B
  rw [hG] at h0
  rcases mul_eq_zero.mp h0 with h2 | h2
  · exact absurd h2 two_ne_zero
  · exact h2

/-- **The open inputs at equal reader starts.**  For every equal-start split-zero entrance, either
the gradient sum vanishes on the whole width (no drift to exclude; this is the constant lead-ratio
case of the paper), or there is an index `d ≤ w` at which it has its greatest nonzero index, and
the exclusion of a change of the marked windows there.  At unequal starts this holds with
`d = w - cf` by the strict chain; at equal starts it is the paper's middle-window pole-birth
statement. -/
def TtsEqMarkedData : Prop :=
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
    (∀ q, q ≤ χ.ω.width → TtsMarkedGradSum H hH hNH χ.ω.period.toNat (span χ.D) q = 0) ∨
      ∃ d : ℕ, d ≤ χ.ω.width ∧
        TtsMarkedShape (TtsMarkedGradSum H hH hNH χ.ω.period.toNat (span χ.D)) d ∧
        BalancedOffsetExcluded
          (ttsMarkedFamily H hH hNH χ.ω.period.toNat χ.ω.width) (span χ.D - 1) d

/-- **The equal-start stationarity from the shape and the exclusion**, for the distinct-prime and
the same-prime subcase at once. -/
theorem tts_splitZeroMarkEqual_of_data (hdata : TtsEqMarkedData) : tts_SplitZeroMarkEqual := by
  intro H χ N s t hχ hW hHH hI hH hs hph hTT hNF hNH hz0 hz1 hcut hcutr cf ct hcf hct htf hst hq
    hcuts
  classical
  rcases hdata H χ N s t hχ hW hHH hI hH hs hph hTT hNF hNH hz0 hz1
    hcut hcutr cf ct hcf hct htf hst hq hcuts with hzero | ⟨d, hdw, hshape, hexcl⟩
  · obtain ⟨-, ht0, -⟩ := hTT
    have hF : IsConnectedSkew (χ.ω.compose χ.D) := isConnectedSkew_of_isSourceMinimal hχ
    have hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
      (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false).top
    have hsrc := tts_split_source_marked_const hχ hW hHH hI hph ht0 hF hNF hFTop hz0 hcuts
    exact tts_marked_stationary_of_zero hχ hW hI hF hNF hH hs hNH hsrc hzero
  have hF : IsConnectedSkew (χ.ω.compose χ.D) := isConnectedSkew_of_isSourceMinimal hχ
  obtain ⟨-, ht0, -⟩ := hTT
  have hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false).top
  have hsrc := tts_split_source_marked_const hχ hW hHH hI hph ht0 hF hNF hFTop hz0 hcuts
  exact tts_marked_stationary_of_shape hχ hW hI hF hNF hH hs hNH hsrc hdw hshape hexcl

end SkewRestorationBash
