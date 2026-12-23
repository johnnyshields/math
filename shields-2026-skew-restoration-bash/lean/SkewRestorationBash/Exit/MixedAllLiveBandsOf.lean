/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedMarkedStationaryLive
import SkewRestorationBash.Exit.MixedAllLiveReturn

/-!
# The band statements of the all-live shape from the gradient exclusion and the upper agreement

`MixedAllLiveBands` (stationarity of the turned band, equality of the interior bands, upper agreement
of the first two bands) is reduced to two statements: the exclusion of a change at the greatest index
of the outer-stride gradient (`MixedAllLiveGradient`, the energy argument at the live pole) and the
upper agreement of the first two forward bands (`MixedAllLiveUpper`).  The stationarity statements
follow from the gradient by the greatest-offset argument (`mixed_c_stationary_inputs_of_gradient_live`).

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing MarkedInner SkewAreaInduction

/-- **The gradient of the all-live mate**: an outer-stride gradient with the bias identity, vanishing
above the width, and the exclusion of a change at its greatest index on the interior marked windows. -/
def MixedAllLiveGradient : Prop :=
  ∀ {H : Diagram} {χ : Chart} {N : ℕ}
    (_hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (_hW : χ.ω.W.Nonempty) (_hc : χ.ω.case = .c) (_hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (_hph : χ.ω.IsPhases s t)
    (_hF : IsConnectedSkew (χ.ω.compose χ.D)) (_hNF : span (χ.ω.compose χ.D) = N + 1)
    (hH : IsConnectedSkew H) (_hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1)
    (_hAL : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D (j : ℤ) = true)
    (_hM3 : 3 ≤ span χ.D),
    ∃ grad : ℕ → SkewCoframeRigidity.Coframe.CohField,
      (∀ q, (noTailConnection (oneTailOriginalRead H hH hNH false) (1 * χ.ω.period.toNat) q 0 -
            noTailConnection (oneTailOriginalRead H hH hNH true) (1 * χ.ω.period.toNat) q 0) +
          (noTailConnection (oneTailOriginalRead H hH hNH false)
              ((span χ.D - 1 - 1) * χ.ω.period.toNat) q 0 -
            noTailConnection (oneTailOriginalRead H hH hNH true)
              ((span χ.D - 1 - 1) * χ.ω.period.toNat) q 0) = 2 * grad q) ∧
      (∀ q, χ.ω.width < q → grad q = 0) ∧
      (∀ B, B ≤ χ.ω.width → grad B ≠ 0 → (∀ q, B < q → grad q = 0) →
        BalancedOffsetExcluded
          (fun j => noTailWindow (oneTailOriginalRead H hH hNH false)
            (χ.ω.period.toNat + j * χ.ω.period.toNat) (χ.ω.width + 1)) (span χ.D - 1) B)

/-- **The upper agreement of the all-live mate**: the first two forward bands agree on and above the
diagonal off row zero. -/
def MixedAllLiveUpper : Prop :=
  ∀ {H : Diagram} {χ : Chart} {N : ℕ}
    (_hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (_hW : χ.ω.W.Nonempty) (_hc : χ.ω.case = .c) (_hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (_hph : χ.ω.IsPhases s t)
    (_hF : IsConnectedSkew (χ.ω.compose χ.D)) (_hNF : span (χ.ω.compose χ.D) = N + 1)
    (hH : IsConnectedSkew H) (_hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1)
    (_hAL : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D (j : ℤ) = true)
    (_hM3 : 3 ≤ span χ.D),
    ∀ i k : Fin (χ.ω.width + 1), i ≠ 0 → i ≤ k →
      (oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 1 -
        oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 0) i k = 0

/-- **The band statements of the all-live shape from the gradient and the upper agreement.** -/
theorem mixedAllLiveBands_of_gradient (hG : MixedAllLiveGradient) (hU : MixedAllLiveUpper) :
    MixedAllLiveBands := by
  intro H χ N hχ hW hc hI s t hph hF hNF hH hs hNH hAL hM3
  have hup := hU hχ hW hc hI hph hF hNF hH hs hNH hAL hM3
  obtain ⟨grad, hBias, hgz, hex⟩ := hG hχ hW hc hI hph hF hNF hH hs hNH hAL hM3
  have hst := mixed_c_marked_stationary_of_gradient_live hχ hW hc hI hph hF hNF hH hs hNH hAL
    grad hBias hgz hex
  have hin := mixed_c_stationary_inputs_of_gradient_live hχ hW hc hI hph hF hNF hH hs hNH hAL hM3
    grad hBias hgz hex
  exact ⟨hin.2, hst, hup⟩

end SkewRestorationBash
