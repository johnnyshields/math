/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TwoTailSplitSource
import SkewRestorationBash.Exit.TwoTailSplitFlagMoves
import SkewRestorationBash.Exit.TwoTailSplitPackage

/-!
# The split-zero exit from the strictly lower change and the band stationarity

The flag moves of the split mate follow from the strictly lower change
(`tts_split_flag_moves_of_lower`), and with the stationarity of the interior bands they give the
word package of the split-zero sector.  The two hypotheses are named as the statements
`tts_SplitZeroLower` and `tts_SplitZeroMark`.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewRibbonPeriod (betaX betaY)
open SkewCoframeRigidity.Coframe (CohField)

/-- **The word package of the split-zero sector from the strictly lower change and the
stationarity of the interior bands.**  These two hypotheses are the whole input of
`tts_SplitZeroPackageExit`. -/
theorem tts_split_package_of_lower {H : Diagram} {χ : Chart} {N : ℕ} {s₀ t₀ : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H) (hph : χ.ω.IsPhases s₀ t₀)
    (hTT : TwoTailSector χ.ω s₀ t₀)
    (hNF : span (χ.ω.compose χ.D) = N + 1) (hNH : span H = N + 1)
    (hz0 : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    (hlow : ∀ (σ : Bool) (i j : Fin (χ.ω.width + 1)), i ≠ 0 → i ≤ j →
      (oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width 1 -
        oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width 0) i j = 0)
    (hMark : ∀ (σ : Bool) (j k : ℕ), 0 < j → j < span χ.D → 0 < k → k < span χ.D →
      ∀ x y : Fin (χ.ω.width + 1), x ≤ y →
        oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width j x y =
          oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width k x y) :
    tts_ZeroPinPackage H χ :=
  tts_split_package_of_flags hχ hW hHH hI hH hs hph hTT hNF hNH hz0
    (tts_split_flag_moves_of_lower hχ hW hHH hI hph hTT.2.1 (isConnectedSkew_of_isSourceMinimal hχ)
      hNF hH hs hNH hz0 (ordinary_one_tail_original_grid hχ hW hI hH hs).1 hlow) hMark

/-- **The strictly lower change at a split-zero entrance.**  In both readings the first-row-removed
difference of the first band and the cap band has no entry on or above the diagonal. -/
def tts_SplitZeroLower : Prop :=
  ∀ (H : Diagram) (χ : Chart) (N : ℕ) (s t : ℤ),
    χ.IsSourceMinimal (χ.ω.compose χ.D) → χ.ω.W.Nonempty → χ.ω.case = .a →
    SkewRibbonPeriod.interior χ.D = ∅ → ∀ (hH : IsConnectedSkew H),
    cellSchur (χ.ω.compose χ.D) = cellSchur H → χ.ω.IsPhases s t → TwoTailSector χ.ω s t →
    span (χ.ω.compose χ.D) = N + 1 → ∀ (hNH : span H = N + 1),
    (∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false) →
    (∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit (rotate χ.D) j = false) →
    ∀ (σ : Bool) (i j : Fin (χ.ω.width + 1)), i ≠ 0 → i ≤ j →
      (oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width 1 -
        oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width 0) i j = 0

/-- **The stationarity of the interior bands at a split-zero entrance.** -/
def tts_SplitZeroMark : Prop :=
  ∀ (H : Diagram) (χ : Chart) (N : ℕ) (s t : ℤ),
    χ.IsSourceMinimal (χ.ω.compose χ.D) → χ.ω.W.Nonempty → χ.ω.case = .a →
    SkewRibbonPeriod.interior χ.D = ∅ → ∀ (hH : IsConnectedSkew H),
    cellSchur (χ.ω.compose χ.D) = cellSchur H → χ.ω.IsPhases s t → TwoTailSector χ.ω s t →
    span (χ.ω.compose χ.D) = N + 1 → ∀ (hNH : span H = N + 1),
    (∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false) →
    (∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit (rotate χ.D) j = false) →
    ∀ (σ : Bool) (j k : ℕ), 0 < j → j < span χ.D → 0 < k → k < span χ.D →
      ∀ x y : Fin (χ.ω.width + 1), x ≤ y →
        oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width j x y =
          oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width k x y

/-- **The split-zero word package from the strictly lower change and the band stationarity.** -/
theorem tts_splitZeroPackageExit_of_lower_mark (hl : tts_SplitZeroLower) (hm : tts_SplitZeroMark) :
    tts_SplitZeroPackageExit := by
  intro H χ N s t hχ hW hHH hI hH hs hph hTT hNF hNH hz0 hz1
  exact tts_split_package_of_lower hχ hW hHH hI hH hs hph hTT hNF hNH hz0
    (hl H χ N s t hχ hW hHH hI hH hs hph hTT hNF hNH hz0 hz1)
    (hm H χ N s t hχ hW hHH hI hH hs hph hTT hNF hNH hz0 hz1)

end SkewRestorationBash
