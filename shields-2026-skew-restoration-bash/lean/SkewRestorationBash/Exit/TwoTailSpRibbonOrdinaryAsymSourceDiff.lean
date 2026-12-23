/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymSourceDiff
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSectorSp
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailLiveCornerBits
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpanningCalibration
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailReferenceProducts
import SkewRestorationBash.Exit.TwoTailSpRibbonOrdinaryAsymSourceWindows
import SkewRestorationBash.Exit.TwoTailSpRibbonOrdinaryAsymSourceWindowsTurned
import SkewRestorationBash.Exit.RibbonLiveCapTensor

/-!
TODO-COPIED: mechanical TwoTail copy of `Exit/RibbonOrdinaryAsymSourceDiff.lean` in the nonspanning-zero two-tail sector
(phases `(s,t)` with `s < w`, `0 < t`, bundled as `TwoTailSectorSp`); declarations are renamed with a
`tts_` prefix.
-/

/-!
# The zero band minus the live band is a row-zero rank-one matrix

With the normalized pivot column a multiple of the gauge's first column, the difference of the zero
and live bands is `vecMulVec e₀` of a row.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

section Rank

variable {s : Type*} [Fintype s] [DecidableEq s] {w : ℕ}

end Rank

section Source

/-- Forward source: the live band is the zero band minus a row-zero rank-one matrix. -/
theorem tts_source_band_diff_forward {χ : Chart} {N : ℕ} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hph : χ.ω.IsPhases s t) (hTT : TwoTailSectorSp χ.ω s t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    {k₁ k₀ : ℕ} (hk₁ : 0 < k₁) (hk₁M : k₁ < span χ.D) (hk₀ : 0 < k₀) (hk₀M : k₀ < span χ.D)
    (hlive : ordinarySourceLiveBit χ.D k₁ = true) (hzero : ordinarySourceLiveBit χ.D k₀ = false) :
    ∃ y : Fin (χ.ω.width + 1) → CohField,
      oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false) χ.ω.period.toNat
          χ.ω.width k₁ =
        oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false) χ.ω.period.toNat
          χ.ω.width k₀ -
        Matrix.vecMulVec (Pi.single (0 : Fin (χ.ω.width + 1)) (1 : CohField)) y := by
  obtain ⟨-, h₀, S, r, c, V, t, bot, c0, ht, hb, hc0, hne, hne0, hcre, h1, h0⟩ :=
    tts_source_zero_live_window hχ hW hHH hI hph hTT hF hNF hk₁ hk₁M hk₀ hk₀M hlive hzero
  have huh : (fun b => ∑ j, if c j = b then V j t / V bot t else 0) =
      fun x : Fin (χ.ω.width + 1) => (V c0 t / V bot t) * wholeCreationCoefficients
        (cellProfile (χ.ω.compose χ.D)).2
        (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false).top x.val := by
    funext b
    have h : (∑ j, if c j = b then V j t / V c0 t else 0) = wholeCreationCoefficients
        (cellProfile (χ.ω.compose χ.D)).2
        (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false).top b.val := (congrFun hcre b).symm
    rw [← h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · field_simp
    · simp
  have hd := zero_minus_live_e0 (w := χ.ω.width) _ h₀ r c V bot t hne (V c0 t / V bot t) huh
  obtain ⟨y, hy⟩ : ∃ y, _ = Matrix.vecMulVec (Pi.single (0 : Fin (χ.ω.width + 1)) (1 : CohField)) y :=
    ⟨_, hd⟩
  rw [← h1, ← h0] at hy
  refine ⟨y, ?_⟩
  rw [← hy]
  abel

/-- Turned source: the live band is the zero band minus a row-zero rank-one matrix. -/
theorem tts_source_band_diff_turned {χ : Chart} {N : ℕ} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hph : χ.ω.IsPhases s t) (hTT : TwoTailSectorSp χ.ω s t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hXs : Xw χ.ω.W s = 1)
    {k₁ k₀ : ℕ} (hk₁ : 0 < k₁) (hk₁M : k₁ < span χ.D) (hk₀ : 0 < k₀) (hk₀M : k₀ < span χ.D)
    (hlive : ordinarySourceLiveBit (rotate χ.D) k₁ = true)
    (hzero : ordinarySourceLiveBit (rotate χ.D) k₀ = false) :
    ∃ y : Fin (χ.ω.width + 1) → CohField,
      oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true) χ.ω.period.toNat
          χ.ω.width k₁ =
        oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true) χ.ω.period.toNat
          χ.ω.width k₀ -
        Matrix.vecMulVec (Pi.single (0 : Fin (χ.ω.width + 1)) (1 : CohField)) y := by
  obtain ⟨h₀, S, r, c, V, t, bot, ht, hb, hne, ⟨κ, hκ⟩, h1, h0⟩ :=
    tts_source_zero_live_window_turned hχ hW hHH hI hph hTT hF hNF hXs hk₁ hk₁M hk₀ hk₀M hlive hzero
  have hd := zero_minus_live_e0 (w := χ.ω.width) _ h₀ r c V bot t hne κ hκ
  obtain ⟨y, hy⟩ : ∃ y, _ = Matrix.vecMulVec (Pi.single (0 : Fin (χ.ω.width + 1)) (1 : CohField)) y :=
    ⟨_, hd⟩
  rw [← h1, ← h0] at hy
  refine ⟨y, ?_⟩
  rw [← hy]
  abel

end Source

end SkewRestorationBash
