/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedSourceMarkedClass
import SkewRestorationBash.Exit.MixedSourceSurgeryAny
import SkewRestorationBash.Exit.MixedPairRowsLive
import SkewRestorationBash.Exit.MixedMateHeadsBothLive
import SkewRestorationBash.Exit.MixedMarkedStationary

/-!
# Live counterparts with the all-east signatures

Wrappers giving the all-live versions of the source and head lemmas of the mixed (c) chain the
signature of their all-east counterparts, with `hAL` (every interior bit live) in place of `hAE`.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewGluing.MarkedInner SkewAreaInduction SkewRibbonPeriod
open SkewCoframeRigidity.Coframe (CohField)

/-- The source windows of the all-live mixed (c) source are constant on the interior marked
sites. -/
theorem mixed_c_source_marked_const_live {χ : Chart} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hAL : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D (j : ℤ) = true) :
    ∀ σ j, j < span χ.D - 1 →
      noTailWindow (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF σ)
          (χ.ω.period.toNat + j * χ.ω.period.toNat) (χ.ω.width + 1) =
        noTailWindow (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF σ) χ.ω.period.toNat
          (χ.ω.width + 1) := by
  intro σ j hj
  have h0 : 0 < span χ.D - 1 := by omega
  cases σ
  · have := mixed_c_source_marked_class_eq_forward hχ hW hc hI hph hF hNF hj h0
      (j' := 0) (by rw [hAL (j + 1) (by omega) (by omega), hAL (0 + 1) (by omega) (by omega)])
    simpa using this
  · have := mixed_c_source_marked_class_eq_turned hχ hW hc hI hph hF hNF hj h0
      (j' := 0) (by
        rw [hAL (span χ.D - (j + 1)) (by omega) (by omega),
          hAL (span χ.D - (0 + 1)) (by omega) (by omega)])
    simpa using this

/-- `mixed_c_source_interior_surgery` for a live pin, with the signature of the all-east
statement. -/
theorem mixed_c_source_interior_surgery_any_wrap {F : Diagram} {χ : Chart} {N : ℕ}
    (hχ : χ.IsSourceMinimal F) (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (hF : IsConnectedSkew F) (hFTop : (cellProfile F).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width) (hwp : χ.ω.width < χ.ω.period.toNat)
    (hM : 0 < span χ.D)
    (cF : OrdinaryRibbonGridCuts F (span χ.D) χ.ω.period.toNat χ.ω.width)
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (_hbit : ordinarySourceLiveBit χ.D j = true) :
    ∃ (B : OrdinaryGapBoard (physicalRawMatrix (χ.ω.width + 1)))
      (g : (PowerSeries CohField)ˣ),
      (∀ x : Fin (χ.ω.width + 1),
        (x ∈ B.rows ↔ Xw F ((j * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1) ∧
        (x ∈ B.cols ↔ Yw F ((j * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)) ∧
      oneTailBand ⟨F, hFTop⟩ χ.ω.period.toNat χ.ω.width j -
          oneTailBand ⟨F, hFTop⟩ χ.ω.period.toNat χ.ω.width 0 =
        Matrix.vecMulVec (Pi.single (0 : Fin (χ.ω.width + 1)) (1 : CohField))
          (B.physicalInverse.row 0 ᵥ*
            (capSeriesGauge χ.ω.width g : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1))
              CohField)) :=
  mixed_c_source_interior_surgery_any hχ hW hc hI hph hF hFTop hN hwp hM cF hj hjM

/-- `mixed_c_source_row_support` for an all-live source. -/
theorem mixed_c_source_row_support_live2 {χ : Chart} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hAL : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D (j : ℤ) = true)
    (hM3 : 2 ≤ span χ.D) :
    (∀ a b : Fin (χ.ω.width + 1), a ≠ 0 →
      (oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false) χ.ω.period.toNat
          χ.ω.width 1 -
        oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false) χ.ω.period.toNat
          χ.ω.width 0) a b = 0) ∧
    (∀ a b : Fin (χ.ω.width + 1), a ≠ 0 →
      (oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true) χ.ω.period.toNat
          χ.ω.width 1 -
        oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true) χ.ω.period.toNat
          χ.ω.width 0) a b = 0) :=
  mixed_c_source_row_support_live hχ hW hc hI hph hF hNF (hAL (span χ.D - 1) (by omega) (by omega))
    hM3

/-- `mixed_c_pair_rows` for an all-live source. -/
theorem mixed_c_pair_rows_live2 {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1)
    (hAL : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D (j : ℤ) = true)
    (hM3 : 2 ≤ span χ.D) :
    ∀ a b : Fin (χ.ω.width + 1), a ≠ 0 →
      (oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 1 -
        oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 0) a b +
      (oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width 1 -
        oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width 0) a b = 0 :=
  mixed_c_pair_rows_live hχ hW hc hI hph hF hNF hH hs hNH
    (hAL (span χ.D - 1) (by omega) (by omega)) hM3

end SkewRestorationBash
