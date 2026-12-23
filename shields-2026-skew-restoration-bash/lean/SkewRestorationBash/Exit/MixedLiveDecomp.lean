/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedAllLiveBalanced
import SkewRestorationBash.Exit.MixedLiveNative
import SkewRestorationBash.Exit.MixedLiveExclusion

/-!
# The live-site exit of a mixed (c) source with live and non-live steps

`MixedLiveDecomposition` is the band decomposition of the mate for a source whose interior bits are
symmetric (`bit v = bit (M - v)`) and not all false: the interior bands of the two readings are
`Z - ε_k U + X_k` and `Z' - ε_k U - X_k` with `ε_k` the live bit at the step `k`, `U` a first-row
matrix and `X_k` vanishing on and above the diagonal.  `mixedLive_private_of_decomposition` gives the
ordinary private stationarity from it and `MixedLiveUnitExcluded` (the exclusion of a change of the
first row of `Z - Z'` at its greatest nonzero index is `mixed_live_exclusion`), and
`mixedLiveSiteChartExit_of_native_decomposition` the live-site chart exit of every chart of the live
shape from the literal native data (`MixedLiveNative`), the decomposition and the unit exclusion; an
asymmetric source is closed by `mixed_private_stationary_of_asymmetric_seats`.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewGluing.MarkedInner SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- **The band decomposition of the mate for a symmetric live source.**  It concerns the charts of
`MixedLiveShape` whose interior bits satisfy `bit v = bit (M - v)`; the charts with an asymmetric
inventory do not use it (`mixed_private_stationary_of_asymmetric_seats`).  The band clauses (interior
bands, first bands, first-row matrices) are realized by the source with `X = 0` when every bit is
live (`mixed_all_live_source_decomposition`); the vanishing of `X_k` above the diagonal is a statement
about the mate, the paper's conclusion carried as a hypothesis.  The exclusion of a change of the
first row of `Z - Z'` at its greatest nonzero index is not part of the statement (the two caps have
the different ranks `r` and `r + 1`, so it does not follow from an equality of cap ranks): it is
discharged from `MixedLiveUnitExcluded` and the chart facts (`mixed_live_exclusion`). -/
def MixedLiveDecomposition : Prop :=
  ∀ {H : Diagram} {χ : Chart} {N : ℕ}
    (_hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (_hW : χ.ω.W.Nonempty) (_hc : χ.ω.case = .c) (_hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (_hph : χ.ω.IsPhases s t)
    (_hF : IsConnectedSkew (χ.ω.compose χ.D)) (_hNF : span (χ.ω.compose χ.D) = N + 1)
    (hH : IsConnectedSkew H) (_hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1)
    (_hlive : ∃ j : ℕ, 0 < j ∧ j < span χ.D ∧ ordinarySourceLiveBit χ.D (j : ℤ) = true)
    (_hsym : ∀ v : ℕ, 0 < v → v < span χ.D →
      ordinarySourceLiveBit χ.D (v : ℤ) = ordinarySourceLiveBit χ.D ((span χ.D - v : ℕ) : ℤ))
    (_hM3 : 3 ≤ span χ.D),
    ∃ (Z Z' A A' U : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField)
      (X : ℕ → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField),
      (∀ a b : Fin (χ.ω.width + 1), a ≠ 0 → U a b = 0) ∧
      (∀ a b : Fin (χ.ω.width + 1), a ≠ 0 → A a b = 0) ∧
      (∀ a b : Fin (χ.ω.width + 1), a ≠ 0 → A' a b = 0) ∧
      oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 0 = Z - A ∧
      oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width 0 = Z' - A' ∧
      (∀ k, 0 < k → k < span χ.D →
        oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width k =
            Z - (if ordinarySourceLiveBit χ.D (k : ℤ) = true then (1 : CohField) else 0) • U
              + X k ∧
          oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width k =
            Z' - (if ordinarySourceLiveBit χ.D (k : ℤ) = true then (1 : CohField) else 0) • U
              - X k) ∧
      (∀ j, j ≤ span χ.D → ∀ x y : Fin (χ.ω.width + 1), x ≤ y → X j x y = 0)

/-- **The ordinary private stationarity of the mate of a symmetric live source, from the band
decomposition.** -/
theorem mixedLive_private_of_decomposition (hD : MixedLiveDecomposition)
    (hunit : MixedLiveUnitExcluded)
    {F H : Diagram} {χ : Chart} (hχ : χ.IsSourceMinimal F) (hH : IsConnectedSkew H)
    (hs : cellSchur F = cellSchur H) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    (hmix : RibbonMixedCase χ) (hshape : MixedLiveShape χ)
    (hsym : ∀ v : ℕ, 0 < v → v < span χ.D →
      ordinarySourceLiveBit χ.D (v : ℤ) = ordinarySourceLiveBit χ.D ((span χ.D - v : ℕ) : ℤ)) :
    OrdinaryPrivateStationary H χ.ω.period.toNat χ.ω.width := by
  classical
  obtain ⟨hc, hM3, hlive⟩ := hshape
  have hωn : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hmix.1⟩
  obtain ⟨v, hv⟩ := hχ.2.1
  have hv' : F = translate v (χ.ω.compose χ.D) := hv
  have hχ₀ : χ.IsSourceMinimal (χ.ω.compose χ.D) :=
    isSourceMinimal_of_translate (v := v) (by rwa [← hv'])
  have hF₀ : IsConnectedSkew (χ.ω.compose χ.D) := isConnectedSkew_of_isSourceMinimal hχ₀
  have hEq₀ : cellSchur (χ.ω.compose χ.D) = cellSchur H := by
    have h := hs
    rw [hv', cellSchur_translate] at h
    exact h
  obtain ⟨N, hNF⟩ : ∃ N, span (χ.ω.compose χ.D) = N + 1 :=
    ⟨span (χ.ω.compose χ.D) - 1, by have := span_pos hF₀; omega⟩
  have hNH : span H = N + 1 := (span_eq_of_cellSchur_eq hF₀ hH hEq₀).symm.trans hNF
  obtain ⟨s₀, t₀, hph⟩ := hωn.exists_phases
  have hp : 2 ≤ χ.ω.period := by
    have hpCast := hχ.1.2.2.2.period_toNat_cast
    rw [← hpCast]
    exact_mod_cast hχ.1.two_le_period
  obtain ⟨hM, hw0, hwp, hFspan, hHspan, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ₀ hmix.1 hI hH hEq₀
  have hd₀ : HasPhysicalSquareCutBefore H (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cH.2 0 (by omega)
  have hd₁ : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cHr.2 0 (by omega)
  obtain ⟨Z, Z', A, A', U, X', hU, hA, hA', h0f, h0t, hband, hup⟩ :=
    hD hχ₀ hmix.1 hc hI hph hF₀ hNF hH hEq₀ hNH hlive hsym hM3
  have hExcl := mixed_live_exclusion hunit hχ₀ hmix.1 hc hI hph hF₀ hNF hH hEq₀ hNH hlive hsym hM3
    hU hA hA' h0f h0t hband hup
  exact ordinary_private_stationary_of_marked_bands_gradient hωn hp hph hχ.1.1 hI hM hH
    hEq₀ hNF hNH Z Z' U X'
    (fun k => if ordinarySourceLiveBit χ.D (k : ℤ) = true then (1 : CohField) else 0)
    (fun q : Fin (χ.ω.width + 1) => (Z - Z') 0 q) (fun q => rfl) hband hup hExcl

/-- **The live-site chart exit from the literal native data and the band decomposition.**  Vacuous on
charts with an asymmetric pair of live bits (its hypothesis `MixedLiveNative` is unsatisfiable there);
correct on symmetric charts.  See `mixedLiveSiteChartExit_of_native_decomposition_T`. -/
theorem mixedLiveSiteChartExit_of_native_decomposition (hN : MixedLiveNative)
    (hD : MixedLiveDecomposition) (hunit : MixedLiveUnitExcluded) : MixedLiveSiteChartExit := by
  intro F H χ hχ hH hs hI hmix hP
  obtain ⟨turn, s, t, X, Y, ht, hts, hsw, hMark, hsY, htY, hMarks⟩ :=
    mixed_live_return_bits hN hχ hH hs hI hmix hP
  refine ribbon_mixed_chart_of_returns hχ hI hH hs turn ht hts hsw hMark hsY htY hMarks ?_
  by_cases hsym : ∀ v : ℕ, 0 < v → v < span χ.D →
      ordinarySourceLiveBit χ.D (v : ℤ) = ordinarySourceLiveBit χ.D ((span χ.D - v : ℕ) : ℤ)
  · have hord := mixedLive_private_of_decomposition hD hunit hχ hH hs hI hmix hP hsym
    obtain ⟨v, hv⟩ := hχ.2.1
    have hv' : F = translate v (χ.ω.compose χ.D) := hv
    have hχ₀ : χ.IsSourceMinimal (χ.ω.compose χ.D) :=
      isSourceMinimal_of_translate (v := v) (by rwa [← hv'])
    have hEq₀ : cellSchur (χ.ω.compose χ.D) = cellSchur H := by
      have h := hs
      rw [hv', cellSchur_translate] at h
      exact h
    obtain ⟨hM, hw, hwp, hFspan, hHspan, -⟩ := ordinary_one_tail_original_grid hχ₀ hmix.1 hI hH hEq₀
    exact mixed_private_stationary_of_ordinary hH hHspan hwp hord turn
  · push Not at hsym
    obtain ⟨v, hv, hvM, hAs⟩ := hsym
    exact mixed_private_stationary_of_asymmetric_seats hχ hI hmix hH hs turn ht hts hsw hMark
      hsY htY hMarks hv hvM hAs

end SkewRestorationBash
