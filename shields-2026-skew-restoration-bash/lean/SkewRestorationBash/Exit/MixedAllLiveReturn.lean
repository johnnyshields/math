/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedMarkedReturnLive
import SkewRestorationBash.Exit.RibbonMixedShapeExit

/-!
# The marked return of the all-live mixed (c) mate from the three band statements

`MixedAllLiveBands` collects the three statements about the bands of the mate that
`mixed_marked_return_of_upper_live` assumes and that the live pole argument is to supply: the
stationarity of the turned band at the first and last interior pins, the equality of the interior
bands in both readings, and the upper agreement of the first two forward bands off row zero.
`mixed_all_live_return` is the data of the marked return gate on the all-live shape from them.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing MarkedInner SkewAreaInduction

/-- **The three band statements of the all-live shape.**  For a chart whose interior steps are all
live and a mate `H` of the same Schur function: the turned band of `H` at the pin `1` equals the one
at the pin `M - 1`; the interior bands of both readings are equal; and the first two forward bands
agree on and above the diagonal off row zero. -/
def MixedAllLiveBands : Prop :=
  ∀ {H : Diagram} {χ : Chart} {N : ℕ}
    (_hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (_hW : χ.ω.W.Nonempty) (_hc : χ.ω.case = .c) (_hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (_hph : χ.ω.IsPhases s t)
    (_hF : IsConnectedSkew (χ.ω.compose χ.D)) (_hNF : span (χ.ω.compose χ.D) = N + 1)
    (hH : IsConnectedSkew H) (_hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1)
    (_hAL : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D (j : ℤ) = true)
    (_hM3 : 3 ≤ span χ.D),
    oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width 1 =
      oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width
        (span χ.D - 1) ∧
    (∀ (σ : Bool) (j k : ℕ), 0 < j → j < span χ.D → 0 < k → k < span χ.D →
      ∀ x y : Fin (χ.ω.width + 1), x ≤ y →
        oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width j x y =
          oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width k x y) ∧
    (∀ i k : Fin (χ.ω.width + 1), i ≠ 0 → i ≤ k →
      (oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 1 -
        oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 0) i k = 0)

/-- **The marked return on the all-live shape, from the three band statements.** -/
theorem mixed_all_live_return (hB : MixedAllLiveBands) : MixedShapeReturn MixedAllLiveShape := by
  classical
  intro F H χ hχ hH hs hI hmix hshape
  obtain ⟨hc, hM3, hAL⟩ := hshape
  have hM2 : 2 ≤ span χ.D := by omega
  have hωn : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hmix.1⟩
  obtain ⟨s, t, hph⟩ := hωn.exists_phases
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
  have hFTop := cells_top_of_span hF₀ hNF
  obtain ⟨hstat, hMarkAll, hupper⟩ := hB hχ₀ hmix.1 hc hI hph hF₀ hNF hH hEq₀ hNH hAL hM3
  exact mixed_marked_return_of_upper_live hχ₀ hmix.1 hc hI hph hF₀ hNF hFTop hH hEq₀ hNH hAL hM2
    hstat hMarkAll hupper

end SkewRestorationBash
