/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedMarkedReturnFinal
import SkewRestorationBash.Exit.RibbonMixedBalanced
import SkewRestorationBash.Exit.MixedCaseDRotate

/-!
# The mixed exit on the covered shape

`MixedCoveredShape χ` collects what the mixed (c) chain assumes of a chart and does not derive: the
all-east coarse bits of the outer, three or more grids, a positive lower phase `t`, and two distinct
reader starts of the forward and turned first caps placed beyond the contacts (`t < c_f`,
`w - s < c_t`).  On a chart of that shape `mixed_covered_return` is the data of
`MixedMarkedReturnGate`, and `ribbon_mixed_exit_covered_c` and `ribbon_mixed_exit_covered` close the
chart exit from it and the balanced branch of the private stationarity
(`MixedBalancedStationaryCovered`) and, for a case-(d) chart, the rotation.
`ribbonMixedChartExit_of_covered` is the full mixed exit with the uncovered charts as a separate
named statement.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing MarkedInner SkewAreaInduction

/-- **The reader starts of the first caps of a chart.**  For the phases of the mark: `t > 0`, the
forward and the turned first caps have reader starts `c_f ≠ c_t` with `t < c_f` and
`w - s < c_t`.  They exist when the interior zero board of the source has a square cut; the tie
`c_f = c_t` is not covered. -/
def MixedCoveredReaders (χ : Chart) : Prop :=
  ∀ {s t : ℤ}, χ.ω.IsPhases s t → 0 < t ∧
    ∃ (hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
      (hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1))
      (cf ct : Fin (χ.ω.width + 1)),
      BlockCorner.ReaderStart (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut) cf ∧
      BlockCorner.ReaderStart
        (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr) ct ∧
      t < (cf.val : ℤ) ∧ (χ.ω.width : ℤ) - s < ct.val ∧ cf.val ≠ ct.val

/-- **The covered shape of a case-(c) chart.**  Every interior coarse bit of the outer is false
(all-east), the outer has at least three grids, and the first caps have reader starts
(`MixedCoveredReaders`). -/
def MixedCoveredShape (χ : Chart) : Prop :=
  χ.ω.case = .c ∧ 3 ≤ span χ.D ∧
    (∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D (j : ℤ) = false) ∧
    MixedCoveredReaders χ

/-- **The covered shape of a case-(c) chart with two grids**: the same, with `M = 2`, where there is
a single interior pin and no stationarity to prove. -/
def MixedCoveredShapeTwo (χ : Chart) : Prop :=
  χ.ω.case = .c ∧ span χ.D = 2 ∧
    (∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D (j : ℤ) = false) ∧
    MixedCoveredReaders χ

/-- A case-(c) chart of the covered shape with three or more grids or with two. -/
def MixedCoveredC (χ : Chart) : Prop := MixedCoveredShape χ ∨ MixedCoveredShapeTwo χ

/-- The balanced branch of the private stationarity, on charts of the covered shape. -/
def MixedBalancedStationaryCovered : Prop :=
  ∀ (F H : Diagram) (χ : Chart), χ.IsSourceMinimal F → IsConnectedSkew H →
    cellSchur F = cellSchur H → SkewRibbonPeriod.interior χ.D = ∅ → RibbonMixedCase χ →
    MixedCoveredC χ →
    ∀ (turn : Bool) (s t : ℤ) (X Y : Finset ℤ) (live : ℤ → Bool),
      MixedDMarkedReturn (mixedCalibratedRead H turn) χ.ω.period.toNat χ.ω.width
        (span χ.D) s t X Y live →
      (∀ v : ℕ, 0 < v → v < span χ.D → live (v : ℤ) = live ((span χ.D - v : ℕ) : ℤ)) →
      MixedPrivateStationary (mixedCalibratedRead H turn) χ.ω.period.toNat χ.ω.width
        (span χ.D)

set_option maxHeartbeats 3200000 in
-- The chart-level facts feeding the forward and turned chains are rederived in one proof.
/-- **The data of the marked return gate for a chart of the covered shape.** -/
theorem mixed_covered_return {F H : Diagram} {χ : Chart} (hχ : χ.IsSourceMinimal F)
    (hH : IsConnectedSkew H) (hs : cellSchur F = cellSchur H)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hmix : RibbonMixedCase χ)
    (hshape : MixedCoveredC χ) :
    ∃ (turn : Bool) (s t : ℤ) (X Y : Finset ℤ) (live : ℤ → Bool),
      0 ≤ t ∧ t < s ∧ s ≤ (χ.ω.width : ℤ) ∧ MixedMarkedFlagProfile X Y χ.ω.width ∧
      s ∉ Y ∧ t ∈ Y ∧
      MixedDMarkedReturn (mixedCalibratedRead H turn) χ.ω.period.toNat χ.ω.width (span χ.D)
        s t X Y live := by
  classical
  have hshape' : χ.ω.case = .c ∧ 2 ≤ span χ.D ∧
      (∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D (j : ℤ) = false) ∧
      MixedCoveredReaders χ := by
    rcases hshape with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
    · exact ⟨a, by omega, c, d⟩
    · exact ⟨a, by omega, c, d⟩
  obtain ⟨hc, hM2, hAE, hsh⟩ := hshape'
  have hωn : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hmix.1⟩
  obtain ⟨s, t, hph⟩ := hωn.exists_phases
  obtain ⟨ht0, hcut, hcutr, cf, ct, hcf, hct, htf, hst, hne⟩ := hsh hph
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
  have hHTop := cells_top_of_span hH hNH
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact mixed_marked_return_forward hχ₀ hmix.1 hc hI hph ht0 hF₀ hNF hFTop hH hEq₀
      hNH hHTop hAE hM2 hcut hcutr hcf hct htf hst hlt
  · exact mixed_marked_return_turned hχ₀ hmix.1 hc hI hph ht0 hF₀ hNF hFTop hH hEq₀
      hNH hHTop hAE hM2 hcut hcutr hcf hct htf hst hlt

/-- **The mixed exit for a case-(c) chart of the covered shape.** -/
theorem ribbon_mixed_exit_covered_c (hB : MixedBalancedStationaryCovered)
    {F H : Diagram} {χ : Chart} (hχ : χ.IsSourceMinimal F) (hH : IsConnectedSkew H)
    (hs : cellSchur F = cellSchur H) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    (hmix : RibbonMixedCase χ) (hshape : MixedCoveredC χ) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H := by
  obtain ⟨turn, s, t, X, Y, live, ht, hts, hsw, hMark, hsY, htY, hMarks⟩ :=
    mixed_covered_return hχ hH hs hI hmix hshape
  refine ribbon_mixed_chart_of_returns hχ hI hH hs turn ht hts hsw hMark hsY htY hMarks ?_
  by_cases hbal : ∀ v : ℕ, 0 < v → v < span χ.D →
      live (v : ℤ) = live ((span χ.D - v : ℕ) : ℤ)
  · exact hB F H χ hχ hH hs hI hmix hshape turn s t X Y live hMarks hbal
  · push Not at hbal
    obtain ⟨v, hv, hvM, hAs⟩ := hbal
    exact mixed_private_stationary_of_asymmetric_seats hχ hI hmix hH hs turn ht hts hsw hMark
      hsY htY hMarks hv hvM hAs

/-- **The covered charts of the mixed exit:** case (c) of the covered shape, or case (d) whose
half-turn is of the covered shape. -/
def MixedCovered (χ : Chart) : Prop := MixedCoveredC χ ∨ MixedCoveredC χ.rotate

/-- **The mixed exit on the covered charts**, from the upper agreement and the balanced branch of
the private stationarity on the covered shape.  A case-(d) chart is the rotation of a case-(c)
chart. -/
theorem ribbon_mixed_exit_covered (hB : MixedBalancedStationaryCovered) (F H : Diagram) (χ : Chart)
    (hχ : χ.IsSourceMinimal F) (hH : IsConnectedSkew H) (hs : cellSchur F = cellSchur H)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hmix : RibbonMixedCase χ)
    (hcov : MixedCovered χ) : ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H := by
  rcases hcov with hshape | hshape
  · exact ribbon_mixed_exit_covered_c hB hχ hH hs hI hmix hshape
  · have hcase : χ.rotate.ω.case = .c := by
      rcases hshape with h | h
      · exact h.1
      · exact h.1
    have hmix' : RibbonMixedCase χ.rotate := by
      refine ⟨rotate_W_nonempty hmix.1, Or.inl hcase⟩
    have hχ' := isSourceMinimal_rotate hχ
    have hH' := isConnectedSkew_rotate hH
    have hs' : cellSchur (rotate F) = cellSchur (rotate H) := by
      rw [cellSchur_rotate, cellSchur_rotate]; exact hs
    have hI' := interior_rotate_eq_empty hχ.1.1 hI
    obtain ⟨ψ, hψ, hch⟩ := ribbon_mixed_exit_covered_c hB hχ' hH' hs' hI' hmix' hshape
    refine ⟨ψ.rotate, hψ.rotate, ?_⟩
    have := TwoRoots.chart_rotate hψ hch
    rwa [SkewGluing.rotate_rotate] at this

/-- The mixed exit on the charts the covered shape does not describe. -/
def RibbonMixedUncoveredExit : Prop :=
  ∀ (F H : Diagram) (χ : Chart), χ.IsSourceMinimal F → IsConnectedSkew H →
    cellSchur F = cellSchur H → SkewRibbonPeriod.interior χ.D = ∅ → RibbonMixedCase χ →
    ¬ MixedCovered χ → ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H

/-- **The mixed chart exit from the balanced branch on the covered shape and the exit on the
uncovered charts.** -/
theorem ribbonMixedChartExit_of_covered (hB : MixedBalancedStationaryCovered)
    (hunc : RibbonMixedUncoveredExit) :
    RibbonMixedChartExit := by
  intro F H χ hχ hH hs hI hmix
  by_cases hcov : MixedCovered χ
  · exact ribbon_mixed_exit_covered hB F H χ hχ hH hs hI hmix hcov
  · exact hunc F H χ hχ hH hs hI hmix hcov

end SkewRestorationBash
