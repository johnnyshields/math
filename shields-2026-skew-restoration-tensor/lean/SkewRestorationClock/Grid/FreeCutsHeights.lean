/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeCutsHeights.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Grid.FreeCutsSmall

/-!
# The free-head cuts as the vanishing of the weak height of the mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`: "Free heads have their two actual cuts").

For the proper flags of a profile `P` of span `M p + w` whose large positive components lie on the
pitch grid, the following are equivalent at the heads outside the large intervals:
the two cuts of the proper padded inverse (`FreeHeadCuts`); no positive component of span below `p`
contains a grid position `i p` or `i p + w + 1` in its interior (`NoSmallCrossing`); the weak height
`hAt` of the proper flags vanishes at `i p` and `i p + w + 1` (`FreeHeadsBalanced`).  The last form
is a statement about the flags of the mate alone.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip

/-- **The proper flags of `P` are balanced at both ends of every head outside the large
intervals.** -/
def FreeHeadsBalanced {n : ℕ} (P : Profile n) (p w M : ℕ) : Prop :=
  ∀ i ≤ M, ¬ (∃ a l, LargeComp P p w a l ∧ a ≤ i ∧ i ≤ a + l) →
    hAt (profRows P, profCols P) (i * p) = 0 ∧ hAt (profRows P, profCols P) (i * p + (w + 1)) = 0

theorem freeHeadsBalanced_iff_cuts {n : ℕ} {P : Profile n} {p w M : ℕ} :
    FreeHeadsBalanced P p w M ↔
      FreeHeadCuts (Prof.properPaddedInverse P) p w M
        (fun i => ∃ a l, LargeComp P p w a l ∧ a ≤ i ∧ i ≤ a + l) := by
  constructor
  · intro h i hi hnc
    exact ⟨isCut_of_hAt P (h i hi hnc).1, isCut_of_hAt P (h i hi hnc).2⟩
  · intro h i hi hnc
    obtain ⟨c1, c2⟩ := h i hi hnc
    exact ⟨(bal_iff_hAt _ _ _).1 (Grid.bal_of_isCut_profile P c1),
      (bal_iff_hAt _ _ _).1 (Grid.bal_of_isCut_profile P c2)⟩

/-- **`NoSmallCrossing` is the same statement** when the large components lie on the grid. -/
theorem noSmallCrossing_iff_balanced {n : ℕ} {P : Profile n} {p w M : ℕ} (hp : 0 < p)
    (hwp : w < p) (hsp : Prof.span P = M * p + w)
    (hgrid : ∀ A B, IsPosComp (profRows P, profCols P) A B → p ≤ B - A →
      ∃ a l, A = a * p ∧ B = (a + l) * p + w) :
    NoSmallCrossing P p w ↔ FreeHeadsBalanced P p w M := by
  rw [freeHeadsBalanced_iff_cuts]
  exact ⟨fun h => freeHeadCuts_of_posComp P hp hwp hsp hgrid h,
    fun h => noSmallCrossing_of_freeHeadCuts hwp hsp h⟩

/-- **`lem:calibration` for a chart source and any Schur mate, with the free heads of the mate
balanced as the input.** -/
theorem lem_calibration_chart_source_of_heights {r p w M : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hspD : span χ.D = M)
    (hlarge : ∃ A B, IsPosComp (profRows P₂, profCols P₂) A B ∧ p ≤ B - A)
    (hIH : ∀ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
      ∀ (S : Setting p w (B - A) (compProfile h0).schur P₁ P₂) (k : ℕ), 1 ≤ k →
      k ≤ S.O₂.r → p + w < span (S.cellOf k) →
      ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = p ∧ χ'.ω.width = w ∧
        χ'.IsChartOf (S.cellOf k))
    {ωK : MarkedInner} (hωK : ωK.IsLegal) (hperK : ωK.period = p) (hKspan : span ωK.E = p + w)
    (hKwin : WindowsAgree p ωK.E P₂.cells) (hbal : FreeHeadsBalanced P₂ p w M) :
    ∃ t : ℕ, 1 ≤ t ∧ (∃ a, LargeComp P₂ p w a t) ∧ (∀ a l, LargeComp P₂ p w a l → l ≤ t) ∧
      ∃ (r' : ℕ) (a : ℕ → ℕ) (Dk : ℕ → Diagram), Probes.TrialLayout r' M a Dk ∧
        GriddedBelow p (t * p + 1) (ratioP P₂ (ωK.compose (Probes.trialOuter r' M a Dk))) ∧
        GriddedBelow p (t * p + 1) (ratioM P₂ (ωK.compose (Probes.trialOuter r' M a Dk))) :=
  lem_calibration_chart_source_of_cuts hS hχ hch hper hwid hspD hlarge hIH hωK hperK hKspan hKwin
    (freeHeadsBalanced_iff_cuts.1 hbal)

end SkewRestorationClock.Grid
