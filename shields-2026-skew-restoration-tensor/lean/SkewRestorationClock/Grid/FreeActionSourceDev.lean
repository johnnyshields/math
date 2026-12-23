/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeActionSourceDev.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.FreeActionPairedDev
import SkewRestorationClock.Cell.TwoStartsChart

/-!
# The row deviation of the chart source vanishes at every internal head

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`): the source heads are the heads of the composite `ω ∘ D`, whose rows below the
first agree with those of the initial head (`lem:strip`).

`source_headDev_zero`: for a proper legal chart `χ` of pitch `p` of the profile `P₁` and
`1 ≤ j < span χ.D`, `headDev` of `properPaddedInverse P₁` and of its turn vanish at `j`.
`lem_free_action_native_of_pairedSum'` is `lem_free_action_native_of_pairedSum` with the two source
hypotheses removed.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Cell SkewRestorationClock.Compensation PowerSeries Matrix

theorem source_headDev_zero {r p j : ℕ} {P₁ : Profile (r + 1)} {χ : Chart}
    (hχ : χ.IsProperLegal) (hper : χ.period = p) (hch : χ.IsChartOf P₁.cells)
    (hj1 : 1 ≤ j) (hjM : j < span χ.D) :
    Cell.headDev (Prof.properPaddedInverse P₁) p χ.ω.width j = 0 ∧
      Cell.headDev (antiT (Prof.properPaddedInverse P₁)) p χ.ω.width j = 0 := by
  obtain ⟨h1, h2⟩ := chart_source_rows_initial (F := P₁.cells) (χ := χ) (p := p) ⟨hχ, hper⟩ hch
    P₁ 0 (by rw [SkewGluing.translate_zero]) hj1 hjM
  constructor
  · rw [headDev_zero_iff_rows]
    intro i hi k
    simp only [Matrix.sub_apply, h1 i hi k, sub_self]
  · rw [headDev_zero_iff_rows]
    intro i hi k
    simp only [Matrix.sub_apply, h2 i hi k, sub_self]

/-- **`FreeNative` of the free head from the paired sum and the covered turned head.** -/
theorem lem_free_action_native_of_pairedSum' {r p w M a : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hspD : span χ.D = M)
    {A B : ℕ} (h0 : IsPosComp (profRows P₂, profCols P₂) A B) (hl : p ≤ B - A)
    (ha : a = 1 ∨ a * p + w = B - A)
    (hIH : ∀ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
      ∀ (S : Setting p w (B - A) (compProfile h0).schur P₁ P₂) (k : ℕ), 1 ≤ k →
      k ≤ S.O₂.r → p + w < span (S.cellOf k) →
      ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = p ∧ χ'.ω.width = w ∧
        χ'.IsChartOf (S.cellOf k))
    (hKwin : WindowsAgree p χ.ω.E P₂.cells)
    (hfree : ∀ a₀ l, LargeComp P₂ p w a₀ l → ¬ (a₀ ≤ a ∧ a ≤ a₀ + l))
    (hcell : B - A = p + w → FreeHeadActionTied P₂ p M a w)
    (hsum0 : PairedSumAt (Prof.properPaddedInverse P₁) (Prof.properPaddedInverse P₂) p w 0)
    (hsumj : PairedSumAt (Prof.properPaddedInverse P₁) (Prof.properPaddedInverse P₂) p w a)
    (hturn : Cell.headDev (antiT (Prof.properPaddedInverse P₂)) p w a = 0) :
    FreeNative P₂ χ.ω p M a := by
  have ha1 : 1 ≤ a := by
    obtain ⟨-, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
    rcases ha with rfl | hat
    · exact le_rfl
    · by_contra h
      have : a = 0 := by omega
      subst this
      omega
  obtain ⟨haM, -, -⟩ := freeHead_bound_cuts hS hχ hch hper hwid hspD h0 hl ha hIH hKwin hfree
  have hsrc := source_headDev_zero hχ hper hch ha1 (by rw [hspD]; exact haM)
  rw [hwid] at hsrc
  exact lem_free_action_native_of_pairedSum hS hχ hch hper hwid hspD h0 hl ha hIH hKwin hfree hcell
    hsum0 hsumj hsrc.1 hsrc.2 hturn

end SkewRestorationClock.Grid
