-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/IndicatorAxis.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Reduction.PortLocalize
import SkewRibbonPeriod.Empty.SeamOrient

/-!
# Periodic indicator ribbons of coprime periods lie on one axis

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:mark-pair`, `lem:one-coincident-entry`): "On the coincident side the
indicator native has `b` cells and empty overlap ... The indicator class has strict area `L < n`,
and its two actual periods `a, b` are coprime.  Full smaller-area transport and the line
alternative make both indicator natives lines in the same orientation."

`periodic_ribbons_axis`: two Schur-equal ribbons `P ∘_∅ X` and `P' ∘_∅ Y`, built from empty marks
on natives `P`, `P'` of coprime spans and outers of at least two cells, have natives that are lines
in one orientation.  The charts are the empty-mark charts, and `coprime_charts_axis` (the ribbon
classification) gives the common axis.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

/-- **Periodic indicator ribbons of coprime periods have natives on one axis.** -/
theorem periodic_ribbons_axis (hRC : RibbonClassification) {P P' X Y : Diagram}
    (hP : IsConnectedSkew P) (hP' : IsConnectedSkew P') (hP2 : 2 ≤ P.card) (hP2' : 2 ≤ P'.card)
    (hX : IsConnectedSkew X) (hY : IsConnectedSkew Y) (hX2 : 2 ≤ X.card) (hY2 : 2 ≤ Y.card)
    (hI : interior ((emptyMarkH P).compose X) = ∅)
    (hs : cellSchur ((emptyMarkH P).compose X) = cellSchur ((emptyMarkH P').compose Y))
    (hcop : Nat.Coprime (span P) (span P')) : SameAxis P P' := by
  let χ₁ : Chart := ⟨X, emptyMarkH P⟩
  let χ₂ : Chart := ⟨Y, emptyMarkH P'⟩
  have h₁ : χ₁.IsProperLegal := ⟨hX, hX2, hP2, emptyMarkH_isLegal hP⟩
  have h₂ : χ₂.IsProperLegal := ⟨hY, hY2, hP2', emptyMarkH_isLegal hP'⟩
  have c₁ : χ₁.IsChartOf ((emptyMarkH P).compose X) := ⟨0, (SkewGluing.translate_zero).symm⟩
  have c₂ : χ₂.IsChartOf ((emptyMarkH P').compose Y) := ⟨0, (SkewGluing.translate_zero).symm⟩
  have hF₁ := (emptyMarkH_isLegal hP).isConnectedSkew_compose hX
  have hF₂ := (emptyMarkH_isLegal hP').isConnectedSkew_compose hY
  have hp₁ : χ₁.period.toNat = span P := period_toNat_emptyMarkH hP
  have hp₂ : χ₂.period.toNat = span P' := period_toNat_emptyMarkH hP'
  have := coprime_charts_axis hRC hF₁ hI hF₂ hs h₁ h₂ c₁ c₂ (by rw [hp₁, hp₂]; exact hcop)
  exact this

end SkewRibbonPeriod
