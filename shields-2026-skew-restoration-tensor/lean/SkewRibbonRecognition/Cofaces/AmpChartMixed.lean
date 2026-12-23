-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/AmpChartMixed.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/AmpChartMixed.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/AmpChartMixed.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.AmpSpec

/-!
# The amplified chart for a mixed finer

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:two-copy-equation`
(`ph:mixed-source-chart`): at a case-(d) finer the returned series sits in the denominator,
`P_full = P' + ∑ α_{P_i} z^{r+i}`, `G_full = G' - R₁ z^{r+s} - R₂ z^{2r+s} + ∑ α_{G_j} z^{r+j}`.
The numerator and denominator of `AmpChart` carry the ordinary placement of the returned terms, so
the mixed ones are obtained by moving `returnedShift` from one to the other.

* `ampPm`, `ampGm`: the mixed numerator and denominator at horizon `M`.
* `ampGm_landing`: at the horizon of a mixed landing, `ampGm` is the landing denominator.
* `ampPm_landing`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Polynomial SkewGluing Comparison

section AmpMixed

variable (μ : MarkedInner) (M : ℕ)

/-- The mixed numerator: the ordinary one without the returned terms. -/
noncomputable def ampPm (s : ℕ) : (CoordField (AmpCoords μ M))[X] :=
  ampP μ M s - returnedShift M μ.period.toNat s (ampR μ M)

/-- The mixed denominator: the ordinary one with the returned terms subtracted. -/
noncomputable def ampGm (s t : ℕ) : (CoordField (AmpCoords μ M))[X] :=
  ampG μ M t - returnedShift M μ.period.toNat s (ampR μ M)

end AmpMixed

section Landing

variable (L : LandingData)

theorem ampGm_landing (s t : ℕ) (hmix : L.μ.case.IsMixed) :
    ampGm L.μ L.M s t = landingG L s t := by
  unfold ampGm ampG landingG landingBaseG landingWaves
  rw [if_pos hmix, add_sub_right_comm]
  rfl

theorem ampPm_landing (s : ℕ) (hmix : L.μ.case.IsMixed) :
    ampPm L.μ L.M s = landingP L s := by
  unfold ampPm ampP landingP landingBaseP landingWaves
  rw [if_pos hmix]
  simp only [add_zero]
  have key : ∀ (a b r w : (CoordField (AmpCoords L.μ L.M))[X]), a + b + r + w - r = a + b + w :=
    fun a b r w => by abel
  exact key _ _ _ _

end Landing

end SkewRibbonRecognition
