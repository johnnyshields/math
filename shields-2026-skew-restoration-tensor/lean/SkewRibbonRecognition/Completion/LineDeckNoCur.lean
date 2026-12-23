-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/LineDeckNoCur.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/LineDeckNoCur.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/LineDeckNoCur.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.LineDeckWaveCur
import SkewRibbonRecognition.Completion.LineDeckRotCard
import SkewRibbonRecognition.Completion.LineDeckShape

/-!
# The consumers of the pure `PG` dichotomy without a wave-current hypothesis

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:effective-current`, `ph:gradient`: the
effective current on every wave chart is derived at the first grade of the keyed difference
(`landingWaveCurrents_of_first`), so the denominator block and the consumers of the dichotomy no
longer take it as a hypothesis.

* `landingGG_zero_first`: the denominator block from `EmptyBaselineHyp` alone.
* `landingBranchI_of_opposite_rot'`: `LandingBranchI` from `EmptyRotSameData` and the duality.
* `ordinaryShape_of_landing_pg_rot'`, `ordinaryShape_of_landing_signfree_pg_rot'`,
  `emptyShape_of_landing_pg_rot'`: the shape theorems over the clipped wave transports.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing Endpoints

variable {L : LandingData} {s t r v Q β τ : ℕ}

/-- **The denominator block of the first matrix from the baseline data alone.** -/
theorem landingGG_zero_first (Hb : EmptyBaselineHyp L s t r v (natRows L) (natCols L t) Q β τ)
    (σ : Fin (landingRows L).card) :
    ∀ g g' : OutsideG L.μ.E L.μ.width,
      firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inr g) (.inr g') = 0 := by
  have hc := Hb.hc
  have hph : L.μ.HasPhases s t := Hb.hph
  have nl := natListFacts hc hph
  have hr : r = L.μ.period.toNat := by
    have := Hb.hr
    omega
  obtain ⟨μ, hμ, hfirst⟩ := exists_first_grade L
  have hcur := landingWaveCurrents_of_first Hb μ hfirst
  have d := wholeData_ordinary_landing Hb.o hc hph μ hμ hfirst hcur
  have hk := fineKilling_ordinary_landing Hb.o hc hph μ hμ hfirst hcur
  exact landingGG_zero_empty Hb hr (Nat.zero_le _) σ nl.hB nl.hC d hk
    (fun a _ haM g => denWaveCurrent_of_empty L Hb g a haM)

/-- **`LandingBranchI` from the baseline data of the pair and the duality**, with no wave-current
hypothesis. -/
theorem landingBranchI_of_opposite_rot'
    (D : EmptyRotSameData L s t r v (natRows L) (natCols L t) Q β τ)
    (hr : r = L.μ.period.toNat) (σ : Fin (landingRows L).card)
    (σ' : Fin (landingRows L.rotate).card)
    (φ : CoordField (LandingCoords L.rotate) →+* CoordField (LandingCoords L))
    (hdual : OppositeDuality L s t σ σ' φ) : LandingBranchI L s t σ := by
  have hc := D.H.hc
  have hph : L.μ.HasPhases s t := D.H.hph
  have nl := natListFacts hc hph
  obtain ⟨μ, hμ, hfirst⟩ := exists_first_grade L
  have hcur := landingWaveCurrents_of_first D.H μ hfirst
  have d := wholeData_ordinary_landing D.H.o hc hph μ hμ hfirst hcur
  have hk := fineKilling_ordinary_landing D.H.o hc hph μ hμ hfirst hcur
  exact landingBranchI_of_opposite_empty D.H hr (Nat.zero_le _) σ nl.hB nl.hC d hk
    (fun a _ haM g => denWaveCurrent_of_empty L D.H g a haM) σ' φ hdual
    (landingGG_zero_first D.toRotNat σ')

/-- **`OrdinaryShape` at an ordinary landing** over the clipped wave transports, from the
dichotomy, with the wave current derived. -/
theorem ordinaryShape_of_landing_pg_rot'
    (D : RotSameData L s t r v (natRows L) (natCols L t) Q β τ) (hτ : τ ≤ 1)
    (T : WaveTransportsRot L s t r v (natRows L) (natCols L t) Q β)
    (σ : Fin (landingRows L).card) (hI : LandingBranchI L s t σ) : OrdinaryShape L s t σ := by
  obtain ⟨μ, hμ, hfirst⟩ := exists_first_grade L
  exact ordinaryShape_of_landing_pg_rot D hτ T μ hμ hfirst
    (landingWaveCurrents_of_first D.H.toEmpty μ hfirst) σ hI

/-- **`OrdinaryShape` without the sign condition on `δ`**, with the wave current derived. -/
theorem ordinaryShape_of_landing_signfree_pg_rot'
    (D : EmptyRotSameData L s t r v (natRows L) (natCols L t) Q β τ) (hτ : τ ≤ 1)
    (T : WaveTransportsRot L s t r v (natRows L) (natCols L t) Q β)
    (σ : Fin (landingRows L).card) (hI : LandingBranchI L s t σ) : OrdinaryShape L s t σ := by
  obtain ⟨μ, hμ, hfirst⟩ := exists_first_grade L
  exact ordinaryShape_of_landing_signfree_pg_rot D hτ T μ hμ hfirst
    (landingWaveCurrents_of_first D.H μ hfirst) σ hI

/-- **`OrdinaryShape` at an empty finer**, with the wave current derived. -/
theorem emptyShape_of_landing_pg_rot' {r v Q β τ : ℕ}
    (D : EmptyRotSameData L 0 0 r v (natRows L) (natCols L 0) Q β τ) (hτ : τ ≤ 1)
    (T : WaveTransportsRot L 0 0 r v (natRows L) (natCols L 0) Q β)
    (σ : Fin (landingRows L).card) (hI : LandingBranchI L 0 0 σ) : OrdinaryShape L 0 0 σ :=
  ordinaryShape_of_landing_signfree_pg_rot' D hτ T σ hI

end SkewRibbonRecognition.Comparison
