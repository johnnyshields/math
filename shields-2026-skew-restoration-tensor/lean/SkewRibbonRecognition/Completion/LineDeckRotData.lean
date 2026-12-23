-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/LineDeckRotData.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/LineDeckRotData.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/LineDeckRotData.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.LineDeckOpposite
import SkewRibbonRecognition.Comparison.ClippedWaveLanding
import SkewRibbonRecognition.Comparison.LandingFirstRespBlock

/-!
# The denominator block of the first matrix at a landing, from the baseline data alone

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`, `ph:first-grade`: for two
distinct connected coequal coarse boards some entry of the keyed adjugate difference is nonzero
(`ph:all-J`), so the difference has a first nonzero grade.  With it the whole data and the
killing data of the native lists are derived from the baseline data and the effective current of
the whole chart, and the denominator block of the first matrix vanishes.

* `exists_first_grade`: the first nonzero grade of the adjugate difference of a landing.
* `landingGG_zero_nat`: the denominator block from `EmptyBaselineHyp` at the native lists and
  `LandingWaveCurrents` at the first grade; the effective currents of the denominator wave charts
  are derived (`denWaveCurrent_of_empty`).
* `landingBranchI_of_opposite_nat`: `LandingBranchI` from the data of `L` and of `L.rotate` as
  landings in their own right, and the duality.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing Endpoints

variable {L : LandingData}

/-- **The adjugate difference of a landing has a first nonzero grade.** -/
theorem exists_first_grade (L : LandingData) :
    ∃ μ : ℕ, (∃ j k, gradeDiff μ (cellProfile L.V).2 (cellProfile L.V').2 j k ≠ 0) ∧
      ∀ g < μ, ∀ j k, gradeDiff g (cellProfile L.V).2 (cellProfile L.V').2 j k = 0 := by
  classical
  have hex : ∃ μ : ℕ, ∃ j k, gradeDiff μ (cellProfile L.V).2 (cellProfile L.V').2 j k ≠ 0 := by
    by_contra hall
    push_neg at hall
    obtain ⟨a, -, -, hJ⟩ := LineTail.exists_allJ_ne_zero L 0
    have hall' : ∀ j k : ℤ, adjDiff (cellProfile L.V).2 (cellProfile L.V').2 j k = 0 := by
      intro j k
      apply LineTail.genMap_injective L 0
      rw [LineTail.genMap_adjDiffZ, map_zero]
      have : absAdj (cellProfile L.V).2 j k - absAdj (cellProfile L.V').2 j k = 0 := by
        refine Polynomial.ext fun μ => ?_
        have := hall μ j k
        simpa [gradeDiff, gradeAdj, Polynomial.coeff_sub] using this
      rw [this, map_zero]
    apply hJ
    unfold allJ
    simp [hall']
  refine ⟨Nat.find hex, Nat.find_spec hex, fun g hg j k => ?_⟩
  by_contra h
  exact Nat.find_min hex hg ⟨j, k, h⟩

/-- **The denominator block of the first matrix from the baseline data.**  At the native lists,
the whole data and the killing data are derived at the first grade of the difference, from the
effective current `hcur` of the whole chart; the denominator wave currents are derived. -/
theorem landingGG_zero_nat {s t r v : ℕ} {Q β τ : ℕ}
    (Hb : EmptyBaselineHyp L s t r v (natRows L) (natCols L t) Q β τ)
    (hcur : ∀ μ, LandingWaveCurrents L s t μ) (σ : Fin (landingRows L).card) :
    ∀ g g' : OutsideG L.μ.E L.μ.width,
      firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inr g) (.inr g') = 0 := by
  have hc := Hb.hc
  have hph : L.μ.HasPhases s t := Hb.hph
  have nl := natListFacts hc hph
  have hr : r = L.μ.period.toNat := by
    have := Hb.hr
    omega
  obtain ⟨μ, hμ, hfirst⟩ := exists_first_grade L
  have d := wholeData_ordinary_landing Hb.o hc hph μ hμ hfirst (hcur μ)
  have hk := fineKilling_ordinary_landing Hb.o hc hph μ hμ hfirst (hcur μ)
  exact landingGG_zero_empty Hb hr (Nat.zero_le _) σ nl.hB nl.hC d hk
    (fun a _ haM g => denWaveCurrent_of_empty L Hb g a haM)

/-- **`LandingBranchI` from the data of the two landings and the duality.**  `L` and `L.rotate`
each carry their own baseline data at their own native lists and the effective current of their
whole chart; `OppositeDuality` is the paper's `G*' = -(c/R_0) P'`.  The whole data and the
killing data of `L` are derived. -/
theorem landingBranchI_of_opposite_nat {s t r v Q β τ r' v' Q' β' τ' : ℕ}
    (Hb : EmptyBaselineHyp L s t r v (natRows L) (natCols L t) Q β τ)
    (hr : r = L.μ.period.toNat) (hcur : ∀ μ, LandingWaveCurrents L s t μ)
    (σ : Fin (landingRows L).card)
    (HbRot : EmptyBaselineHyp L.rotate s t r' v' (natRows L.rotate) (natCols L.rotate t)
      Q' β' τ')
    (hcurRot : ∀ μ, LandingWaveCurrents L.rotate s t μ)
    (σ' : Fin (landingRows L.rotate).card)
    (φ : CoordField (LandingCoords L.rotate) →+* CoordField (LandingCoords L))
    (hdual : OppositeDuality L s t σ σ' φ) :
    LandingBranchI L s t σ := by
  have hc := Hb.hc
  have hph : L.μ.HasPhases s t := Hb.hph
  have nl := natListFacts hc hph
  obtain ⟨μ, hμ, hfirst⟩ := exists_first_grade L
  have d := wholeData_ordinary_landing Hb.o hc hph μ hμ hfirst (hcur μ)
  have hk := fineKilling_ordinary_landing Hb.o hc hph μ hμ hfirst (hcur μ)
  exact landingBranchI_of_opposite_empty Hb hr (Nat.zero_le _) σ nl.hB nl.hC d hk
    (fun a _ haM g => denWaveCurrent_of_empty L Hb g a haM) σ' φ hdual
    (landingGG_zero_nat HbRot hcurRot σ')

end SkewRibbonRecognition.Comparison
