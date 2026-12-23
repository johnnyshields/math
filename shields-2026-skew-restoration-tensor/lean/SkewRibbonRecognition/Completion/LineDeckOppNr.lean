-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/LineDeckOppNr.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/LineDeckOppNr.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/LineDeckOppNr.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.LineDeckHalfGrad
import SkewRibbonRecognition.Completion.LineDeckOpposite
import SkewRibbonRecognition.Completion.LineDeckNoCur

/-!
# The opposite own field with its own phases

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:transpose`, `ph:gradient`: "the opposite
field uses `s* = v - t` and its own `g_t*`", and "Each opposite normalization is rebuilt in its own
field".  The opposite own field is the chart of the half-turn finer `L.rotate = (μ*, V*, V'*)`,
read in its own rational field and at its own phases `(s', t')`; it is a rotated finer chart, not
the same chart with the coarse pair reflected.  It is needed whenever some `K_a` is nonzero,
where `V'` need not be `V*`.  The phases `(s', t')` of the half-turn finer equal `(s, t)` only for
a self-reflecting finer, so nothing here assumes `SelfData`.

* `OppositeDualityAt`: the duality of the numerator block of `L` and the denominator block of
  `L.rotate` at the phases `(s', t')` of the latter.
* `landingBranchI_of_opposite_nr`: `LandingBranchI` from the baseline data of the two charts, each
  at its own native lists and phases, and the duality; no `RotSameData`, no `SelfData`.
* `ordinaryShape_of_opposite_nr`: `OrdinaryShape` from the same data.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing Endpoints

variable {L : LandingData}

/-- **The duality between the numerator block of `L` at `(s, t)` and the denominator block of the
half-turn finer at its own phases `(s', t')`.** -/
def OppositeDualityAt (L : LandingData) (s t s' t' : ℕ) (σ : Fin (landingRows L).card)
    (σ' : Fin (landingRows L.rotate).card)
    (φ : CoordField (LandingCoords L.rotate) →+* CoordField (LandingCoords L)) : Prop :=
  ∀ p p' : OutsideP L.μ.E L.μ.width, ∃ (g g' : OutsideG L.rotate.μ.E L.rotate.μ.width)
    (κ : CoordField (LandingCoords L)), κ ≠ 0 ∧
      φ (firstMatrix (landingPC L.rotate) (landingGC L.rotate) (landingF₁ L.rotate s' t' σ')
          (.inr g) (.inr g')) =
        κ * firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inl p) (.inl p')

/-- Pure `PG` from the numerator block, with the denominator block derived. -/
theorem landingPurePG_of_PP_empty_first {s t r v Q β τ : ℕ}
    (Hb : EmptyBaselineHyp L s t r v (natRows L) (natCols L t) Q β τ)
    (σ : Fin (landingRows L).card)
    (hPP : ∀ p p' : OutsideP L.μ.E L.μ.width,
      firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inl p) (.inl p') = 0) :
    LandingPurePG L s t σ := ⟨hPP, landingGG_zero_first Hb σ⟩

/-- **`LandingBranchI` from the two charts at their own phases and the duality.** -/
theorem landingBranchI_of_opposite_nr {s t r v Q β τ s' t' r' v' Q' β' τ' : ℕ}
    (Hb : EmptyBaselineHyp L s t r v (natRows L) (natCols L t) Q β τ)
    (HbRot : EmptyBaselineHyp L.rotate s' t' r' v' (natRows L.rotate) (natCols L.rotate t')
      Q' β' τ')
    (σ : Fin (landingRows L).card) (σ' : Fin (landingRows L.rotate).card)
    (φ : CoordField (LandingCoords L.rotate) →+* CoordField (LandingCoords L))
    (hdual : OppositeDualityAt L s t s' t' σ σ' φ) : LandingBranchI L s t σ := by
  intro _
  refine landingPurePG_of_PP_empty_first Hb σ ?_
  intro p p'
  obtain ⟨g, g', κ, hκ, h⟩ := hdual p p'
  rw [landingGG_zero_first HbRot σ' g g', map_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left hκ

/-- **`OrdinaryShape` with no rotated-data hypotheses beyond the opposite chart's own baseline
data**, from the duality. -/
theorem ordinaryShape_of_opposite_nr {s t r v Q β τ s' t' r' v' Q' β' τ' : ℕ}
    (Hb : EmptyBaselineHyp L s t r v (natRows L) (natCols L t) Q β τ) (hτ : τ ≤ 1)
    (HbRot : EmptyBaselineHyp L.rotate s' t' r' v' (natRows L.rotate) (natCols L.rotate t')
      Q' β' τ')
    (σ : Fin (landingRows L).card) (σ' : Fin (landingRows L.rotate).card)
    (φ : CoordField (LandingCoords L.rotate) →+* CoordField (LandingCoords L))
    (hdual : OppositeDualityAt L s t s' t' σ σ' φ) : OrdinaryShape L s t σ :=
  ordinaryShape_of_landing_nr Hb hτ σ (landingBranchI_of_opposite_nr Hb HbRot σ σ' φ hdual)

end SkewRibbonRecognition.Comparison
