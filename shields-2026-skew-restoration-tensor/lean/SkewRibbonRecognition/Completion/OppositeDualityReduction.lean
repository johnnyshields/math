-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/OppositeDualityReduction.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/OppositeDualityReduction.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/OppositeDualityReduction.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.LineDeckOppAnti
import SkewRibbonRecognition.Completion.OppDualityPos

/-!
# The reduction of `OppositeDualityAnti` to the neutral chart

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`, `ph:transpose`.  The first
response vector `landingF₁` of a non-mixed landing is read from the wave-free chart alphabet
`P / G` with `P = landingBaseP`, which carries the returned shift.  `landingF₁N` is the same vector
read from the neutral alphabet `landingNeutralP / landingBaseG` (returned coordinates set to `0`).

* `ShiftFreeEntries L s t σ`: the `PP` block and the `GG` block of the first matrix of `L` at
  `landingF₁` equal those at `landingF₁N` (the outside derivatives do not see the returned shift).
* `NeutralOppositeDuality`: `OppositeDualityAnti` with `landingF₁N` on both sides.
* `oppositeDualityAnti_of_neutral`: the reduction.  Under the shift-freeness of `L` and of `L.anti`,
  the neutral duality gives `OppositeDualityAnti` with the same `φ`.

Neither `ShiftFreeEntries` nor `NeutralOppositeDuality` is proved here; they are the named residual
hypotheses.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing Polynomial

variable (L : LandingData)

/-- The first response vector of a non-mixed landing read from the neutral alphabet. -/
noncomputable def landingF₁N (s t : ℕ) (σ : Fin (landingRows L).card) :
    OutsideP L.μ.E L.μ.width ⊕ OutsideG L.μ.E L.μ.width → CoordField (LandingCoords L) :=
  let h := chartAlphabet (landingNeutralP L) (landingBaseG L s t)
  let k := (landingRows L).card
  let B₀ := listOf (landingRows L) k
  let C₀ := listOf (landingColsOrd L t) k
  firstResponse (ordinaryFP h L.μ.period.toNat s L.δ B₀ C₀)
    (ordinaryFG h L.μ.period.toNat s L.δ B₀ C₀)
    (outsidePosP L.μ.E L.μ.width) (outsidePosG L.μ.E L.μ.width)

/-- **Shift-freeness of the `PP` and `GG` blocks of the first matrix.** -/
def ShiftFreeEntries (s t : ℕ) (σ : Fin (landingRows L).card) : Prop :=
  (∀ p p' : OutsideP L.μ.E L.μ.width,
      firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inl p) (.inl p') =
        firstMatrix (landingPC L) (landingGC L) (landingF₁N L s t σ) (.inl p) (.inl p')) ∧
    ∀ g g' : OutsideG L.μ.E L.μ.width,
      firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inr g) (.inr g') =
        firstMatrix (landingPC L) (landingGC L) (landingF₁N L s t σ) (.inr g) (.inr g')

/-- **The opposite duality on the neutral chart.** -/
def NeutralOppositeDuality (hW : L.μ.W.Nonempty) (s t s' t' : ℕ)
    (σ : Fin (landingRows L).card) (σ' : Fin (landingRows (L.anti hW)).card)
    (φ : CoordField (LandingCoords (L.anti hW)) →+* CoordField (LandingCoords L)) : Prop :=
  ∀ p p' : OutsideP L.μ.E L.μ.width, ∃ (g g' : OutsideG (L.anti hW).μ.E (L.anti hW).μ.width)
    (κ : CoordField (LandingCoords L)), κ ≠ 0 ∧ (g : ℤ) = p ∧ (g' : ℤ) = p' ∧
      φ (firstMatrix (landingPC (L.anti hW)) (landingGC (L.anti hW))
          (landingF₁N (L.anti hW) s' t' σ') (.inr g) (.inr g')) =
        κ * firstMatrix (landingPC L) (landingGC L) (landingF₁N L s t σ) (.inl p) (.inl p')

/-- **The reduction.**  `OppositeDualityAnti` follows from the neutral duality and the
shift-freeness of the entries of `L` and of `L.anti`. -/
theorem oppositeDualityAnti_of_neutral (hW : L.μ.W.Nonempty) {s t s' t' : ℕ}
    {σ : Fin (landingRows L).card} {σ' : Fin (landingRows (L.anti hW)).card}
    {φ : CoordField (LandingCoords (L.anti hW)) →+* CoordField (LandingCoords L)}
    (hN : NeutralOppositeDuality L hW s t s' t' σ σ' φ)
    (hL : ShiftFreeEntries L s t σ) (hA : ShiftFreeEntries (L.anti hW) s' t' σ') :
    OppositeDualityAnti L hW s t s' t' σ σ' φ := by
  intro p p'
  obtain ⟨g, g', κ, hκ, hg, hg', h⟩ := hN p p'
  refine ⟨g, g', κ, hκ, hg, hg', ?_⟩
  rw [hA.2 g g', hL.1 p p']
  exact h


/-- `landingF₁N` is `landingF₁` when the numerator carries no returned shift
(`landingBaseP L s = landingNeutralP L`, for instance all `R_j = 0`) and the finer is not mixed.
In particular `ShiftFreeEntries` holds trivially there, so it is non-vacuous only through the
points with `R_j ≠ 0`. -/
theorem landingF₁_eq_landingF₁N (hmix : ¬ L.μ.case.IsMixed) (s t : ℕ)
    (σ : Fin (landingRows L).card) (hP : landingBaseP L s = landingNeutralP L) :
    landingF₁ L s t σ = landingF₁N L s t σ := by
  unfold landingF₁ landingF₁N landingBaseAlphabet
  rw [if_neg hmix, hP]

theorem shiftFreeEntries_of_unshifted (hmix : ¬ L.μ.case.IsMixed) (s t : ℕ)
    (σ : Fin (landingRows L).card) (hP : landingBaseP L s = landingNeutralP L) :
    ShiftFreeEntries L s t σ := by
  have := landingF₁_eq_landingF₁N L hmix s t σ hP
  exact ⟨fun p p' => by rw [this], fun g g' => by rw [this]⟩

end SkewRibbonRecognition.Comparison
