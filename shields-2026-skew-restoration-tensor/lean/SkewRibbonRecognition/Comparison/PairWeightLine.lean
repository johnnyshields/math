-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/PairWeightLine.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/PairWeightLine.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/PairWeightLine.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.FineWeight
import SkewRibbonRecognition.Comparison.LandingStageC2Whole

/-!
# The weight line of a nonzero `PG` entry of the first matrix

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:first-response` (the ordinary pair,
`ph:ordinary-pair`): a `PG` entry of the fine first matrix is a rational constant, and a nonzero one
has weight zero, which is the line `i_p + i_g = s + r + δ + t` of its two positions.

* `fineA_PG_rat`: the `PG` entries of the first matrix are rational constants, from the clock-only
  hypothesis of `coherentForm_of_clock_only`.
* `fineWeight_rat`: the weight scaling kills a rational constant.
* `pair_line_of_ne_zero`: a nonzero `PG` entry forces `i_p + i_g = s + r + δ + t`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries

attribute [local instance] Classical.propDecidable

noncomputable local instance (priority := 2000) oreAlgL {ι : Type*} : Algebra ℚ (CoordField ι) :=
  OreLocalization.instAlgebra

variable {L : LandingData} {k : ℕ} {s t : ℕ} {δ : ℤ} {B₀ C₀ : Fin k → ℤ}

/-- **The `PG` entries of the first matrix are rational constants.** -/
theorem fineA_PG_rat (hs : s ∈ lowPPositions L)
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat B₀ C₀).det)
    (hAvan : ∀ c, c ≠ clockCoord L s → ∀ o j,
      partialField c (fineA t L.μ.period.toNat s δ B₀ C₀ o j) = 0)
    (p : OutsideP L.μ.E L.μ.width) (g : OutsideG L.μ.E L.μ.width) :
    ∃ q : ℚ, fineA t L.μ.period.toNat s δ B₀ C₀ (.inl p) (.inr g) = (q : CoordField (FineCoords L)) := by
  obtain ⟨q, hq⟩ := exists_rat_of_partialField_eq_zero
    (clockScaled (coordElt (clockCoord L s)) (fineA t L.μ.period.toNat s δ B₀ C₀) (.inl p) (.inr g))
    fun c => by
      by_cases hc : c = clockCoord L s
      · subst hc; exact partialField_clockScaled_clock hs hD hAvan _ _
      · exact partialField_clockScaled_ne c hc (hAvan c hc) _ _
  exact ⟨q, by simpa [clockScaled] using hq⟩

/-- **The weight scaling kills a rational constant.** -/
theorem fineWeight_rat (t : ℕ) (q : ℚ) : fineWeight L t (q : CoordField (FineCoords L)) = 0 := by
  have : (q : CoordField (FineCoords L)) = algebraMap ℚ _ q := by simp
  rw [this]; exact (fineWeight L t).map_algebraMap q

/-- **The weight line.**  A nonzero `PG` entry of the first matrix lies on
`i_p + i_g = s + r + δ + t`. -/
theorem pair_line_of_ne_zero
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat B₀ C₀).det)
    (p : OutsideP L.μ.E L.μ.width) (g : OutsideG L.μ.E L.μ.width) (q : ℚ) (hq0 : q ≠ 0)
    (hq : fineA t L.μ.period.toNat s δ B₀ C₀ (.inl p) (.inr g) = (q : CoordField (FineCoords L))) :
    (p.val.toNat : ℤ) + g.val.toNat = s + L.μ.period.toNat + δ + t := by
  have h := fineWeight_fineA (L := L) t L.μ.period.toNat s δ B₀ C₀ hD (.inl p) (.inr g)
  rw [hq, fineWeight_rat] at h
  have hq' : (q : CoordField (FineCoords L)) ≠ 0 := by exact_mod_cast hq0
  have h2 := (mul_eq_zero.mp h.symm).resolve_right hq'
  have h3 : (s + L.μ.period.toNat + δ + t - (inPos L (.inl p) : ℤ) - (inPos L (.inr g) : ℤ) : ℤ) = 0 := by
    exact_mod_cast h2
  simp only [inPos, Sum.elim_inl, Sum.elim_inr] at h3
  omega

end SkewRibbonRecognition.Comparison
