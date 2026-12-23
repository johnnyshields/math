-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/LineDeckLanding.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/LineDeckLanding.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/LineDeckLanding.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.LineDeckPsi
import SkewRibbonRecognition.Cofaces.LandingCurrent
import SkewRibbonRecognition.Comparison.LandingBaselineEval

/-!
# The landing evaluation of the grouped coherent cofactors

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`, "Suppose now that all
`K_a = 0`": at the evaluation `ρ = R_0`, `x_ℓ = R_ℓ`, `ε = 1` of the landing chart, the grouped
cofactor of a profile is `R_0^n` times the image of its Jacobi--Trudi deck under the injective
substitution `h_ℓ ↦ R_ℓ / R_0`.

* `landingEv_groupC`: `evalOne (landingEv L s) (groupC P q) = R_0^n ψ (deckC P q)`.
* `deckC_eq_of_landing_groupC`: equal evaluations of the grouped cofactors of two profiles with
  the same number of rows give equal Jacobi--Trudi decks.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Endpoints Comparison

namespace LineTail

variable (L : LandingData)

/-- The coordinate of `R_0` and `R_ℓ` in the landing chart. -/
def landingKappa (s : ℕ) : Option ℕ+ → LandingCoords L := landingEvCoord L s

theorem landingKappa_injective (s : ℕ) : Function.Injective (landingKappa L s) :=
  landingEvCoord_injective L s

/-- `R_0` at the landing evaluation. -/
noncomputable def landingR0 (s : ℕ) : CoordField (LandingCoords L) :=
  landingEv L s (MvPolynomial.X none)

theorem landingR0_ne_zero (s : ℕ) : landingR0 L s ≠ 0 := by
  unfold landingR0
  intro h
  have := landingEv_injective L s (h.trans (map_zero _).symm)
  exact MvPolynomial.X_ne_zero _ this

theorem landingEv_eq (s : ℕ) (p : MvPolynomial (Option ℕ+) ℚ) :
    landingEv L s p = algebraMap _ _ (MvPolynomial.rename (landingKappa L s) p) := by
  simp [landingEv, landingKappa]

theorem landing_hc (s : ℕ) (ℓ : ℤ) :
    evalOne (landingEv L s) (coherentLetter ℓ) =
      landingR0 L s * psiMap (landingKappa L s) (hh ℓ) := by
  have hR := landingR0_ne_zero L s
  by_cases hneg : ℓ < 0
  · simp [coherentLetter, hneg]
  by_cases h0 : ℓ = 0
  · subst h0
    simp [coherentLetter, landingR0]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ+, ℓ = (k : ℤ) := ⟨⟨ℓ.toNat, by omega⟩, by simp; omega⟩
    rw [hh_pnat, psiMap_X]
    have e : coherentLetter ((k : ℕ) : ℤ) =
        Polynomial.X * Polynomial.C (MvPolynomial.X (some k)) := by
      have hk : ¬ (((k : ℕ) : ℤ) = 0) := by have := k.pos; omega
      simp only [coherentLetter, dite_eq_ite]
      rw [dif_neg (by omega), dif_neg hk]
      congr 4
    rw [e, map_mul, evalOne_X, one_mul, evalOne_C, landingEv_eq]
    have : landingR0 L s = algebraMap (MvPolynomial (LandingCoords L) ℚ)
        (CoordField (LandingCoords L)) (MvPolynomial.X (landingKappa L s none)) := by
      rw [landingR0, landingEv_eq]; simp
    rw [this]
    simp only [map_mul, MvPolynomial.rename_X, Function.comp]
    field_simp

/-- **The grouped coherent cofactor at the landing evaluation.** -/
theorem landingEv_groupC {n : ℕ} (s : ℕ) (P : Profile n) (q : ℤ) :
    evalOne (landingEv L s) (groupC P q) =
      landingR0 L s ^ n * psiMap (landingKappa L s) (deckC P q) :=
  eval_groupC (evalOne (landingEv L s)) (psiMap (landingKappa L s)) (landingR0 L s) P
    (landing_hc L s) q

/-- **Equal evaluated grouped cofactors give equal Jacobi--Trudi decks.** -/
theorem deckC_eq_of_landing_groupC {n : ℕ} (s : ℕ) {P P' : Profile n} (q : ℤ)
    (h : evalOne (landingEv L s) (groupC P q) = evalOne (landingEv L s) (groupC P' q)) :
    deckC P q = deckC P' q := by
  rw [landingEv_groupC, landingEv_groupC] at h
  have hR := pow_ne_zero n (landingR0_ne_zero L s)
  exact psiMap_injective _ (landingKappa_injective L s) (mul_left_cancel₀ hR h)

end LineTail

end SkewRibbonRecognition
