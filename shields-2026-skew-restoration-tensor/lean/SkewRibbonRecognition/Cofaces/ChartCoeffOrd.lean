-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ChartCoeffOrd.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ChartCoeffOrd.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ChartCoeffOrd.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.ChartSpecialization

/-!
# The coefficients of the ordinary chart below `2r`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:source-chart`, `ph:ordinary-source-chart`): the
numerator and denominator coefficients below `2r` of the chart of a landing at an ordinary
(case (a)) finer, at a structured assignment.  The returned coefficient `R_1` enters the numerator
at `s + r`, and the denominator carries no returned term.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Polynomial SkewGluing Comparison

section Ordinary

variable {L : LandingData} (hc : L.μ.case = .a)
include hc

theorem not_isMixed_of_a : ¬ L.μ.case.IsMixed := by
  rw [hc]; rintro (h | h) <;> cases h

variable {A : Type*} [CommRing A]

/-- **The numerator coefficients below `2r`** of the ordinary chart at a structured assignment. -/
theorem coeff_chartP_specC_ord (Pt Gt Rt : ℕ → A) (s : ℕ) {e : ℕ}
    (he : e < 2 * L.μ.period.toNat) :
    (chartP L (specC L Pt Gt Rt) s).coeff e =
      (if e ∈ lowPPositions L then Pt e else 0) +
        (if (e : ℤ) ∈ availableRows L.μ.E L.μ.width then Pt e else 0) +
        (if e = s + L.μ.period.toNat then Rt 1 else 0) +
        (if L.μ.period.toNat ≤ e ∧ ((e - L.μ.period.toNat : ℕ) : ℤ) ∈
          availableRows L.μ.E L.μ.width then Pt e else 0) := by
  have hM : 2 ≤ L.M := by have := L.span_ge; unfold LandingData.M; omega
  unfold chartP
  rw [ite_eq_right (not_isMixed_of_a hc), coeff_add, coeff_add, coeff_add]
  congr 1
  · congr 1
    · congr 1
      · exact coeff_lowSum _ _ e
      · exact coeff_outsideSum (availableRows_pos L) Pt e
    · exact coeff_returnedShift_low _ _ _ _ (by omega) he
  · exact coeff_wavesSum (availableRows_pos L) Pt hM he

/-- **The denominator coefficients below `2r`** of the ordinary chart at a structured assignment. -/
theorem coeff_chartG_specC_ord (Pt Gt Rt : ℕ → A) (s t : ℕ) {e : ℕ}
    (he : e < 2 * L.μ.period.toNat) :
    (chartG L (specC L Pt Gt Rt) s t).coeff e =
      (if e = t then 1 else 0) + (if e ∈ lowGPositions L t then Gt e else 0) +
        (if (e : ℤ) ∈ availableCols L.μ.E L.μ.width then Gt e else 0) +
        (if L.μ.period.toNat ≤ e ∧ ((e - L.μ.period.toNat : ℕ) : ℤ) ∈
          availableCols L.μ.E L.μ.width then Gt e else 0) := by
  have hM : 2 ≤ L.M := by have := L.span_ge; unfold LandingData.M; omega
  unfold chartG
  rw [ite_eq_right (not_isMixed_of_a hc), sub_zero, coeff_add, coeff_add, coeff_add, coeff_X_pow]
  congr 1
  · congr 1
    · congr 1
      exact coeff_lowSum _ _ e
    · exact coeff_outsideSum (availableCols_pos L) Gt e
  · exact coeff_wavesSum (availableCols_pos L) Gt hM he

end Ordinary

end SkewRibbonRecognition
