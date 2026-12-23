-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedWaveTwoDer.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedWaveTwoDer.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedWaveTwoDer.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MixedThetaPulse2
import SkewRibbonRecognition.Cofaces.MixedWaveOrientation

/-!
# Two denominator pulses on the alphabet of a chart `H = P / G`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:matrix-powers` (the second derivative at
two cutoffs): a derivation moving only the denominator at `z^e` shifts the alphabet of
`H = P G⁻¹` onto that of `-H G⁻¹` and shifts that alphabet, in turn, onto the alphabet of
`2 H G⁻¹ G⁻¹`.

* `serDer_kindS_den`, `alph_der_den`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries

variable {K : Type*} [CommRing K] [Algebra ℚ K]

theorem serDer_kindS_den (d : Derivation ℚ K K) (P G Ginv : K⟦X⟧) (e : ℕ)
    (hGinv : Ginv * G = 1) (hP : ∀ m, d (coeff m P) = 0)
    (hG : ∀ m, d (coeff m G) = if m = e then 1 else 0) :
    serDer d (kindS false P Ginv) = X ^ e * (2 * (P * Ginv * Ginv * Ginv)) := by
  have hsP : serDer d P = 0 := by ext m; rw [coeff_serDer, hP]; simp
  have hi := serDer_inv_den d G Ginv e hGinv hG
  simp only [kindS, Bool.false_eq_true, ite_false]
  rw [map_neg, Derivation.leibniz, Derivation.leibniz, hi, hsP]
  simp only [smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add, smul_zero]
  ring

/-- **A denominator pulse shifts the alphabet of `H = P G⁻¹`, and again the shifted alphabet.** -/
theorem alph_der_den (d : Derivation ℚ K K) (P G Ginv : K⟦X⟧) (e : ℕ)
    (hGinv : Ginv * G = 1) (hP : ∀ m, d (coeff m P) = 0)
    (hG : ∀ m, d (coeff m G) = if m = e then 1 else 0) :
    (∀ m, d (alphabet (P * Ginv) m) = alphabet (kindS false P Ginv) (m - e)) ∧
    (∀ m, d (alphabet (kindS false P Ginv) m)
      = alphabet (2 * (P * Ginv * Ginv * Ginv)) (m - e)) := by
  refine ⟨fun m => ?_, fun m => ?_⟩
  · refine der_alphabet_of_serDer d (P * Ginv) (kindS false P Ginv) e ?_ m
    exact serDer_kind d false P G Ginv e hGinv (fun m => by simp [hP]) (fun m => by simpa using hG m)
  · exact der_alphabet_of_serDer d _ _ e (serDer_kindS_den d P G Ginv e hGinv hP hG) m

end SkewRibbonRecognition.Comparison
