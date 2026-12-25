/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Cited.Discharge
import SkewExistenceAyb.Coefficient.PortTemplate

/-!
# The port quotient from a common template

`lem:port-quotient`, with the cited statements discharged.
-/

namespace SkewExistenceAyb.Cited

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Induction SkewExistenceAyb.Grids
open PowerSeries
variable {A T : Diagram}
open SkewExistenceAyb.Coefficient

/-- **`lem:port-quotient`.** -/
theorem portQuotientTemplate (hA : IsConnectedSkew A) (hT : IsConnectedSkew T)
    (h : cellSchur A = cellSchur T) {f : ℕ} (hf : 2 ≤ f) (hfA : f ≤ span A / 2)
    (ht : CommonTemplate f A T) :
    ∃ (χ : Chart) (E : Diagram) (hχ : χ.IsProperLegal)
      (hχ' : (⟨E, χ.ω⟩ : Chart).IsProperLegal),
      χ.IsChartOf A ∧ (⟨E, χ.ω⟩ : Chart).IsChartOf T ∧ χ.period = f ∧
      cellSchur χ.D = cellSchur E ∧
      ∃ S : PowerSeries HField, constantCoeff S = 1 ∧
        (∀ k ≤ span A, coeff k (ratio hA hT) = coeff k (expand f (by omega) S)) ∧
        (∀ k ≤ span A, uA hT k = coeff k (expand f (by omega) S * mk (uA hA))) ∧
        (∀ τ, (∀ j < τ, uA hχ.1 j = uA hχ'.1 j) → uA hχ.1 τ ≠ uA hχ'.1 τ →
          (∀ j, 0 < j → j < τ → coeff j S = 0) ∧ coeff τ S ≠ 0) ∧
      ∃ (w : ℕ) (pY pX : Label × ℕ) (φ : Lambda →+* HField) (W W' : PowerSeries HField),
        w < f ∧ Frame χ.ω A f (span χ.D) w pY pX ∧
        (∀ p ∈ MvPolynomial.supported ℚ (lettersBelow (span χ.D)), p ≠ 0 → φ p ≠ 0) ∧
        S * W = W' ∧
        (∀ j, ∀ P Q : Lambda, P ∈ MvPolynomial.supported ℚ (lettersBelow (span χ.D)) →
          Q ∈ MvPolynomial.supported ℚ (lettersBelow (span χ.D)) → Q ≠ 0 →
          uA hχ.1 j = algebraMap Lambda HField P / algebraMap Lambda HField Q →
          coeff j W = φ P / φ Q) ∧
        (∀ j, ∀ P Q : Lambda, P ∈ MvPolynomial.supported ℚ (lettersBelow (span χ.D)) →
          Q ∈ MvPolynomial.supported ℚ (lettersBelow (span χ.D)) → Q ≠ 0 →
          uA hχ'.1 j = algebraMap Lambda HField P / algebraMap Lambda HField Q →
          coeff j W' = φ P / φ Q) ∧
        ∀ j < span χ.D,
          coeff j W = sig hA pY.1 (j * f + pY.2) / sig hA pY.1 pY.2 ∧
          coeff j (mk (fun k => φ (hPos k)) * W)
            = sig hA pX.1 (j * f + pX.2) / sig hA pX.1 pX.2 ∧
          coeff j W' = sig hT pY.1 (j * f + pY.2) / sig hT pY.1 pY.2 ∧
          coeff j (mk (fun k => φ (hPos k)) * W')
            = sig hT pX.1 (j * f + pX.2) / sig hT pX.1 pX.2 :=
  Coefficient.port_quotient_of_commonTemplate pitch fixedInnerMark faithfulComposition
    hA hT h hf hfA ht

end SkewExistenceAyb.Cited
