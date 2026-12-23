-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/ResponseMap.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/ResponseMap.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/ResponseMap.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.ActualCrossing
import SkewRibbonRecognition.Comparison.PulseVariation

/-!
# The responses under a change of coefficients

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, the response series before `ph:finite-block`): the
responses are computed in the entire rational solve, so a ring map of the coefficients carries the
response of a chart to the response of the image chart.

For a ring map `φ : K →+* K'` acting coefficientwise on power series, the alphabet, the response
series `ℋ_d`, the fixed block `D(u)`, the left record `L = ℋ_{s - C₀} D⁻¹` (when `det D(u)` is a
unit), the row record and the extended row record `Λ` all commute with `φ`; hence so does every
coefficient of the numerator response `F_{P_i} = Λ_{i - δ}` (`map_coeffZ_ordinaryFP`).  For a pair
of derivations intertwined by `φ` the same holds after a coefficientwise variation
(`map_coeffZ_serDer`).

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries Matrix

variable {K K' : Type*} [CommRing K] [CommRing K'] (φ : K →+* K')

theorem map_nonsing_inv {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n K)
    (hA : IsUnit A.det) : (A⁻¹).map φ = (A.map φ)⁻¹ := by
  have hA' : IsUnit (A.map φ).det := by
    rw [show (A.map φ).det = φ A.det from (RingHom.map_det φ A).symm]; exact hA.map φ
  refine (Matrix.inv_eq_left_inv ?_).symm
  rw [← Matrix.map_mul, Matrix.nonsing_inv_mul A hA, Matrix.map_one _ φ.map_zero φ.map_one]

theorem alphabet_map (H : K⟦X⟧) (m : ℤ) :
    alphabet (PowerSeries.map φ H) m = φ (alphabet H m) := by
  unfold alphabet
  split_ifs <;> simp

theorem respSeries_map (h : ℤ → K) (r : ℕ) (d : ℤ) :
    respSeries (fun m => φ (h m)) r d = PowerSeries.map φ (respSeries h r d) := by
  ext n; simp [respSeries]

variable {k : ℕ}

theorem fixedBlock_map (h : ℤ → K) (r : ℕ) (B₀ C₀ : Fin k → ℤ) :
    fixedBlock (fun m => φ (h m)) r B₀ C₀ = (fixedBlock h r B₀ C₀).map (PowerSeries.map φ) := by
  ext b c; simp [fixedBlock, respSeries_map]

theorem leftRecord_map (h : ℤ → K) (r : ℕ) (s : ℤ) (B₀ C₀ : Fin k → ℤ)
    (hD : IsUnit (fixedBlock h r B₀ C₀).det) (b : Fin k) :
    leftRecord (fun m => φ (h m)) r s B₀ C₀ b = PowerSeries.map φ (leftRecord h r s B₀ C₀ b) := by
  unfold leftRecord
  rw [fixedBlock_map, ← map_nonsing_inv (PowerSeries.map φ) _ hD]
  simp only [vecMul, dotProduct, map_sum, map_mul, Matrix.map_apply, respSeries_map]

theorem rowRecordAt_map (h : ℤ → K) (r : ℕ) (s : ℤ) (B₀ C₀ : Fin k → ℤ)
    (hD : IsUnit (fixedBlock h r B₀ C₀).det) (β : ℤ) :
    rowRecordAt (fun m => φ (h m)) r s B₀ C₀ β
      = PowerSeries.map φ (rowRecordAt h r s B₀ C₀ β) := by
  unfold rowRecordAt
  split_ifs
  · exact leftRecord_map φ h r s B₀ C₀ hD _
  · simp

theorem lambdaSeries_map (h : ℤ → K) (r : ℕ) (s : ℤ) (B₀ C₀ : Fin k → ℤ)
    (hD : IsUnit (fixedBlock h r B₀ C₀).det) (b : ℤ) :
    lambdaSeries (fun m => φ (h m)) r s B₀ C₀ b
      = PowerSeries.map φ (lambdaSeries h r s B₀ C₀ b) := by
  unfold lambdaSeries lambdaBase
  split_ifs <;> simp [rowRecordAt_map φ h r s B₀ C₀ hD]

theorem coeffZ_map (n : ℤ) (f : K⟦X⟧) : coeffZ n (PowerSeries.map φ f) = φ (coeffZ n f) := by
  unfold coeffZ; split_ifs <;> simp

/-- **A ring map carries the numerator responses of a chart to those of the image chart.** -/
theorem map_coeffZ_ordinaryFP (H : K⟦X⟧) (r : ℕ) (s δ : ℤ) (B₀ C₀ : Fin k → ℤ)
    (hD : IsUnit (fixedBlock (alphabet H) r B₀ C₀).det) (i n : ℤ) :
    φ (coeffZ n (ordinaryFP (alphabet H) r s δ B₀ C₀ i))
      = coeffZ n (ordinaryFP (alphabet (PowerSeries.map φ H)) r s δ B₀ C₀ i) := by
  have e : alphabet (PowerSeries.map φ H) = fun m => φ (alphabet H m) :=
    funext (alphabet_map φ H)
  rw [e]
  simp only [ordinaryFP]
  rw [lambdaSeries_map φ _ r s B₀ C₀ hD, coeffZ_map]

/-- **A ring map intertwining two derivations carries the variation of a series.** -/
theorem map_serDer [Algebra ℚ K] [Algebra ℚ K'] (d : Derivation ℚ K K) (d' : Derivation ℚ K' K')
    (hφ : ∀ x, φ (d x) = d' (φ x)) (f : K⟦X⟧) :
    PowerSeries.map φ (serDer d f) = serDer d' (PowerSeries.map φ f) := by
  ext n; simp [hφ]

/-- **A ring map carries the varied numerator responses.** -/
theorem map_coeffZ_serDer_ordinaryFP [Algebra ℚ K] [Algebra ℚ K'] (d : Derivation ℚ K K)
    (d' : Derivation ℚ K' K') (hφ : ∀ x, φ (d x) = d' (φ x)) (H : K⟦X⟧) (r : ℕ) (s δ : ℤ)
    (B₀ C₀ : Fin k → ℤ) (hD : IsUnit (fixedBlock (alphabet H) r B₀ C₀).det) (i n : ℤ) :
    φ (coeffZ n (serDer d (ordinaryFP (alphabet H) r s δ B₀ C₀ i)))
      = d' (coeffZ n (ordinaryFP (alphabet (PowerSeries.map φ H)) r s δ B₀ C₀ i)) := by
  have e : alphabet (PowerSeries.map φ H) = fun m => φ (alphabet H m) :=
    funext (alphabet_map φ H)
  rw [← coeffZ_map, map_serDer φ d d' hφ, e]
  simp only [ordinaryFP]
  rw [lambdaSeries_map φ _ r s B₀ C₀ hD]
  unfold coeffZ
  split_ifs <;> simp

end SkewRibbonRecognition.Comparison
