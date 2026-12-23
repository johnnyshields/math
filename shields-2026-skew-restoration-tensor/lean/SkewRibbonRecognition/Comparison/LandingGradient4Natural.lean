-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingGradient4Natural.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingGradient4Natural.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingGradient4Natural.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingGradient2Landing

/-!
# Naturality of the alphabet, the matrix inverse and the row record under a field map

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`, equation
`ph:ordinary-baseline` ("after summing the two coarse orientations"): the half-turn landing is read
in the coordinates of the landing through a field homomorphism, and the row record is carried along.

For a ring homomorphism `φ : K →+* K'` of fields, the alphabet `h_n = [z^n] (P / G)`
(`chartAlphabet_map`), the inverse of a matrix of power series (`map_matrix_inv_powerSeries`),
the left record, and the row record at a row value (`rowRecordAt_mapField`) commute with `φ`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Polynomial

section Field

variable {K K' : Type*} [Field K] [Field K'] (φ : K →+* K')

theorem map_powerSeries_inv (g : PowerSeries K) :
    PowerSeries.map φ g⁻¹ = (PowerSeries.map φ g)⁻¹ := by
  by_cases h : PowerSeries.constantCoeff g = 0
  · have h1 : g⁻¹ = 0 := PowerSeries.inv_eq_zero.mpr h
    have h2 : PowerSeries.constantCoeff (PowerSeries.map φ g) = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, h, map_zero]
    rw [h1, map_zero, PowerSeries.inv_eq_zero.mpr h2]
  · have h2 : PowerSeries.constantCoeff (PowerSeries.map φ g) ≠ 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact fun h0 => h ((map_eq_zero φ).mp h0)
    refine (PowerSeries.eq_inv_iff_mul_eq_one h2).mpr ?_
    rw [← map_mul, PowerSeries.inv_mul_cancel _ h, map_one]

theorem chartAlphabet_map (P G : Polynomial K) (n : ℤ) :
    φ (if n < 0 then 0 else PowerSeries.coeff n.toNat
        ((P : PowerSeries K) * (G : PowerSeries K)⁻¹)) =
      if n < 0 then 0 else PowerSeries.coeff n.toNat
        (((P.map φ : Polynomial K') : PowerSeries K') * ((G.map φ : Polynomial K') :
          PowerSeries K')⁻¹) := by
  split_ifs
  · exact map_zero _
  · rw [← PowerSeries.coeff_map, map_mul, map_powerSeries_inv, Polynomial.polynomial_map_coe,
      Polynomial.polynomial_map_coe]

end Field

section Matrix

variable {K K' : Type*} [Field K] [Field K'] (φ : K →+* K')

theorem ringInverse_map_powerSeries (d : PowerSeries K) :
    Ring.inverse (PowerSeries.map φ d) = PowerSeries.map φ (Ring.inverse d) := by
  have hc : PowerSeries.constantCoeff (PowerSeries.map φ d) = φ (PowerSeries.constantCoeff d) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
  by_cases h : PowerSeries.constantCoeff d = 0
  · have h1 : ¬ IsUnit d := fun hu => by
      have := PowerSeries.isUnit_iff_constantCoeff.mp hu
      rw [h] at this
      exact not_isUnit_zero this
    have h2 : ¬ IsUnit (PowerSeries.map φ d) := fun hu => by
      have := PowerSeries.isUnit_iff_constantCoeff.mp hu
      rw [hc, h, map_zero] at this
      exact not_isUnit_zero this
    rw [Ring.inverse_non_unit _ h1, Ring.inverse_non_unit _ h2, map_zero]
  · have h1 : IsUnit d := PowerSeries.isUnit_iff_constantCoeff.mpr (Ne.isUnit h)
    have h2 : IsUnit (PowerSeries.map φ d) :=
      PowerSeries.isUnit_iff_constantCoeff.mpr (Ne.isUnit (by
        rw [hc]; exact fun h0 => h ((map_eq_zero φ).mp h0)))
    refine (h2.mul_right_inj).mp ?_
    rw [Ring.mul_inverse_cancel _ h2, ← map_mul, Ring.mul_inverse_cancel _ h1, map_one]


theorem matrix_inv_map_powerSeries {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m (PowerSeries K)) :
    (A.map (PowerSeries.map φ))⁻¹ = (A⁻¹).map (PowerSeries.map φ) := by
  have h1 : (A.map (PowerSeries.map φ)).det = PowerSeries.map φ A.det :=
    (RingHom.map_det (PowerSeries.map φ) A).symm
  have h2 : (A.map (PowerSeries.map φ)).adjugate = A.adjugate.map (PowerSeries.map φ) :=
    (RingHom.map_adjugate (PowerSeries.map φ) A).symm
  rw [Matrix.inv_def, Matrix.inv_def, h1, h2, ringInverse_map_powerSeries]
  ext i j
  simp

theorem respSeries_mapField (h : ℤ → K) (r : ℕ) (d : ℤ) :
    respSeries (fun n => φ (h n)) r d = PowerSeries.map φ (respSeries h r d) := by
  ext n
  simp [respSeries]

theorem fixedBlock_mapField {k : ℕ} (h : ℤ → K) (r : ℕ) (B₀ C₀ : Fin k → ℤ) :
    fixedBlock (fun n => φ (h n)) r B₀ C₀ = (fixedBlock h r B₀ C₀).map (PowerSeries.map φ) := by
  ext b c
  simp [fixedBlock, respSeries_mapField]

theorem leftRecord_mapField {k : ℕ} (h : ℤ → K) (r : ℕ) (s : ℤ) (B₀ C₀ : Fin k → ℤ) :
    leftRecord (fun n => φ (h n)) r s B₀ C₀ =
      fun b => PowerSeries.map φ (leftRecord h r s B₀ C₀ b) := by
  unfold leftRecord
  rw [fixedBlock_mapField, matrix_inv_map_powerSeries]
  have : (fun c => respSeries (fun n => φ (h n)) r (s - C₀ c)) =
      fun c => PowerSeries.map φ (respSeries h r (s - C₀ c)) :=
    funext fun c => respSeries_mapField φ h r _
  rw [this]
  funext b
  exact ((RingHom.map_vecMul (PowerSeries.map φ) _ _) b).symm

/-- The row record at a row value is natural in the alphabet. -/
theorem rowRecordAt_mapField {k : ℕ} (h : ℤ → K) (r : ℕ) (s : ℤ) (B₀ C₀ : Fin k → ℤ) (β : ℤ) :
    rowRecordAt (fun n => φ (h n)) r s B₀ C₀ β =
      PowerSeries.map φ (rowRecordAt h r s B₀ C₀ β) := by
  classical
  unfold rowRecordAt
  split_ifs with hb
  · rw [leftRecord_mapField]
  · exact (map_zero _).symm

end Matrix

end SkewRibbonRecognition.Comparison
