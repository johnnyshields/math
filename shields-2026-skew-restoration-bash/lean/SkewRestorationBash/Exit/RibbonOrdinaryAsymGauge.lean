/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryPinchRows
import SkewRestorationBash.OrdinaryRemotePoleValues

/-!
# Normalization by an affine cap gauge stays polynomial

A cap gauge whose center and slope are images of series over the lower field is, on the inclusive
band, the image of a unipotent series over the polynomial ring in the pole variable.  Conjugating
the image of a constant matrix by it is therefore the image of a polynomial matrix.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial

variable {L K : Type*} [Field L] [Field K] {w : ℕ}

theorem constantCoeff_map' {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (p : PowerSeries R) : PowerSeries.constantCoeff (PowerSeries.map f p) =
      f (PowerSeries.constantCoeff p) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]

theorem powerSeriesToeplitz_map (e : L[X] →+* K) (p : PowerSeries L[X]) :
    powerSeriesToeplitz w (PowerSeries.map e p) = (powerSeriesToeplitz w p).map e := by
  apply Matrix.ext
  intro i j
  change Shields.toeplitzLower (fun n => PowerSeries.coeff n (PowerSeries.map e p)) (w + 1) i j =
    e (Shields.toeplitzLower (fun n => PowerSeries.coeff n p) (w + 1) i j)
  rw [Shields.toeplitzLower_apply, Shields.toeplitzLower_apply]
  split_ifs <;> simp [PowerSeries.coeff_map]

/-- Normalizing the image of a polynomial matrix by an affine cap gauge gives the image of a
polynomial matrix. -/
theorem normalizedInverse_affine_gauge (e : L[X] →+* K) (φ : L →+* K)
    (hφ : ∀ l, e (C l) = φ l) (α : L)
    (c s : PowerSeries L) (hc : PowerSeries.constantCoeff c = 1)
    (g : (PowerSeries K)ˣ) (hg1 : PowerSeries.constantCoeff (g : PowerSeries K) = 1)
    (hg : (g : PowerSeries K) = c.map φ + PowerSeries.C (e (X - C α)) * s.map φ)
    (hχα : e (X - C α) ≠ 0) (hφinj : Function.Injective φ)
    (P : Matrix (Fin (w + 1)) (Fin (w + 1)) L[X]) :
    ∃ N : Matrix (Fin (w + 1)) (Fin (w + 1)) L[X],
      normalizedInverse (capSeriesGauge w g) (P.map e) = N.map e := by
  have hs0 : PowerSeries.constantCoeff s = 0 := by
    have h := congrArg PowerSeries.constantCoeff hg
    rw [hg1] at h
    simp only [map_add, map_mul, PowerSeries.constantCoeff_C, constantCoeff_map',
      hc, map_one] at h
    have h2 : e (X - C α) * φ (PowerSeries.constantCoeff s) = 0 := by
      linear_combination -h
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact absurd h3 hχα
    · exact hφinj (by rw [h3, map_zero])
  let ĝ : PowerSeries L[X] :=
    c.map (C : L →+* L[X]) + PowerSeries.C (X - C α) * s.map (C : L →+* L[X])
  have hĝ : PowerSeries.constantCoeff ĝ = 1 := by
    simp only [ĝ, map_add, map_mul, PowerSeries.constantCoeff_C, constantCoeff_map',
      hc, hs0, map_one, map_zero, mul_zero, add_zero]
  have hmap : PowerSeries.map e ĝ = (g : PowerSeries K) := by
    have hm : ∀ t : PowerSeries L, PowerSeries.map e (PowerSeries.map (C : L →+* L[X]) t) =
        PowerSeries.map φ t := by
      intro t
      ext n
      simp only [PowerSeries.coeff_map, hφ]
    rw [hg]
    simp only [ĝ, map_add, map_mul, PowerSeries.map_C, hm]
  let ĝi : PowerSeries L[X] := PowerSeries.invOfUnit ĝ 1
  have hmul : ĝ * ĝi = 1 := PowerSeries.mul_invOfUnit ĝ 1 (by simpa using hĝ)
  have hginv : ((g⁻¹ : (PowerSeries K)ˣ) : PowerSeries K) = PowerSeries.map e ĝi := by
    apply Units.inv_eq_of_mul_eq_one_right
    rw [← hmap, ← map_mul, hmul, map_one]
  refine ⟨powerSeriesToeplitz w ĝi * P * powerSeriesToeplitz w ĝ, ?_⟩
  unfold normalizedInverse capSeriesGauge
  rw [Units.coe_map_inv, Units.coe_map]
  simp only [hginv, ← hmap, Matrix.map_mul]
  change powerSeriesToeplitz w (PowerSeries.map e ĝi) * P.map e *
    powerSeriesToeplitz w (PowerSeries.map e ĝ) = _
  rw [powerSeriesToeplitz_map, powerSeriesToeplitz_map]

end SkewRestorationBash
