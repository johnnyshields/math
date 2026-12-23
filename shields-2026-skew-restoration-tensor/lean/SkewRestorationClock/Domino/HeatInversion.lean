/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/HeatInversion.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Operators.Diagram
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Inversion of the heat

Formalizes `shields-2026-skew-restoration-clock.tex`, «Collective generation on the pitch cycle»
(`sec:shifts`, `lem:order-two`): "`ũ(𝓗) = v(𝓗⁻¹)`" and "`At 𝓗 = exp z` inversion substitutes `-z`".

`heatSeries` is the generic heat `𝓗 = Σ h_n z^n` over `Λ`.  `invertHeat` is the algebra endomorphism
of `Λ` sending `h_n` to the coefficient of `z^n` in `𝓗⁻¹`; the image of the heat is its inverse
(`invertHeat_heat`) and the endomorphism is an involution (`invertHeat_invertHeat`).  It extends to
the field of fractions (`invertHeatField`).

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Operators PowerSeries

/-- The generic heat over `Λ`. -/
noncomputable def heatSeries : PowerSeries Lambda := PowerSeries.mk fun n => hh (n : ℤ)

theorem constantCoeff_heatSeries : constantCoeff heatSeries = 1 := by
  simp [heatSeries, hh, hPos]

/-- The inverse of the generic heat over `Λ`. -/
noncomputable def heatInv : PowerSeries Lambda := PowerSeries.invOfUnit heatSeries 1

theorem heat_mul_heatInv : heatSeries * heatInv = 1 :=
  PowerSeries.mul_invOfUnit heatSeries 1 (by simp [constantCoeff_heatSeries])

/-- The involution `h_n ↦ [z^n] 𝓗⁻¹` of the letters. -/
noncomputable def invertHeat : Lambda →ₐ[ℚ] Lambda :=
  MvPolynomial.aeval fun k : ℕ+ => coeff (k : ℕ) heatInv

theorem invertHeat_X (k : ℕ+) : invertHeat (MvPolynomial.X k) = coeff (k : ℕ) heatInv := by
  unfold invertHeat
  exact MvPolynomial.aeval_X _ k

theorem invertHeat_hPos (n : ℕ) : invertHeat (hPos n) = coeff n heatInv := by
  by_cases hn : 0 < n
  · rw [hPos, dif_pos hn]
    exact invertHeat_X ⟨n, hn⟩
  · have : n = 0 := by omega
    subst this
    have h0 : coeff 0 heatInv = 1 := by
      have := congrArg (coeff 0) heat_mul_heatInv
      simpa [coeff_zero_eq_constantCoeff_apply, constantCoeff_heatSeries] using this
    simp [hPos, h0]

/-- Applying `invertHeat` to the coefficients of the heat gives the inverse heat. -/
theorem map_heatSeries : PowerSeries.map (invertHeat : Lambda →+* Lambda) heatSeries = heatInv := by
  refine PowerSeries.ext fun n => ?_
  simp only [coeff_map, heatSeries, coeff_mk]
  have : hh (n : ℤ) = hPos n := by simp [hh]
  rw [this]
  exact invertHeat_hPos n

theorem map_heatInv : PowerSeries.map (invertHeat : Lambda →+* Lambda) heatInv = heatSeries := by
  have h1 := congrArg (PowerSeries.map (invertHeat : Lambda →+* Lambda)) heat_mul_heatInv
  rw [map_mul, map_heatSeries, map_one] at h1
  have h2 : heatInv * heatSeries = 1 := by rw [mul_comm]; exact heat_mul_heatInv
  calc PowerSeries.map (invertHeat : Lambda →+* Lambda) heatInv
      = (heatSeries * heatInv) * PowerSeries.map (invertHeat : Lambda →+* Lambda) heatInv := by
        rw [heat_mul_heatInv, one_mul]
    _ = heatSeries * (heatInv * PowerSeries.map (invertHeat : Lambda →+* Lambda) heatInv) := by
        ring
    _ = heatSeries := by rw [h1, mul_one]

/-- `invertHeat` is an involution. -/
theorem invertHeat_invertHeat (f : Lambda) : invertHeat (invertHeat f) = f := by
  have key : ∀ k : ℕ+, invertHeat (invertHeat (MvPolynomial.X k)) = MvPolynomial.X k := by
    intro k
    rw [invertHeat_X]
    have := congrArg (coeff (k : ℕ)) map_heatInv
    rw [coeff_map] at this
    have this' : invertHeat ((coeff (k : ℕ)) heatInv) = coeff (k : ℕ) heatSeries := this
    rw [this']
    have hk : (0 : ℕ) < (k : ℕ) := k.pos
    simp only [heatSeries, coeff_mk, hh, hPos]
    rw [if_neg (by omega), dif_pos (by simpa using hk)]
    congr 1

  induction f using MvPolynomial.induction_on with
  | C a => simp [← MvPolynomial.algebraMap_eq]
  | add p q hp hq => simp [hp, hq]
  | mul_X p k hp => rw [map_mul, map_mul, hp, key]

theorem invertHeat_injective : Function.Injective (invertHeat : Lambda → Lambda) :=
  Function.LeftInverse.injective invertHeat_invertHeat

/-- The involution on the field of fractions. -/
noncomputable def invertHeatField : LambdaField →+* LambdaField :=
  IsFractionRing.lift (g := (algebraMap Lambda LambdaField).comp (invertHeat : Lambda →+* Lambda))
    ((IsFractionRing.injective Lambda LambdaField).comp invertHeat_injective)

theorem invertHeatField_algebraMap (a : Lambda) :
    invertHeatField (algebraMap Lambda LambdaField a) =
      algebraMap Lambda LambdaField (invertHeat a) :=
  IsFractionRing.lift_algebraMap _ a

/-- The involution sends the generic heat over the field of fractions to its inverse. -/
theorem map_jtSeries : PowerSeries.map invertHeatField jtSeries = (jtSeries)⁻¹ := by
  have hH : constantCoeff (jtSeries : PowerSeries LambdaField) ≠ 0 := by
    simp [constantCoeff_jtSeries]
  have h1 : PowerSeries.map invertHeatField jtSeries =
      PowerSeries.map (algebraMap Lambda LambdaField) heatInv := by
    refine PowerSeries.ext fun n => ?_
    simp only [coeff_map, jtSeries, coeff_mk]
    rw [invertHeatField_algebraMap]
    have : hh (n : ℤ) = hPos n := by simp [hh]
    rw [this, invertHeat_hPos]
  have h2 : jtSeries * PowerSeries.map (algebraMap Lambda LambdaField) heatInv = 1 := by
    have : jtSeries = PowerSeries.map (algebraMap Lambda LambdaField) heatSeries := by
      refine PowerSeries.ext fun n => ?_
      simp [jtSeries, heatSeries, coeff_map]
    rw [this, ← map_mul, heat_mul_heatInv, map_one]
  rw [h1]
  exact (PowerSeries.eq_inv_iff_mul_eq_one hH).mpr (by rw [mul_comm]; exact h2)

end SkewRestorationClock.Domino
