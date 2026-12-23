-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/SplTwistClockInt.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/SplTwistClockInt.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/SplTwistClockInt.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Children.SplTwistClock

/-!
# The twist of an integer power of the clock

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:matrix-powers`, the exponent `p ∈ ℤ`:
the returned-clock substitution sends `ϑ^m` to `(-R(u))^m`, a power for `m ≥ 0` and the inverse
of the power for `m < 0` (`twistClockSeries`, `twist_clock_int`).  The constant coefficient is
nonzero (`twistClockSeries_zero_ne`), and `Q1Entries` holds for integer `m`
(`q1Entries_of_euler_int`).

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries

variable {L : LandingData}

/-- The series `(C ϑ₀ − returnedTail)` of the twisted clock. -/
noncomputable def twistClock (L : LandingData) (s : ℕ) : PowerSeries (CoordField (LandingCoords L)) :=
  PowerSeries.C (coordElt (fineEmb L (clockG L s))) - returnedTail L

/-- The integer power of the twisted clock: a power for `m ≥ 0`, the inverse of the power for
`m < 0`. -/
noncomputable def twistClockSeries (L : LandingData) (s : ℕ) (m : ℤ) :
    PowerSeries (CoordField (LandingCoords L)) :=
  if 0 ≤ m then twistClock L s ^ m.toNat else (twistClock L s ^ (-m).toNat)⁻¹

theorem constantCoeff_twistClock_pow_ne (s k : ℕ) :
    PowerSeries.constantCoeff (twistClock L s ^ k) ≠ 0 := by
  have := rho0_ne_zero (L := L) s k
  rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply] at this

theorem twistClockSeries_zero_ne (s : ℕ) (m : ℤ) :
    PowerSeries.constantCoeff (twistClockSeries L s m) ≠ 0 := by
  unfold twistClockSeries
  split_ifs
  · exact constantCoeff_twistClock_pow_ne s _
  · rw [PowerSeries.constantCoeff_inv]
    exact inv_ne_zero (constantCoeff_twistClock_pow_ne s _)

/-- **The twist of an integer power of the clock.** -/
theorem twist_clock_int (s : ℕ) (m : ℤ) :
    mixedTwistMap L s (coordElt (clockG L s) ^ m) = twistClockSeries L s m := by
  have hz : (coordElt (clockG L s) : CoordField (FineCoords L)) ≠ 0 := coordElt_ne_zero' _
  unfold twistClockSeries
  split_ifs with h
  · have : coordElt (clockG L s) ^ m = coordElt (clockG L s) ^ m.toNat := by
      rw [← zpow_natCast, Int.toNat_of_nonneg h]
    rw [this, map_pow, twist_clock]
    rfl
  · set k := (-m).toNat with hk
    have hmk : m = -(k : ℤ) := by omega
    have h1 : mixedTwistMap L s (coordElt (clockG L s) ^ m) * twistClock L s ^ k = 1 := by
      have := congrArg (mixedTwistMap L s) (show coordElt (clockG L s) ^ m *
          coordElt (clockG L s) ^ k = 1 by
        rw [hmk, zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ hz)])
      rw [map_mul, map_pow, twist_clock, map_one] at this
      exact this
    exact (PowerSeries.eq_inv_iff_mul_eq_one (constantCoeff_twistClock_pow_ne s k)).mpr h1

/-- **`Q1Entries` for an integer exponent.** -/
theorem q1Entries_of_euler_int (s : ℕ) (x₀ x₁ a : CoordField (FineCoords L)) (m : ℤ)
    (hx₀ : x₀ = a * coordElt (clockG L s) ^ m) (hx₁ : x₁ = -(a * coordElt (clockG L s) ^ m))
    (ha : partialField (clockG L s) a = 0) :
    ∃ c : CoordField (LandingCoords L),
      Q1Entries (fun n => PowerSeries.coeff n (mixedTwistMap L s x₀))
        (fun n => PowerSeries.coeff n (mixedTwistMap L s x₁)) c
        (fun n => PowerSeries.coeff n (twistClockSeries L s m)) := by
  obtain ⟨c, hc⟩ := twist_const_of_partial_clock s ha
  refine ⟨c, fun n => ?_, fun n => ?_⟩
  · simp only [hx₀, map_mul, hc, twist_clock_int, PowerSeries.coeff_C_mul]
  · simp only [hx₁, map_neg, map_mul, hc, twist_clock_int, PowerSeries.coeff_C_mul]

/-- **`hA` with an integer exponent.** -/
theorem hA_of_monomial_entries_int (s : ℕ) (M : ℕ) (A : ℕ → ℕ → CoordField (LandingCoords L))
    (x₀ x₁ a : CoordField (FineCoords L)) (m : ℤ)
    (hx₀ : x₀ = a * coordElt (clockG L s) ^ m) (hx₁ : x₁ = -(a * coordElt (clockG L s) ^ m))
    (ha : partialField (clockG L s) a = 0) (ha0 : a ≠ 0)
    (hLM : A M 0 = 0) (d : ℕ) (hd1 : 1 ≤ d) (hdM : d ≤ M - 1)
    (h1 : ∀ c : CoordField (LandingCoords L), mixedTwistMap L s a = PowerSeries.C c →
      Q1Raw M A (fun n => PowerSeries.coeff n (mixedTwistMap L s x₀))
        (fun n => PowerSeries.coeff n (mixedTwistMap L s x₁)) (M - d) 1)
    (h2 : ∀ c : CoordField (LandingCoords L), mixedTwistMap L s a = PowerSeries.C c →
      Q1Raw M A (fun n => PowerSeries.coeff n (mixedTwistMap L s x₀))
        (fun n => PowerSeries.coeff n (mixedTwistMap L s x₁)) 0 (M - d + 1)) :
    PowerSeries.coeff 0 (twistClockSeries L s m) * (A d 0 + A M (M - d)) +
      ∑ D ∈ Finset.Ioo d M, PowerSeries.coeff (D - d) (twistClockSeries L s m) * A D 0 = 0 := by
  obtain ⟨c, hcc⟩ := twist_const_of_partial_clock s ha
  obtain ⟨c', hE⟩ := q1Entries_of_euler_int s x₀ x₁ a m hx₀ hx₁ ha
  have hc' : c' ≠ 0 := by
    have hq := hE.1 0
    have h0 : PowerSeries.coeff 0 (mixedTwistMap L s x₀) ≠ 0 := by
      rw [hx₀, map_mul, twist_clock_int, hcc, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        map_mul, PowerSeries.constantCoeff_C]
      exact mul_ne_zero (twist_const_ne_zero s ha0 hcc) (by
        simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using
          twistClockSeries_zero_ne (L := L) s m)
    intro hz
    rw [hz, zero_mul] at hq
    exact h0 hq
  exact hA_of_raw M A _ _ c' hc' _ hE hLM d hd1 hdM (h1 c hcc) (h2 c hcc)

/-- `q1Entries_of_euler_int` with the nonvanishing of the constant. -/
theorem q1Entries_of_euler_int_ne (s : ℕ) (x₀ x₁ a : CoordField (FineCoords L)) (m : ℤ)
    (hx₀ : x₀ = a * coordElt (clockG L s) ^ m) (hx₁ : x₁ = -(a * coordElt (clockG L s) ^ m))
    (ha : partialField (clockG L s) a = 0) (ha0 : a ≠ 0) :
    ∃ c : CoordField (LandingCoords L), c ≠ 0 ∧
      Q1Entries (fun n => PowerSeries.coeff n (mixedTwistMap L s x₀))
        (fun n => PowerSeries.coeff n (mixedTwistMap L s x₁)) c
        (fun n => PowerSeries.coeff n (twistClockSeries L s m)) := by
  obtain ⟨c, hc⟩ := twist_const_of_partial_clock s ha
  refine ⟨c, twist_const_ne_zero s ha0 hc, fun n => ?_, fun n => ?_⟩
  · simp only [hx₀, map_mul, hc, twist_clock_int, PowerSeries.coeff_C_mul]
  · simp only [hx₁, map_neg, map_mul, hc, twist_clock_int, PowerSeries.coeff_C_mul]

end SkewRibbonRecognition.Comparison
