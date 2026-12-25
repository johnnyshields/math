/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-coframe-rigidity/lean/SkewCoframeRigidity/Periods/RootsOfUnity.lean (the cited common cut window of the coframe paper)
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.Algebra.Polynomial.Div

/-!
# Divisibility of `T^j - 1` and the twisted difference series

Formalizes `shields-2026-skew-coframe-rigidity.tex`, «The periods measured by strict row
replacements» (`thm:periodic-gcd`, `eq:strict-exchange-series`, `sc:first-rejecting-row`).

Two pieces of generic algebra.  First, `T^g - 1` divides `T^j - 1` when `g ∣ j`.  Second, for a
series `β` over a field `K` the difference of the twist `β(Tz)` and `β(z)` has coefficients
`[β]_j (T^j - 1)`; multiplied by a series with constant term one, a polynomial `p` divides all
its coefficients through degree `M` exactly when it divides `T^j - 1` for every `j ≤ M` with
`[β]_j ≠ 0`.

Sorry-free.
-/

namespace SkewCoframeRigidity.Periods

open Polynomial

section PowMinusOne

variable {K : Type*} [CommRing K]

/-- `T^g - 1` divides `T^j - 1` when `g ∣ j`. -/
theorem X_pow_sub_one_dvd_of_dvd {g j : ℕ} (h : g ∣ j) : (X ^ g - 1 : K[X]) ∣ X ^ j - 1 := by
  obtain ⟨k, rfl⟩ := h
  simpa [pow_mul] using sub_dvd_pow_sub_pow (X ^ g : K[X]) 1 k

end PowMinusOne

section Twist

variable {K : Type*} [Field K]

/-- The twist `f(Tz)` of a series over `K`, a series over `K[T]`. -/
noncomputable def twist (f : PowerSeries K) : PowerSeries K[X] :=
  PowerSeries.rescale (X : K[X]) (PowerSeries.map (C : K →+* K[X]) f)

/-- The series `f` regarded over `K[T]` with constant polynomial coefficients. -/
noncomputable def liftSeries (f : PowerSeries K) : PowerSeries K[X] :=
  PowerSeries.map (C : K →+* K[X]) f

theorem coeff_twist (f : PowerSeries K) (j : ℕ) :
    PowerSeries.coeff j (twist f) = C (PowerSeries.coeff j f) * X ^ j := by
  rw [twist, PowerSeries.coeff_rescale, PowerSeries.coeff_map, mul_comm]

theorem coeff_liftSeries (f : PowerSeries K) (j : ℕ) :
    PowerSeries.coeff j (liftSeries f) = C (PowerSeries.coeff j f) := by
  simp [liftSeries]

/-- The coefficients of `β(Tz) - β(z)` are `[β]_j (T^j - 1)`. -/
theorem coeff_twist_sub (f : PowerSeries K) (j : ℕ) :
    PowerSeries.coeff j (twist f - liftSeries f) =
      C (PowerSeries.coeff j f) * (X ^ j - 1) := by
  rw [map_sub, coeff_twist, coeff_liftSeries]; ring

/-- Multiplying the twisted difference by a series with constant term one: a polynomial `p`
divides the coefficients through degree `M` exactly when it divides `T^j - 1` for each `j ≤ M`
with `[β]_j ≠ 0`. -/
theorem dvd_coeff_mul_twist_sub_iff (f : PowerSeries K) (P : PowerSeries K[X])
    (hP : PowerSeries.constantCoeff P = 1) (p : K[X]) (M : ℕ) :
    (∀ t ≤ M, p ∣ PowerSeries.coeff t (P * (twist f - liftSeries f))) ↔
      ∀ j ≤ M, PowerSeries.coeff j f ≠ 0 → p ∣ X ^ j - 1 := by
  have key : ∀ j, p ∣ C (PowerSeries.coeff j f) * (X ^ j - 1) ↔
      (PowerSeries.coeff j f ≠ 0 → p ∣ X ^ j - 1) := by
    intro j
    by_cases h : PowerSeries.coeff j f = 0
    · simp [h]
    · simp only [ne_eq, h, not_false_eq_true, forall_true_left]
      constructor
      · intro hd
        have hu : IsUnit (C (PowerSeries.coeff j f)) :=
          (Polynomial.isUnit_C).2 (Ne.isUnit h)
        exact (hu.dvd_mul_left).1 hd
      · intro hd
        exact dvd_mul_of_dvd_right hd _
  constructor
  · intro H j hj hne
    have h1 : ∀ t ≤ M, p ∣ C (PowerSeries.coeff t f) * (X ^ t - 1) := by
      intro t
      induction t using Nat.strong_induction_on with
      | _ t ih =>
        intro ht
        have hcoef := H t ht
        rw [PowerSeries.coeff_mul] at hcoef
        have hmem : ((0, t) : ℕ × ℕ) ∈ Finset.antidiagonal t := by simp
        rw [← Finset.add_sum_erase _ _ hmem] at hcoef
        have hlast : (PowerSeries.coeff 0 P) = 1 := by simpa using hP
        have hrest : p ∣ ∑ x ∈ (Finset.antidiagonal t).erase (0, t),
            PowerSeries.coeff x.1 P * PowerSeries.coeff x.2 (twist f - liftSeries f) := by
          apply Finset.dvd_sum
          intro x hx
          apply dvd_mul_of_dvd_right
          have hxm := Finset.mem_erase.mp hx
          have hsum := Finset.mem_antidiagonal.mp hxm.2
          have hlt : x.2 < t := by
            rcases Nat.eq_zero_or_pos x.1 with h0 | h0
            · exfalso; apply hxm.1; ext <;> simp <;> omega
            · omega
          rw [coeff_twist_sub]
          exact ih _ hlt (by omega)
        rw [hlast, one_mul, coeff_twist_sub] at hcoef
        exact (dvd_add_left hrest).1 hcoef
    exact (key j).1 (h1 j hj) hne
  · intro H t ht
    rw [PowerSeries.coeff_mul]
    apply Finset.dvd_sum
    intro x hx
    apply dvd_mul_of_dvd_right
    rw [coeff_twist_sub]
    exact (key _).2 (H _ (by have := Finset.mem_antidiagonal.mp hx; omega))

end Twist

end SkewCoframeRigidity.Periods
