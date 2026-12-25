/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Inverse
import SkewRestorationClock.Domino.Phases

/-!
# Phase series

The first paragraphs of `subsec:phase-coordinates`.  With `T = z ^ f`, a series in `z` is a unique
combination of `1, z, …, z ^ (f - 1)` with coefficients series in `T`, and a wrap in a product
incurs one power of `T`.  Multiplication by a unit is a triangular change of the first `n`
coefficients, which is why the static coefficients of `eq:four-static` stay independent.
-/

namespace SkewExistenceAyb.PhaseCoords

open PowerSeries Finset SkewRestorationClock.Domino

variable {R : Type*} [Field R]

theorem coeff_X_pow_mul_expand {f r s : ℕ} (hf : f ≠ 0) (hr : r < f) (hs : s < f)
    (g : PowerSeries R) (a : ℕ) :
    coeff (a * f + s) (X ^ r * expand f hf g) = if r = s then coeff a g else 0 := by
  rw [coeff_X_pow_mul']
  by_cases h : r = s
  · subst h
    rw [ite_eq_left rfl, ite_eq_left (Nat.le_add_left _ _), Nat.add_sub_cancel, mul_comm,
      coeff_expand_mul]
  rw [ite_eq_right h]
  split_ifs with c
  · refine coeff_expand_of_not_dvd f hf g fun hd => h ?_
    have e : r ≡ a * f + s [MOD f] := (Nat.modEq_iff_dvd' c).2 hd
    rw [Nat.ModEq, Nat.mod_eq_of_lt hr, Nat.mul_add_mod', Nat.mod_eq_of_lt hs] at e
    exact e
  · rfl

/-- A combination of the basis `1, z, …, z ^ (f - 1)` has the given phases. -/
theorem phase_sum {f : ℕ} (hf : f ≠ 0) (g : ℕ → PowerSeries R) {s : ℕ} (hs : s < f) :
    phase f (∑ r ∈ range f, X ^ r * expand f hf (g r)) s = g s := by
  ext a
  rw [coeff_phase, map_sum, sum_eq_single s]
  · rw [coeff_X_pow_mul_expand hf hs hs, ite_eq_left rfl]
  · intro r hr hrs
    rw [coeff_X_pow_mul_expand hf (mem_range.1 hr) hs, ite_eq_right hrs]
  · exact fun c => (c (mem_range.2 hs)).elim

/-- **The phase decomposition.** -/
theorem sum_phase {f : ℕ} (hf : f ≠ 0) (φ : PowerSeries R) :
    ∑ r ∈ range f, X ^ r * expand f hf (phase f φ r) = φ := by
  ext n
  have f0 : 0 < f := Nat.pos_of_ne_zero hf
  have key : n = n / f * f + n % f := (Nat.div_add_mod' n f).symm
  have h1 := congrArg (coeff (n / f))
    (phase_sum hf (fun r => phase f φ r) (Nat.mod_lt n f0))
  rw [coeff_phase, coeff_phase, ← key] at h1
  exact h1

/-- Multiplication by a unit does not mix the first `n` coefficients with later ones, and is
invertible on them. -/
theorem coeff_mul_unit_iff {P x y : PowerSeries R} (hP : IsUnit P) (n : ℕ) :
    (∀ i < n, coeff i (P * x) = coeff i (P * y)) ↔ ∀ i < n, coeff i x = coeff i y := by
  have key : ∀ u x y : PowerSeries R, (∀ i < n, coeff i x = coeff i y) →
      ∀ i < n, coeff i (u * x) = coeff i (u * y) := by
    intro u x y h i hi
    rw [coeff_mul, coeff_mul]
    refine sum_congr rfl fun p hp => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hp
    rw [h p.2 (by omega)]
  refine ⟨fun h => ?_, key P x y⟩
  obtain ⟨u, rfl⟩ := hP
  have := key (↑u⁻¹) _ _ h
  simpa only [← mul_assoc, Units.inv_mul, one_mul] using this

end SkewExistenceAyb.PhaseCoords
