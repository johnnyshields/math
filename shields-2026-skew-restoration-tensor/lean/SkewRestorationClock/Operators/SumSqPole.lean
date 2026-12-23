/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/SumSqPole.lean (adjoint of the principal block: blk_projOp_antiT_adj for the source-end action)
import SkewRestorationClock.Operators.PoleRegular
import Mathlib.RingTheory.LaurentSeries

/-!
# A sum of squares has no pole where the other side is regular

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, proof of `lem:unique-end`, after `eq:top-square`): "At any other possible pole the
double coefficient on the left is a sum of squares over a formally real field ... and the right side
has no double pole."

`regular_of_sum_sq`: let `y_l` be Laurent series over the ordered field `KK` and `ρ` a power series.
If `∑ y_l² = ρ ∑ y_l`, every `y_l` is a power series (no pole).  The leading coefficients of the
most singular `y_l` would add up, as squares, to a nonzero coefficient of the left side at an order
below every order of the right side.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open HahnSeries PowerSeries SkewRestorationClock.Ribbon

private theorem regular_single_nat (n : ℕ) :
    Regular (HahnSeries.single (n : ℤ) (1 : KK)) := by
  refine ⟨PowerSeries.X ^ n, ?_⟩
  rw [map_pow, HahnSeries.ofPowerSeries_X, HahnSeries.single_pow]
  simp

theorem regular_of_sum_sq_aux {ι' : Type*} (s : Finset ι') (y : ι' → LaurentSeries KK)
    (ρ : LaurentSeries KK) (hρ : Regular ρ)
    (h : ∑ l ∈ s, y l ^ 2 = ρ * ∑ l ∈ s, y l) :
    ∀ N : ℕ, (∀ l ∈ s, Regular (HahnSeries.single (N : ℤ) (1 : KK) * y l)) →
      ∀ l ∈ s, Regular (y l) := by
  intro N
  induction N with
  | zero =>
    intro hreg l hl
    simpa using hreg l hl
  | succ N ih =>
    intro hreg
    apply ih
    obtain ⟨r, hr⟩ := hρ
    have hT : (HahnSeries.single (1 : ℤ) (1 : KK) : LaurentSeries KK) ≠ 0 := by
      intro h0
      have := congrArg (fun f => f.coeff 1) h0
      simp at this
    have hTN : ∀ n : ℕ, (HahnSeries.single (n : ℤ) (1 : KK) : LaurentSeries KK) =
        (HahnSeries.single (1 : ℤ) (1 : KK)) ^ n := fun n => by
      rw [HahnSeries.single_pow]; simp
    choose! P hP using hreg
    have hS : HahnSeries.ofPowerSeries ℤ KK (PowerSeries.X ^ (N + 1)) =
        HahnSeries.single (((N + 1 : ℕ) : ℤ)) (1 : KK) := by
      rw [map_pow, HahnSeries.ofPowerSeries_X, HahnSeries.single_pow]
      simp
    have hsq : ∑ l ∈ s, (HahnSeries.ofPowerSeries ℤ KK (P l)) ^ 2 =
        ρ * (HahnSeries.single (((N + 1 : ℕ) : ℤ)) (1 : KK)) * ∑ l ∈ s,
          HahnSeries.ofPowerSeries ℤ KK (P l) := by
      have h1 : ∑ l ∈ s, (HahnSeries.ofPowerSeries ℤ KK (P l)) ^ 2 =
          (HahnSeries.single (((N + 1 : ℕ) : ℤ)) (1 : KK)) ^ 2 * ∑ l ∈ s, y l ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l hl => by rw [hP l hl]; ring_nf
      have h2 : ∑ l ∈ s, HahnSeries.ofPowerSeries ℤ KK (P l) =
          (HahnSeries.single (((N + 1 : ℕ) : ℤ)) (1 : KK)) * ∑ l ∈ s, y l := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l hl => hP l hl
      rw [h1, h2, h]
      ring
    have hPS : ∑ l ∈ s, (P l) ^ 2 = r * PowerSeries.X ^ (N + 1) * ∑ l ∈ s, P l := by
      apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := KK)
      rw [map_sum, map_mul, map_mul, map_sum, hr, hS]
      simp only [map_pow]
      exact hsq
    have hc : ∑ l ∈ s, (PowerSeries.constantCoeff (P l)) ^ 2 = 0 := by
      have := congrArg PowerSeries.constantCoeff hPS
      simpa [map_sum, map_pow, map_mul, pow_succ] using this
    have hz : ∀ l ∈ s, PowerSeries.constantCoeff (P l) = 0 := by
      intro l hl
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => sq_nonneg _)).mp hc l hl
      exact pow_eq_zero_iff (two_ne_zero) |>.mp this
    intro l hl
    obtain ⟨Q, hQ⟩ := PowerSeries.X_dvd_iff.mpr (hz l hl)
    refine ⟨Q, ?_⟩
    have h1 := hP l hl
    rw [hQ, map_mul, HahnSeries.ofPowerSeries_X] at h1
    have h2 : (HahnSeries.single (1 : ℤ) (1 : KK) : LaurentSeries KK) *
        (HahnSeries.single (N : ℤ) (1 : KK) * y l) =
        (HahnSeries.single (1 : ℤ) (1 : KK)) * HahnSeries.ofPowerSeries ℤ KK Q := by
      rw [h1, ← mul_assoc, HahnSeries.single_mul_single]
      have e : (1 : ℤ) + (N : ℤ) = ((N + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [e]
      simp
    exact (mul_left_cancel₀ hT h2).symm

/-- **A sum of squares has no pole where the right side is regular.**  If `∑ y_l² = ρ ∑ y_l` with
`ρ` regular, every `y_l` is regular. -/
theorem regular_of_sum_sq {ι' : Type*} (s : Finset ι') (y : ι' → LaurentSeries KK)
    (ρ : LaurentSeries KK) (hρ : Regular ρ)
    (h : ∑ l ∈ s, y l ^ 2 = ρ * ∑ l ∈ s, y l) : ∀ l ∈ s, Regular (y l) := by
  classical
  refine regular_of_sum_sq_aux s y ρ hρ h (∑ l ∈ s, (-(y l).order).toNat) ?_
  intro l hl
  have hle : (-(y l).order).toNat ≤ ∑ l ∈ s, (-(y l).order).toNat :=
    Finset.single_le_sum (f := fun l => (-(y l).order).toNat) (fun _ _ => Nat.zero_le _) hl
  have key : Regular (HahnSeries.single (((∑ l ∈ s, (-(y l).order).toNat : ℕ)) : ℤ) (1 : KK) *
      y l) := by
    have e : (HahnSeries.single (((∑ l ∈ s, (-(y l).order).toNat : ℕ)) : ℤ) (1 : KK) : LaurentSeries KK)
        * y l = HahnSeries.single ((((∑ l ∈ s, (-(y l).order).toNat : ℕ)) : ℤ) + (y l).order) (1 : KK)
          * (HahnSeries.single (-(y l).order) (1 : KK) * y l) := by
      rw [← mul_assoc, HahnSeries.single_mul_single]
      congr 2
      · ring_nf
      · simp
    rw [e]
    have hnn : 0 ≤ (((∑ l ∈ s, (-(y l).order).toNat : ℕ)) : ℤ) + (y l).order := by
      have : (-(y l).order) ≤ ((-(y l).order).toNat : ℤ) := Int.self_le_toNat _
      have h2 : (((-(y l).order).toNat : ℕ) : ℤ) ≤ (((∑ l ∈ s, (-(y l).order).toNat : ℕ)) : ℤ) := by
        exact_mod_cast hle
      omega
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hnn
    rw [hk]
    refine Regular.mul (regular_single_nat k) ?_
    rw [← LaurentSeries.ofPowerSeries_powerSeriesPart]
    exact ⟨_, rfl⟩
  exact key

end SkewRestorationClock.Operators
