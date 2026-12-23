/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Shields
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Order.Interval.Set.Infinite
import Shields.Order.SignChanges

/-!
# Sign changes of a geometric sine sequence

The vector the sector argument feeds to a Polya-frequency band matrix is
`x_j = r^{j}\sin(j\psi+\varphi)`.  This file counts its sign changes: they are governed by the
integer part of `(j\psi+\varphi)/\pi`, which advances by at most `\psi/\pi` per step, so the
count over `j \le N` is at most `(N\psi+\varphi)/\pi`.

The phase `\varphi` is a free parameter, and it is chosen in `(0,\pi)` so that no entry vanishes:
for each `j` at most one bad phase lies in that interval, so the bad set is finite while the
interval is not.

## Main results

* `EdreiClass.sineFloor` -- the integer part of the sine argument
* `EdreiClass.sineSeq_sign` -- the sign of an entry is the parity of its floor
* `EdreiClass.jumpCount_sineSeq_le` -- the sign-change count is at most the terminal floor
* `EdreiClass.exists_phase` -- a phase in `(0,\pi)` at which no entry vanishes

## Tags

sine, sign change, variation, Polya frequency
-/

open Real Set

namespace EdreiClass

/-! ### The geometric sine sequence and its floor -/

/-- The sequence `j \mapsto r^{j}\sin(j\psi+\varphi)`. -/
noncomputable def sineSeq (r ψ φ : ℝ) (j : ℕ) : ℝ := r ^ j * Real.sin ((j : ℝ) * ψ + φ)

/-- The integer part of `(j\psi+\varphi)/\pi`, as a natural number. -/
noncomputable def sineFloor (ψ φ : ℝ) (j : ℕ) : ℕ := (⌊((j : ℝ) * ψ + φ) / π⌋).toNat

theorem sineFloor_zero {ψ φ : ℝ} (h0 : 0 < φ) (h1 : φ < π) : sineFloor ψ φ 0 = 0 := by
  have hfl : ⌊((0 : ℕ) * ψ + φ) / π⌋ = 0 := by
    rw [Nat.cast_zero, zero_mul, zero_add]
    exact Int.floor_eq_zero_iff.mpr (Set.mem_Ico.mpr
      ⟨by positivity, by rw [div_lt_one Real.pi_pos]; exact h1⟩)
  rw [sineFloor, hfl]
  rfl

theorem monotone_sineFloor {ψ φ : ℝ} (hψ : 0 ≤ ψ) : Monotone (sineFloor ψ φ) := by
  intro a b hab
  refine Int.toNat_le_toNat (Int.floor_le_floor ?_)
  have hmul : (a : ℝ) * ψ ≤ (b : ℝ) * ψ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hab) hψ
  have hstep : ((a : ℝ) * ψ + φ) * π⁻¹ ≤ ((b : ℝ) * ψ + φ) * π⁻¹ :=
    mul_le_mul_of_nonneg_right (by linarith) (le_of_lt (inv_pos.mpr Real.pi_pos))
  simpa [div_eq_mul_inv] using hstep

/-- **The sign of a sine is the parity of the integer part of its argument over `\pi`.** -/
theorem sin_sign_of_floor {t : ℝ} (ht : 0 ≤ t) (hne : Real.sin t ≠ 0) :
    0 < (-1 : ℝ) ^ (⌊t / π⌋).toNat * Real.sin t := by
  have hpi := Real.pi_pos
  have hk0 : 0 ≤ ⌊t / π⌋ := Int.floor_nonneg.mpr (by positivity)
  set n : ℕ := (⌊t / π⌋).toNat with hn
  have hnr : (n : ℝ) = ((⌊t / π⌋ : ℤ) : ℝ) := by
    rw [hn]
    exact_mod_cast congrArg (fun m : ℤ => (m : ℝ)) (Int.toNat_of_nonneg hk0)
  have hlow : (n : ℝ) * π ≤ t := by
    rw [hnr]
    have h := Int.floor_le (t / π)
    have : ((⌊t / π⌋ : ℤ) : ℝ) * π ≤ (t / π) * π := by nlinarith
    calc ((⌊t / π⌋ : ℤ) : ℝ) * π ≤ (t / π) * π := this
      _ = t := by field_simp
  have hhigh : t < ((n : ℝ) + 1) * π := by
    rw [hnr]
    have h := Int.lt_floor_add_one (t / π)
    have hlt : (t / π) * π < (((⌊t / π⌋ : ℤ) : ℝ) + 1) * π := by nlinarith
    calc t = (t / π) * π := by field_simp
      _ < (((⌊t / π⌋ : ℤ) : ℝ) + 1) * π := hlt
  have hnat : Real.sin t = (-1 : ℝ) ^ n * Real.sin (t - (n : ℝ) * π) := by
    have h := Real.sin_add_nat_mul_pi (t - (n : ℝ) * π) n
    rwa [sub_add_cancel] at h
  have hsq : ((-1 : ℝ) ^ n) * ((-1 : ℝ) ^ n) = 1 := by rw [← mul_pow]; norm_num
  have hkey : (-1 : ℝ) ^ n * Real.sin t = Real.sin (t - (n : ℝ) * π) := by
    rw [hnat, ← mul_assoc, hsq, one_mul]
  rw [hkey]
  refine Real.sin_pos_of_pos_of_lt_pi ?_ (by linarith)
  rcases lt_or_eq_of_le hlow with h | h
  · linarith
  · exact absurd (h ▸ Real.sin_nat_mul_pi n) hne

/-! ### The sign pattern of the sequence -/

theorem sineSeq_sign {r ψ φ : ℝ} (hr : 0 < r) (hψ : 0 ≤ ψ) (hφ : 0 < φ) (j : ℕ)
    (hne : Real.sin ((j : ℝ) * ψ + φ) ≠ 0) :
    0 < (-1 : ℝ) ^ sineFloor ψ φ j * sineSeq r ψ φ j := by
  have ht : 0 ≤ (j : ℝ) * ψ + φ :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg j) hψ) hφ.le
  have hsign := sin_sign_of_floor ht hne
  have hrj : 0 < r ^ j := pow_pos hr j
  rw [sineFloor, sineSeq]
  nlinarith [hsign, hrj]

/-- **The sign-change count is at most the terminal floor.**  A sign change forces the floor to
advance, and the floor is monotone. -/
theorem jumpCount_sineSeq_le {r ψ φ : ℝ} (hr : 0 < r) (hψ : 0 ≤ ψ) (hφ0 : 0 < φ) :
    ∀ N : ℕ, (∀ j ≤ N, Real.sin ((j : ℝ) * ψ + φ) ≠ 0) →
      Shields.jumpCount (sineSeq r ψ φ) N ≤ sineFloor ψ φ N := by
  intro N
  induction N with
  | zero => intro _; simp [Shields.jumpCount_zero]
  | succ N ih =>
      intro hne
      have hprev := ih fun j hj => hne j (by omega)
      have hmono : sineFloor ψ φ N ≤ sineFloor ψ φ (N + 1) :=
        monotone_sineFloor hψ (by omega)
      rw [Shields.jumpCount_succ]
      by_cases hjump : sineSeq r ψ φ N * sineSeq r ψ φ (N + 1) < 0
      · rw [ite_eq_left hjump]
        have hstrict : sineFloor ψ φ N ≠ sineFloor ψ φ (N + 1) := by
          intro heq
          have h1 := sineSeq_sign hr hψ hφ0 N (hne N (by omega))
          have h2 := sineSeq_sign hr hψ hφ0 (N + 1) (hne (N + 1) le_rfl)
          rw [← heq] at h2
          have hsq : ((-1 : ℝ) ^ sineFloor ψ φ N) * ((-1 : ℝ) ^ sineFloor ψ φ N) = 1 := by
            rw [← mul_pow]; norm_num
          nlinarith [mul_pos h1 h2]
        omega
      · rw [ite_eq_right hjump]
        omega

theorem sineFloor_le_div {ψ φ : ℝ} (hψ : 0 ≤ ψ) (hφ : 0 < φ) (N : ℕ) :
    (sineFloor ψ φ N : ℝ) ≤ ((N : ℝ) * ψ + φ) / π := by
  have ht : 0 ≤ (N : ℝ) * ψ + φ := add_nonneg (mul_nonneg (Nat.cast_nonneg N) hψ) hφ.le
  have hk0 : 0 ≤ ⌊((N : ℝ) * ψ + φ) / π⌋ :=
    Int.floor_nonneg.mpr (by positivity)
  have hle := Int.floor_le (((N : ℝ) * ψ + φ) / π)
  rw [sineFloor]
  calc ((((⌊((N : ℝ) * ψ + φ) / π⌋).toNat : ℕ)) : ℝ)
      = ((⌊((N : ℝ) * ψ + φ) / π⌋ : ℤ) : ℝ) := by
        exact_mod_cast congrArg (fun m : ℤ => (m : ℝ)) (Int.toNat_of_nonneg hk0)
    _ ≤ ((N : ℝ) * ψ + φ) / π := hle

/-! ### A phase at which no entry vanishes -/

/-- **A phase in `(0,\pi)` at which the first `N+1` entries are all nonzero.**  For each `j` the
bad phases are `\pi`-spaced, so at most one lies in the interval; the interval is infinite. -/
theorem exists_phase (ψ : ℝ) (N : ℕ) :
    ∃ φ, 0 < φ ∧ φ < π ∧ ∀ j ≤ N, Real.sin ((j : ℝ) * ψ + φ) ≠ 0 := by
  classical
  set B : Set ℝ := ⋃ j ∈ Finset.range (N + 1),
    {φ | φ ∈ Set.Ioo (0 : ℝ) π ∧ Real.sin ((j : ℝ) * ψ + φ) = 0} with hB
  have hfin : B.Finite := by
    refine Set.Finite.biUnion (Finset.finite_toSet _) fun j _ => ?_
    refine Set.Subsingleton.finite ?_
    rintro a ⟨⟨ha0, ha1⟩, hsa⟩ b ⟨⟨hb0, hb1⟩, hsb⟩
    obtain ⟨ka, hka⟩ := Real.sin_eq_zero_iff.mp hsa
    obtain ⟨kb, hkb⟩ := Real.sin_eq_zero_iff.mp hsb
    by_contra hab
    have hdiff : a - b = ((ka - kb : ℤ) : ℝ) * π := by push_cast; linarith
    have hne : ka - kb ≠ 0 := by
      intro h0
      rw [h0] at hdiff
      push_cast at hdiff
      exact hab (by linarith)
    have habs : |a - b| < π := by
      rw [abs_sub_lt_iff]; constructor <;> linarith
    rw [hdiff, abs_mul, abs_of_pos Real.pi_pos] at habs
    have h1 : (1 : ℝ) ≤ |((ka - kb : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hne
    nlinarith [Real.pi_pos]
  have hinf : (Set.Ioo (0 : ℝ) π).Infinite := Set.Ioo_infinite Real.pi_pos
  have hnsub : ¬ (Set.Ioo (0 : ℝ) π ⊆ B) := fun hs => hinf (hfin.subset hs)
  obtain ⟨φ, hφmem, hφB⟩ := Set.not_subset.mp hnsub
  refine ⟨φ, hφmem.1, hφmem.2, fun j hj hzero => hφB ?_⟩
  rw [hB]
  exact Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)))
    ⟨hφmem, hzero⟩

end EdreiClass
