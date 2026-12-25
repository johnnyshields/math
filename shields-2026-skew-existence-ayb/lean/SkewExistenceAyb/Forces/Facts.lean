/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boundary.Letters
import SkewExistenceAyb.Forces.Separation

/-!
# The unit, date and line facts of `lem:whole-force`

* `unit_low_of_cut`: the input of a diagram with a cut at `c` uses letters through `c` in its
  coefficients through `c`.
* `dates_apart`: distinct rows `eq:force-chain` put the dates of the levels `D` apart.
* `ratio_low_of_line`: the line coefficients use letters below the date of the level.
* `lineFacts_of_chain`: `LineFacts` from the chain, the cuts, the lines of `eq:ending-line` and
  the nonvanishing of the column differences.
-/

namespace SkewExistenceAyb.Forces

open Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb SkewExistenceAyb.LastColumn
open PowerSeries (coeff)

/-- **The unit of a word below a cut.** -/
theorem unit_low_of_cut {A : Diagram} (hA : IsConnectedSkew A) {c : ℕ} (cut : IsCut A c)
    (k : ℕ) (hk : k ≤ c) : coeff k (uS hA) ∈ lettersBefore (c + 1) := by
  obtain ⟨P, hP, sp, -, agree⟩ := exists_prefix hA cut
  intro ℓ hℓ
  rw [uS, PowerSeries.coeff_mk, ← agree k hk]
  exact dh_uA hP (by omega) k

/-- The same below a date `a`, from a cut at `a - 1`. -/
theorem unit_low_before {A : Diagram} (hA : IsConnectedSkew A) {a : ℕ} (a0 : 0 < a)
    (cut : IsCut A (a - 1)) : ∀ t < a, coeff t (uS hA) ∈ lettersBefore a := by
  intro t ht
  have := unit_low_of_cut hA cut t (by omega)
  rwa [Nat.sub_add_cancel a0] at this

variable {M : ℕ} (F : ForceData M)

/-- **The dates of distinct rows are `D` apart.**  `R_i ≡ R_h mod t_h`, so a strictly larger
remainder is larger by at least `t_h ≥ D`. -/
theorem dates_apart
    (chain : ∀ h i, F.level ≤ h → h < i → i ≤ F.data.k →
      F.data.rem (F.data.t h) < F.data.rem (F.data.t i))
    (h i : ℕ) (lh : F.level ≤ h) (hi : h < i) (ik : i ≤ F.data.k) :
    F.date h + F.D ≤ F.date i := by
  have lt := chain h i lh hi ik
  have dvd : F.data.t h ∣ F.data.t i := F.data.t_dvd hi.le (by omega)
  have Dh : F.D ≤ F.data.t h := by
    rcases eq_or_lt_of_le lh with e | e
    · rw [← e]
      exact le_rfl
    · exact (F.data.t_strictMono e (by omega)).le
  have mod : F.data.rem (F.data.t i) % F.data.t h = F.data.rem (F.data.t h) := by
    unfold ColumnData.rem
    exact Nat.mod_mod_of_dvd _ dvd
  have split := Nat.mod_add_div (F.data.rem (F.data.t i)) (F.data.t h)
  rw [mod] at split
  have q : 0 < F.data.rem (F.data.t i) / F.data.t h := by
    rcases Nat.eq_zero_or_pos (F.data.rem (F.data.t i) / F.data.t h) with e | e
    · rw [e, mul_zero, add_zero] at split
      omega
    · exact e
  have := Nat.le_mul_of_pos_right (F.data.t h) q
  unfold ForceData.date
  omega

/-- `2z ≤ D`. -/
theorem two_z_le_D : 2 * F.z ≤ F.D := by
  have lp := F.level_pos
  have lk := F.level_le
  have lt : F.z < F.D := F.data.t_strictMono (by omega) (by omega)
  have dvd : F.z ∣ F.D := F.data.t_dvd (Nat.sub_le _ _) (by omega)
  obtain ⟨q, hq⟩ := dvd
  have z0 : 0 < F.z := F.data.t_pos (by omega)
  have q2 : 2 ≤ q := by
    by_contra c
    have : F.z * q ≤ F.z * 1 := Nat.mul_le_mul_left _ (by omega)
    omega
  have := Nat.mul_le_mul_left F.z q2
  omega

/-- **The line coefficients use low letters.**  If `v ≡ u ∑_h γ_h z^{a - a_h}` with distinct
dates `0 < a_h ≤ a`, and `u`, `v` use letters below `a` in their coefficients below `a`, then so
does every `γ_h`. -/
theorem ratio_low_of_line (s : Finset ℕ) (γ : ℕ → HField) (date : ℕ → ℕ) (a : ℕ)
    (le : ∀ h ∈ s, date h ≤ a) (pos : ∀ h ∈ s, 0 < date h) (inj : Set.InjOn date s)
    (u v : PowerSeries HField) (u0 : coeff 0 u = 1)
    (hu : ∀ t < a, coeff t u ∈ lettersBefore a) (hv : ∀ t < a, coeff t v ∈ lettersBefore a)
    (line : PowerSeries.X ^ a ∣
      v - u * ∑ h ∈ s, PowerSeries.C (γ h) * PowerSeries.X ^ (a - date h))
    (h : ℕ) (hs : h ∈ s) : γ h ∈ lettersBefore a := by
  set Q := ∑ h ∈ s, PowerSeries.C (γ h) * PowerSeries.X ^ (a - date h) with hQ
  have lt : a - date h < a := by
    have := pos h hs
    have := le h hs
    omega
  have uc : PowerSeries.constantCoeff u ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, u0]
    exact one_ne_zero
  have coefficient : coeff (a - date h) Q = γ h := by
    rw [hQ, map_sum, sum_eq_single h]
    · rw [PowerSeries.coeff_C_mul_X_pow, ite_eq_left rfl]
    · intro i hi ne
      rw [PowerSeries.coeff_C_mul_X_pow, ite_eq_right]
      intro e
      have := le i hi
      have := le h hs
      exact ne (inj (mem_coe.2 hi) (mem_coe.2 hs) (by omega))
    · exact fun c => absurd hs c
  have div : PowerSeries.X ^ a ∣ v * u⁻¹ - Q := by
    have e : v * u⁻¹ - Q = (v - u * Q) * u⁻¹ := by
      rw [sub_mul, mul_right_comm, PowerSeries.mul_inv_cancel _ uc, one_mul]
    rw [e]
    exact Dvd.dvd.mul_right line _
  have e := (PowerSeries.X_pow_dvd_iff.1 div) _ lt
  rw [map_sub, sub_eq_zero, coefficient] at e
  rw [← e, PowerSeries.coeff_mul]
  refine sum_mem fun p hp => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hp
  exact mul_mem (hv _ (by omega)) (unit_inv_low u u0 hu _ (by omega))

/-- **`LineFacts` with `m = D`.**  `v i` is the input of the ending of level `i` divided to head
one, on its line `eq:ending-line`; `A` carries the unit and `E i` the endings, each with a cut
before the date. -/
theorem lineFacts_of_chain (c : ℕ → HField) (DM : F.D ≤ M + 1)
    (chain : ∀ h i, F.level ≤ h → h < i → i ≤ F.data.k →
      F.data.rem (F.data.t h) < F.data.rem (F.data.t i))
    (c0 : ∀ h, F.level ≤ h → h ≤ F.data.k → c h ≠ 0)
    {A : Diagram} (hA : IsConnectedSkew A) (unit : F.unit = uS hA)
    (cutA : ∀ h, F.level ≤ h → h ≤ F.data.k → IsCut A (F.date h - 1))
    (E : ℕ → Diagram) (hE : ∀ i, IsConnectedSkew (E i))
    (cutE : ∀ i, F.level ≤ i → i ≤ F.data.k → IsCut (E i) (F.date i - 1))
    (line : ∀ i, F.level < i → i ≤ F.data.k → PowerSeries.X ^ F.date i ∣
      uS (hE i) - F.unit * ∑ h ∈ Icc F.level i,
        PowerSeries.C (c h / c i) * PowerSeries.X ^ (F.date i - F.date h)) :
    LineFacts F c F.D := by
  have datepos : ∀ h, 0 < F.date h := fun h => by
    have := F.dist_pos
    unfold ForceData.date
    omega
  have unit_low : ∀ h, F.level ≤ h → h ≤ F.data.k → ∀ t < F.date h,
      coeff t F.unit ∈ lettersBefore (F.date h) := fun h h1 h2 => by
    rw [unit]
    exact unit_low_before hA (datepos h) (cutA h h1 h2)
  have apart := dates_apart F chain
  have D0 : 0 < F.D := F.data.t_pos (le_trans F.level_le (Nat.le_succ _))
  refine
    { le_size := DM
      two_z := two_z_le_D F
      ne_zero := c0
      ratio_low := fun h i li ik lh hi => ?_
      dates := apart
      unit_low := unit_low }
  have mono : ∀ x ∈ Icc F.level i, ∀ y ∈ Icc F.level i, x < y → F.date x < F.date y := by
    intro x hx y hy xy
    rw [mem_Icc] at hx hy
    have := apart x y hx.1 xy (le_trans hy.2 ik)
    omega
  refine ratio_low_of_line (Icc F.level i) (fun h => c h / c i) F.date (F.date i)
    (fun x hx => ?_) (fun x _ => datepos x) (fun x hx y hy e => ?_) F.unit (uS (hE i))
    F.unit_head (unit_low i li.le ik)
    (unit_low_before (hE i) (datepos i) (cutE i li.le ik)) (line i li ik) h
    (mem_Icc.2 ⟨lh, hi⟩)
  · rcases eq_or_lt_of_le (mem_Icc.1 hx).2 with e | e
    · rw [e]
    · exact (mono x hx i (mem_Icc.2 ⟨li.le, le_rfl⟩) e).le
  · rcases lt_trichotomy x y with c' | c' | c'
    · exact absurd e (mono x (mem_coe.1 hx) y (mem_coe.1 hy) c').ne
    · exact c'
    · exact absurd e.symm (mono y (mem_coe.1 hy) x (mem_coe.1 hx) c').ne

end SkewExistenceAyb.Forces
