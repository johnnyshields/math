/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/RiseJoin.lean (cited tensor)
import SkewRestorationTensor.EndWindowDetection
import SkewRestorationTensor.FirstMotion
import SkewRestorationTensor.FiniteNeutralStrip
import SkewRestorationTensor.RepeatedUnion
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Recovering the period at a permanent rise

The cyclic increment argument of `lem:rise`, starting with the coefficient equation
`eq:rise-increment` on the actual placed rows.
-/

open scoped BigOperators
open Finset

namespace SkewRestorationTensor
namespace RiseJoin

open FirstMotion

variable {K : Type*} [Field K] {P Q : Entries K} {g c m p B r : ℕ}

/-- The actual placed equation before removing high terms. `G` is the coefficient list of
`f_r/u`; its constant is nonzero, not necessarily one. -/
structure PlacedIncrement (P : Entries K) (g c B r : ℕ) (G : ℕ → K) : Prop where
  grid : g ∣ r
  horizon : c ≤ B
  unit : G 0 ≠ 0
  support : ∀ n < c, ¬ g ∣ n → G n = 0
  equation : ∀ v y : ℤ, 0 ≤ y → y < c → v ≤ y → ¬ (g : ℤ) ∣ y →
    ∑ n ∈ range B, G n *
      (P (y - n) (y - v) - P (y + r) (y + r - v + n)) = 0

private theorem private_add {y s : ℤ} (h : ¬ (g : ℤ) ∣ y) (hs : (g : ℤ) ∣ s) :
    ¬ (g : ℤ) ∣ y + s := by
  intro h'
  exact h (by simpa using Int.dvd_sub h' hs)

private theorem private_sub {y s : ℤ} (h : ¬ (g : ℤ) ∣ y) (hs : (g : ℤ) ∣ s) :
    ¬ (g : ℤ) ∣ y - s := by
  intro h'
  exact h (by simpa using dvd_add h' hs)

/-- At the measured depths the terms with index at least `c` vanish by the cut at zero
and the private upper bound. The coefficients of `G` above the first period are unrestricted. -/
theorem PlacedIncrement.trim {a : ℕ} {T : ℤ} {G : ℕ → K}
    (D : PlacedIncrement P g c B r G) (ha : LeastGridPeriod P g T a)
    (cut : ∀ i j : ℤ, i < 0 → 0 ≤ j → P i j = 0)
    {v y : ℤ} (hvT : v ≤ T) (hupper : v - c ≤ 1 - (a : ℤ))
    (hy : 0 ≤ y) (hyc : y < c) (hvy : v ≤ y) (hyg : ¬ (g : ℤ) ∣ y) :
    ∑ n ∈ range c, G n * (maskedRow P g (v - n) (y - n) -
      maskedRow P g (v - n) (y + r)) = 0 := by
  have hgr := Int.natCast_dvd_natCast.mpr D.grid
  have hyr := private_add hyg hgr
  rw [← D.equation v y hy hyc hvy hyg]
  calc
    _ = ∑ n ∈ range c, G n * (P (y - n) (y - v) - P (y + r) (y + r - v + n)) := by
      apply sum_congr rfl
      intro n hn
      by_cases hng : g ∣ n
      · have hyng := private_sub hyg (Int.natCast_dvd_natCast.mpr hng)
        simp [maskedRow, hyng, hyr, show y - (n : ℤ) - (v - n) = y - v by omega,
          show y + (r : ℤ) - (v - n) = y + r - v + n by omega]
      · rw [D.support n (mem_range.mp hn) hng, zero_mul, zero_mul]
    _ = _ := by
      apply sum_subset (range_mono D.horizon)
      intro n _ hn
      have hn' : c ≤ n := le_of_not_gt fun h ↦ hn (mem_range.mpr h)
      have hz := maskedRow_zero_above ha cut (show v - (n : ℤ) ≤ T by omega)
        (show v - (n : ℤ) ≤ 1 - (a : ℤ) by omega) (y + r)
      simp only [maskedRow, ite_eq_right hyr,
        show y + (r : ℤ) - (v - n) = y + r - v + n by omega] at hz
      rw [cut _ _ (by omega) (by omega), hz, sub_self, mul_zero]

/-- The increment telescopes on a finite segment, with either sign of shift. -/
theorem sum_increments {A : Type*} [AddCommGroup A] (F : ℤ → A) (y s : ℤ) (N : ℕ) :
    ∑ k ∈ range N, (F (y + (k : ℤ) * s) - F (y + ((k : ℤ) + 1) * s)) =
      F y - F (y + (N : ℤ) * s) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih, Nat.cast_succ]
    abel

/-- A constant weighted increment on a periodic list is zero in characteristic zero. -/
theorem constant_increment_zero [CharZero K] {F : ℤ → K} {a : ℕ} (ha : 0 < a)
    (hF : Function.Periodic F (a : ℤ)) {y s : ℤ} {w C : K} (hw : w ≠ 0)
    (h : ∀ k : ℕ, w * (F (y + (k : ℤ) * s) - F (y + ((k : ℤ) + 1) * s)) = C) :
    F y = F (y + s) := by
  have hend : F (y + (a : ℤ) * s) = F y := by
    rw [mul_comm]
    exact hF.int_mul s y
  have hs : (a : K) * C = 0 := by
    calc
      (a : K) * C = ∑ k ∈ range a, w *
          (F (y + (k : ℤ) * s) - F (y + ((k : ℤ) + 1) * s)) := by simp [h, nsmul_eq_mul]
      _ = 0 := by rw [← mul_sum, sum_increments, hend, sub_self, mul_zero]
  have hz := (mul_eq_zero.mp hs).resolve_left (Nat.cast_ne_zero.mpr ha.ne')
  simpa [hz, hw, sub_eq_zero] using h 0

/-- The representative in `[b,b+a)` has the same value as the original argument for
an `a`-periodic list. -/
private theorem periodic_repr {A : Type*} {F : ℤ → A} {a z b : ℤ}
    (hF : Function.Periodic F a) : F (b + (z - b) % a) = F z := by
  have h := hF.int_mul ((z - b) / a) (b + (z - b) % a)
  change F (b + (z - b) % a + (z - b) / a * a) = _ at h
  have he := Int.emod_add_mul_ediv (z - b) a
  rw [show b + (z - b) % a + (z - b) / a * a = z by
    rw [mul_comm ((z - b) / a)]; omega] at h
  exact h.symm

/-- Every earlier private list is already stationary under the rise, and the positive-index
contribution is therefore constant along its cycles. Read one full period starting at any
nonnegative depth-fitting position, then cancel that constant by a cyclic sum. -/
private theorem period_at_depth [CharZero K] {a : ℕ} {T : ℤ} {G : ℕ → K}
    (D : PlacedIncrement P g c B r G) (ha : LeastGridPeriod P g T a)
    (cut : ∀ i j : ℤ, i < 0 → 0 ≤ j → P i j = 0)
    {v : ℤ} (hv : v ≤ T) (hfit : max 0 v + a ≤ c)
    (prev : ∀ u < v, Function.Periodic (maskedRow P g u) (r : ℤ)) :
    Function.Periodic (maskedRow P g v) (r : ℤ) := by
  classical
  intro y
  have hgr := Int.natCast_dvd_natCast.mpr D.grid
  by_cases hg : (g : ℤ) ∣ y
  · simp [maskedRow, hg, dvd_add hg hgr]
  have hc : 0 < c := by have := ha.pos; omega
  let b := max 0 v
  have hb₀ : 0 ≤ b := le_max_left _ _
  have hbv : v ≤ b := le_max_right _ _
  have hbfit : b + (a : ℤ) ≤ c := hfit
  let F := maskedRow P g v
  let tail (x : ℤ) := ∑ n ∈ (range c).erase 0, G n *
    (maskedRow P g (v - n) (x - n) - maskedRow P g (v - n) (x + r))
  have read (x : ℤ) (hpriv : ¬ (g : ℤ) ∣ x) :
      G 0 * (F x - F (x + r)) = -tail x := by
    let x' := b + (x - b) % (a : ℤ)
    have haZ : (0 : ℤ) < a := by exact_mod_cast ha.pos
    have h₁ := Int.emod_nonneg (x - b) haZ.ne'
    have h₂ := Int.emod_lt_of_pos (x - b) haZ
    have hxx : x' + (x - b) / (a : ℤ) * a = x := by
      dsimp [x']
      rw [mul_comm ((x - b) / (a : ℤ))]
      have := Int.emod_add_mul_ediv (x - b) (a : ℤ)
      omega
    have hx'g : ¬ (g : ℤ) ∣ x' := by
      intro hd
      exact hpriv (hxx ▸ dvd_add hd (dvd_mul_of_dvd_right ha.period.1 _))
    have hread := D.trim ha cut hv (by omega) (y := x') (by dsimp only [x']; omega)
      (by dsimp only [x']; omega) (by dsimp only [x']; omega) hx'g
    have hex : ∀ n : ℕ, maskedRow P g (v - n) (x' - n) = maskedRow P g (v - n) (x - n) ∧
        maskedRow P g (v - n) (x' + r) = maskedRow P g (v - n) (x + r) := by
      intro n
      have hp := (ha.period.2 _ (by omega : v - (n : ℤ) ≤ T)).int_mul ((x - b) / (a : ℤ))
      constructor
      · have he := hp (x' - n)
        change maskedRow P g (v - n) (x' - n + (x - b) / (a : ℤ) * a) = _ at he
        rw [show x' - (n : ℤ) + (x - b) / (a : ℤ) * a = x - n by omega] at he
        exact he.symm
      · have he := hp (x' + r)
        change maskedRow P g (v - n) (x' + r + (x - b) / (a : ℤ) * a) = _ at he
        rw [show x' + (r : ℤ) + (x - b) / (a : ℤ) * a = x + r by omega] at he
        exact he.symm
    have e : ∑ n ∈ range c, G n * (maskedRow P g (v - n) (x - n) -
        maskedRow P g (v - n) (x + r)) = 0 := by
      exact (sum_congr rfl (fun n _ ↦ by rw [(hex n).1, (hex n).2])).symm.trans hread
    rw [← sum_erase_add _ _ (mem_range.mpr hc : 0 ∈ range c)] at e
    exact eq_neg_of_add_eq_zero_right (by simpa [tail, F] using e)
  have tail_fixed (k : ℕ) : tail (y + (k : ℤ) * r) = tail y := by
    apply sum_congr rfl
    intro n hn
    have hn0 := (mem_erase.mp hn).1
    have hs := (prev (v - n) (by omega)).int_mul (k : ℤ)
    have h₁ := hs (y - n)
    have h₂ := hs (y + r)
    change maskedRow P g (v - n) (y - n + (k : ℤ) * r) = _ at h₁
    change maskedRow P g (v - n) (y + r + (k : ℤ) * r) = _ at h₂
    rw [show y - (n : ℤ) + (k : ℤ) * r = y + (k : ℤ) * r - n by abel] at h₁
    rw [show y + (r : ℤ) + (k : ℤ) * r = y + (k : ℤ) * r + r by abel] at h₂
    rw [h₁, h₂]
  symm
  apply constant_increment_zero ha.pos (ha.period.2 _ hv) D.unit (C := -tail y)
  intro k
  have hpriv := private_add hg (dvd_mul_of_dvd_right hgr (k : ℤ))
  have e := read (y + (k : ℤ) * r) hpriv
  rw [tail_fixed] at e
  simpa only [add_mul, one_mul, ← add_assoc] using e

/-- A placed rise preserves every list through the measured depth if a complete period
fits in the physical observations at each such depth. -/
theorem PlacedIncrement.period_through [CharZero K] {a : ℕ} {T : ℤ} {G : ℕ → K}
    (D : PlacedIncrement P g c B r G) (ha : LeastGridPeriod P g T a)
    (cut : ∀ i j : ℤ, i < 0 → 0 ≤ j → P i j = 0)
    (hfit : max 0 T + a ≤ c) : GridPeriodThrough P g T r := by
  refine ⟨Int.natCast_dvd_natCast.mpr D.grid, ?_⟩
  have lower (v : ℤ) (hv : v ≤ T) (h : v < 2 - (a : ℤ)) :
      Function.Periodic (maskedRow P g v) (r : ℤ) := by
    intro y
    rw [maskedRow_zero_above ha cut hv (by omega), maskedRow_zero_above ha cut hv (by omega)]
  have upper (n : ℕ) : ∀ v ≤ T, v = 2 - (a : ℤ) + n →
      Function.Periodic (maskedRow P g v) (r : ℤ) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro v hv hn
      apply period_at_depth D ha cut hv (by omega)
      intro u hu
      by_cases hl : u < 2 - (a : ℤ)
      · exact lower u (hu.le.trans hv) hl
      · let j := (u - (2 - (a : ℤ))).toNat
        have hj : (j : ℤ) = u - (2 - (a : ℤ)) := Int.toNat_of_nonneg (by omega)
        exact ih j (by omega) u (hu.le.trans hv) (by omega)
  intro v hv
  by_cases hl : v < 2 - (a : ℤ)
  · exact lower v hv hl
  · let n := (v - (2 - (a : ℤ))).toNat
    have hn : (n : ℤ) = v - (2 - (a : ℤ)) := Int.toNat_of_nonneg (by omega)
    exact upper n v hv (by omega)

/-- Additive periodicity is recovered when the unobserved increment sites lie in `[0,t)`
with `t≤m`, and both the shift and the ambient period are multiples of `m`. In particular,
each cycle under the shift contains at most one unobserved site. -/
theorem period_of_one_missing_per_cycle {A : Type*} {F : ℤ → A} {t s : ℤ}
    (hc : 0 < c) (hm : 0 < m) (hmc : m ∣ c) (hms : (m : ℤ) ∣ s)
    (ht : t ≤ m) (hF : Function.Periodic F (c : ℤ))
    (seen : ∀ y : ℤ, 0 ≤ y → y < c → t ≤ y → F (y + s) = F y) :
    Function.Periodic F s := by
  intro x
  let y := x % (c : ℤ)
  have hcp : (0 : ℤ) < c := by exact_mod_cast hc
  have hy₀ : 0 ≤ y := Int.emod_nonneg _ hcp.ne'
  have hyc : y < c := Int.emod_lt_of_pos _ hcp
  have hrepr (z : ℤ) : F (z % (c : ℤ)) = F z := by
    simpa using periodic_repr (z := z) (b := 0) hF
  have hsrepr : F (y + s) = F (x + s) := by
    have hshift := hF.int_mul (x / (c : ℤ)) (y + s)
    change F (y + s + x / (c : ℤ) * c) = _ at hshift
    have hdiv : y + (c : ℤ) * (x / (c : ℤ)) = x := Int.emod_add_mul_ediv _ _
    rw [show y + s + x / (c : ℤ) * c = x + s by rw [mul_comm (x / (c : ℤ))]; omega]
      at hshift
    exact hshift.symm
  rw [← hsrepr, ← hrepr x]
  by_cases hyv : t ≤ y
  · exact seen y hy₀ hyc hyv
  have hex : ∃ n : ℕ, 0 < n ∧ (y + (n : ℤ) * s) % (c : ℤ) = y := by
    refine ⟨c, hc, ?_⟩
    rw [mul_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt hy₀ hyc]
  let N := Nat.find hex
  have hN := Nat.find_spec hex
  change 0 < N ∧ (y + (N : ℤ) * s) % (c : ℤ) = y at hN
  have hsteps (k : ℕ) (hk : 0 < k) (hkN : k < N) :
      F (y + ((k : ℤ) + 1) * s) = F (y + (k : ℤ) * s) := by
    let z := y + (k : ℤ) * s
    let u := z % (c : ℤ)
    have hu₀ : 0 ≤ u := Int.emod_nonneg _ hcp.ne'
    have huc : u < c := Int.emod_lt_of_pos _ hcp
    have hmZ := Int.natCast_dvd_natCast.mpr hmc
    have hdiff : (m : ℤ) ∣ u - y := by
      have e : u - y = (k : ℤ) * s - (c : ℤ) * (z / (c : ℤ)) := by
        have hz : u + (c : ℤ) * (z / (c : ℤ)) = z := Int.emod_add_mul_ediv _ _
        change u + (c : ℤ) * (z / (c : ℤ)) = y + (k : ℤ) * s at hz
        omega
      rw [e]
      exact Int.dvd_sub (dvd_mul_of_dvd_right hms _) (dvd_mul_of_dvd_left hmZ _)
    have huv : t ≤ u := by
      by_contra! hl
      have hmpos : 0 < (m : ℤ) := by exact_mod_cast hm
      have hEq : u = y := by
        have hd := Int.modEq_iff_dvd.mpr hdiff
        change y % (m : ℤ) = u % (m : ℤ) at hd
        rw [Int.emod_eq_of_lt hy₀ (by omega), Int.emod_eq_of_lt hu₀ (by omega)] at hd
        exact hd.symm
      exact (Nat.not_le_of_lt hkN) (Nat.find_min' hex ⟨hk, hEq⟩)
    have hbase := seen u hu₀ huc huv
    have hshift := hF.int_mul (z / (c : ℤ)) (u + s)
    change F (u + s + z / (c : ℤ) * c) = _ at hshift
    have hz : u + (c : ℤ) * (z / (c : ℤ)) = z := Int.emod_add_mul_ediv _ _
    rw [show u + s + z / (c : ℤ) * c = z + s by rw [mul_comm (z / (c : ℤ))]; omega,
      hbase, hrepr z] at hshift
    simpa only [z, add_mul, one_mul, ← add_assoc] using hshift
  have chain (n : ℕ) (hn : n + 1 ≤ N) : F (y + ((n : ℤ) + 1) * s) = F (y + s) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have he := hsteps (n + 1) (by omega) (by omega)
      rw [Nat.cast_succ] at he ⊢
      exact he.trans (ih (by omega))
  have he := chain (N - 1) (by omega)
  have hh : ((N - 1 : ℕ) : ℤ) + 1 = N := by omega
  rw [hh] at he
  have hend := hrepr (y + (N : ℤ) * s)
  rw [hN.2] at hend
  exact he.symm.trans hend.symm

open PowerSeries SkewRestorationClock.Operators

/-- The actual bilateral projection and its rotated, suppressed projection satisfy
`eq:placed` below the first period. These data can be restricted to either first-motion regime. -/
structure PlacedProjection (P Q : Entries K) (g c p B : ℕ) : Prop where
  head : c ≤ p
  horizon : c ≤ B
  cut_zero : ∀ i j : ℤ, i < 0 → 0 ≤ j → P i j = 0
  cut_P : ∀ k j : ℕ, k < p → p ≤ j → P k j = 0
  cut_Q : ∀ k j : ℕ, k < c → c ≤ j → Q k j = 0
  private_zero : ∀ k < c, ¬ g ∣ k → ∀ j, discrepancy P Q k j = 0
  unit_zero : ∀ k, 0 < k → k < c → discrepancy P Q k 0 = 0
  paired : ∀ (i : ℤ) (j l : ℕ), 0 ≤ i → i < c → ¬ (g : ℤ) ∣ i →
    rawRow P Q B i j l + rawRow P Q B i l j = 0

/-- Restrict the placed measurements, not the conclusion, to the first-motion working range. -/
theorem PlacedProjection.first_motion_data {V : ℕ} (D : PlacedProjection P Q g c p B)
    (hm : LeastGridPeriod P g V m) (hV : V < m) (regime : Regime P g m c V) :
    Data P Q g m c p V B :=
  ⟨hm, hV, regime, D.head, D.horizon, D.cut_zero, D.cut_P, D.cut_Q, D.private_zero,
    D.unit_zero, fun _ j l _ hi hic hig ↦ D.paired _ j l hi hic hig⟩

/-- The formal logarithmic slope; in degree `n-1` this is `n` times the positive
logarithm coefficient in degree `n`. No logarithm of the constant is needed. -/
noncomputable def logSlope (F : K⟦X⟧) : K⟦X⟧ := F⁻¹ * PowerSeries.derivative F

/-- The coefficient-level Euler identity for the actual ratio `G=f_r/u`.
The degree-`j` coefficient of `H⁻¹ H'` is the coefficient of the Hall direction `δ_(j+1)`.
The finite horizon may exceed `k`: the coefficient of `G` need not depend only on the first
`k` letters. This is the input obtained from homogeneous scaling and `eq:placed-log`. -/
def PlacedLogEuler (P Q : Entries K) (c : ℕ) (H G : K⟦X⟧) : Prop :=
  ∀ k, 0 < k → k < c → ∃ J : ℕ, coeff (k - 1) (logSlope G) =
    ∑ j ∈ range J, coeff j (logSlope H) * discrepancy P Q k (j + 1)

private theorem coeff_mul_logSlope {G : K⟦X⟧} (hG : constantCoeff G ≠ 0) (n : ℕ) :
    coeff (n + 1) G * (n + 1 : ℕ) =
      ∑ k ∈ range (n + 1), coeff k (logSlope G) * coeff (n - k) G := by
  have e : logSlope G * G = PowerSeries.derivative G := by
    unfold logSlope
    rw [mul_right_comm, PowerSeries.inv_mul_cancel _ hG, one_mul]
  rw [Nat.cast_add, Nat.cast_one, ← coeff_derivative, ← e, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

private theorem not_moves_iff_periodic [NeZero m] {T v : ℤ}
    (hm : GridPeriodThrough P g T m) (hv : v ≤ T) (k : ℕ) :
    ¬ Moves P g m v k ↔ Function.Periodic (maskedRow P g v) (k : ℤ) := by
  have read (l : ℤ) : partner P g m v ((l : ZMod m) + (k : ZMod m)) =
      maskedRow P g v (l + v + k) := by
    rw [← Int.cast_natCast (R := ZMod m), ← Int.cast_add, partner_read hm hv]
    congr 1
    abel
  constructor
  · intro h y
    have e : partner P g m v ((y - v : ℤ) : ZMod m) =
        partner P g m v (((y - v : ℤ) : ZMod m) + (k : ZMod m)) :=
      not_not.mp (fun hn ↦ h ⟨_, hn⟩)
    rw [partner_read hm hv, read, sub_add_cancel] at e
    exact e.symm
  · intro h
    rintro ⟨l, hl⟩
    have he : (((l.val : ℕ) : ℤ) : ZMod m) = l := by simp
    have e := read (l.val : ℤ)
    rw [he, h] at e
    exact hl e.symm

/-- A positive index moving an earlier list cannot occur in `G` when its first cost is
at most `V+1`. The proof uses the logarithmic derivative product identity rather than
expanding the exponential. In a product contributing to a moving index, at least one
factor shifts that list nontrivially. -/
private theorem coeff_zero_of_motion [CharZero K] [NeZero m] {V : ℕ} {H G : K⟦X⟧}
    (D : PlacedIncrement P g c B r (fun n ↦ coeff n G)) (F : Data P Q g m c p V B)
    (E : PlacedLogEuler P Q c H G) :
    ∀ n, 0 < n → n < c → g ∣ n → ∀ v : ℤ, v ≤ V → (n : ℤ) + v ≤ V + 1 →
      Moves P g m v n → coeff n G = 0 := by
  have zero_slope {a : ℕ} (ha₀ : 0 < a) (hac : a < c) (hag : g ∣ a) {v : ℤ}
      (hv : v ≤ V) (hcost : (a : ℤ) + v ≤ V + 1) (hmove : Moves P g m v a) :
      coeff (a - 1) (logSlope G) = 0 := by
    obtain ⟨u, _, huv, hu⟩ := first_motion_exists F.period F.cut_zero hv hmove
    obtain ⟨J, hJ⟩ := E a ha₀ hac
    rw [hJ]
    exact sum_eq_zero fun j _ ↦ by
      rw [(first_motion_vanishing F).2 a (j + 1) u (by omega)
        ⟨ha₀, hac, hag⟩ (huv.trans hv) hu (by omega), mul_zero]
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn hnc hng v hv hcost hmove
    have hG : constantCoeff G ≠ 0 := by simpa only [← coeff_zero_eq_constantCoeff] using D.unit
    have hn' : n - 1 + 1 = n := by omega
    have he := coeff_mul_logSlope hG (n - 1)
    rw [hn'] at he
    have hsum : ∑ k ∈ range n, coeff k (logSlope G) * coeff (n - 1 - k) G = 0 := by
      apply sum_eq_zero
      intro k hk
      let a := k + 1
      let b := n - 1 - k
      have hkn := mem_range.mp hk
      have hab : a + b = n := by dsimp [a, b]; omega
      have ha₀ : 0 < a := by dsimp [a]; omega
      have hac : a < c := by omega
      have hbn : b < n := by omega
      change coeff k (logSlope G) * coeff b G = 0
      by_cases hb : g ∣ b
      · have ha := Nat.dvd_sub hng hb
        rw [show n - b = a by omega] at ha
        by_cases hma : Moves P g m v a
        · rw [← show a - 1 = k by rfl,
            zero_slope ha₀ hac ha hv (by omega) hma, zero_mul]
        · have hmb : Moves P g m v b := by
            by_contra hnot
            have hpA := (not_moves_iff_periodic F.period.period hv a).mp hma
            have hpB := (not_moves_iff_periodic F.period.period hv b).mp hnot
            have hpN := hpA.add_period hpB
            rw [← Nat.cast_add, hab] at hpN
            exact (not_moves_iff_periodic F.period.period hv n).mpr hpN hmove
          have hb₀ : 0 < b := by
            by_contra! hz
            have hzero : b = 0 := by omega
            obtain ⟨l, hl⟩ := hmb
            simp [hzero] at hl
          rw [ih b hbn hb₀ (by omega) hb v hv (by omega) hmb, mul_zero]
      · rw [D.support b (by omega) hb, mul_zero]
    rw [hsum] at he
    exact (mul_eq_zero.mp he).resolve_right (Nat.cast_ne_zero.mpr hn.ne')

/-- Long branch: the first-motion equations remove positive-index terms at the critical
depth. The omitted rows are supplied by the one-missing-increment argument, not by a placed
observation there. -/
theorem PlacedIncrement.long_branch [CharZero K] [NeZero m] {V : ℕ} {H G : K⟦X⟧}
    (D : PlacedIncrement P g c B r (fun n ↦ coeff n G))
    (Dproj : PlacedProjection P Q g c p B) (E : PlacedLogEuler P Q c H G)
    (hm : LeastGridPeriod P g V m) (hc : LeastGridPeriod P g ((V : ℤ) + 1) c)
    (hlong : 3 * m ≤ c) (hV : V + 1 < m) : c ∣ r := by
  have hmc : m ∣ c := hm.dvd ⟨hc.period.1, fun v hv ↦ hc.period.2 _ (by omega)⟩
  have hperiod := D.period_through hm Dproj.cut_zero (by omega)
  have hmr := hm.dvd hperiod
  have F := Dproj.first_motion_data hm (by omega) (Regime.full (Or.inl hlong))
  let v : ℤ := (V : ℤ) + 1
  have hstationary : Function.Periodic (maskedRow P g v) (r : ℤ) := by
    apply period_of_one_missing_per_cycle hc.pos hm.pos hmc (Int.natCast_dvd_natCast.mpr hmr)
      (show v ≤ (m : ℤ) by dsimp [v]; omega) (hc.period.2 _ le_rfl)
    intro y hy₀ hyc hvy
    by_cases hyg : (g : ℤ) ∣ y
    · simp [maskedRow, hyg, dvd_add hyg (Int.natCast_dvd_natCast.mpr D.grid)]
    -- At the critical depth only the tails use the earlier bound.
    have hraw := D.equation v y hy₀ hyc hvy hyg
    have hpos : ∀ n ∈ (range B).erase 0,
        coeff n G * (P (y - n) (y - v) - P (y + r) (y + r - v + n)) = 0 := by
      intro n hne
      have hn₀ : 0 < n := Nat.pos_of_ne_zero (mem_erase.mp hne).1
      have hgr := Int.natCast_dvd_natCast.mpr D.grid
      have hyr := private_add hyg hgr
      have hvn : v - (n : ℤ) ≤ V := by dsimp [v]; omega
      by_cases hnc : n < c
      · by_cases hng : g ∣ n
        · by_cases hmov : Moves P g m (v - n) n
          · rw [coeff_zero_of_motion D F E n hn₀ hnc hng _ hvn (by dsimp [v]; omega) hmov,
              zero_mul]
          · have hnstat := (not_moves_iff_periodic hm.period hvn n).mp hmov (y - n)
            have hrstat := hperiod.2 _ hvn y
            rw [sub_add_cancel] at hnstat
            have hz := hnstat.symm.trans hrstat.symm
            have hyng := private_sub hyg (Int.natCast_dvd_natCast.mpr hng)
            simp only [maskedRow, ite_eq_right hyng, ite_eq_right hyr,
              show y - (n : ℤ) - (v - n) = y - v by omega,
              show y + (r : ℤ) - (v - n) = y + r - v + n by omega] at hz
            rw [hz, sub_self, mul_zero]
        · rw [D.support n hnc hng, zero_mul]
      · have hz := maskedRow_zero_above hm Dproj.cut_zero hvn
          (show v - (n : ℤ) ≤ 1 - (m : ℤ) by dsimp [v]; omega) (y + r)
        simp only [maskedRow, ite_eq_right hyr,
          show y + (r : ℤ) - (v - n) = y + r - v + n by omega] at hz
        rw [Dproj.cut_zero _ _ (by omega) (by omega), hz, sub_self, mul_zero]
    have hb : 0 < B := hc.pos.trans_le D.horizon
    rw [← sum_erase_add _ _ (mem_range.mpr hb : 0 ∈ range B), sum_eq_zero hpos, zero_add]
      at hraw
    have hzero := (mul_eq_zero.mp hraw).resolve_left D.unit
    have hyr := private_add hyg (Int.natCast_dvd_natCast.mpr D.grid)
    simpa [maskedRow, hyg, hyr] using (sub_eq_zero.mp hzero).symm
  exact hc.dvd ⟨hperiod.1, fun u hu ↦ by
    rcases lt_or_eq_of_le hu with ht | ht
    · exact hperiod.2 u (by omega)
    · exact ht.symm ▸ hstationary⟩

/-- The least admissible divisor on the private rows of a reading. Testing smaller divisors
of `c` suffices here, since each also divides the ambient period divisor `d`. -/
structure LeastAdmissibleWithin (P : Entries K) (g c : ℕ) : Prop where
  pos : 0 < c
  period : GridPeriodThrough P g ((c : ℤ) - 1) c
  least : ∀ a : ℕ, g ∣ a → a ∣ c → GridPeriodThrough P g ((a : ℤ) - 1) a → c ≤ a

private theorem exists_least_grid_period {T : ℤ} {a : ℕ} (ha : 0 < a)
    (h : GridPeriodThrough P g T a) : ∃ s : ℕ, LeastGridPeriod P g T s := by
  classical
  have hex : ∃ s : ℕ, 0 < s ∧ GridPeriodThrough P g T s := ⟨a, ha, h⟩
  exact ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2,
    fun k hk hp ↦ Nat.find_min' hex ⟨hk, hp⟩⟩

/-- At the last admissible depth the least grid period is `c`, not just a divisor of `c`. -/
theorem LeastAdmissibleWithin.top (D : LeastAdmissibleWithin P g c) :
    LeastGridPeriod P g ((c : ℤ) - 1) c := by
  obtain ⟨s, hs⟩ := exists_least_grid_period D.pos D.period
  have hsc := hs.dvd D.period
  have hle := Nat.le_of_dvd D.pos hsc
  have hcs := D.least s (Int.natCast_dvd_natCast.mp hs.period.1) hsc
    ⟨hs.period.1, fun _ h ↦ hs.period.2 _ (by omega)⟩
  rwa [show s = c by omega] at hs

private theorem first_positive_attainment {a T : ℕ} (hT : LeastGridPeriod P g T a)
    (hzero : ¬ LeastGridPeriod P g 0 a) :
    ∃ V f : ℕ, 0 < V ∧ V ≤ T ∧ f < a ∧ LeastGridPeriod P g (V : ℤ) a ∧
      LeastGridPeriod P g ((V : ℤ) - 1) f := by
  classical
  have hex : ∃ V : ℕ, LeastGridPeriod P g V a := ⟨T, hT⟩
  let V := Nat.find hex
  have hV : LeastGridPeriod P g V a := Nat.find_spec hex
  have hp : 0 < V := by
    by_contra! hn
    have hz : V = 0 := by omega
    exact hzero (by simpa only [hz, Nat.cast_zero] using hV)
  obtain ⟨f, hf⟩ := exists_least_grid_period hV.pos
    (P := P) (g := g) (T := (V : ℤ) - 1)
    ⟨hV.period.1, fun _ h ↦ hV.period.2 _ (by omega)⟩
  have hfa : f ≤ a := hf.least _ hV.pos ⟨hV.period.1, fun _ h ↦ hV.period.2 _ (by omega)⟩
  have hlt : f < a := by
    by_contra! hn
    have hfe : f = a := by omega
    have hprev : LeastGridPeriod P g (↑(V - 1 : ℕ) : ℤ) a := by
      rw [show (↑(V - 1 : ℕ) : ℤ) = (V : ℤ) - 1 by omega]
      simpa only [hfe] using hf
    have he : V ≤ V - 1 := Nat.find_min' hex hprev
    omega
  exact ⟨V, f, hp, Nat.find_min' hex hT, hlt, hV, hf⟩

/-- Either depth zero already sees `c`, or at its first appearance the previous period `m`
is proper and the critical depth is strictly below `m`. -/
theorem LeastAdmissibleWithin.first_full_period (D : LeastAdmissibleWithin P g c) :
    LeastGridPeriod P g 0 c ∨ ∃ V m : ℕ, m < c ∧ m ∣ c ∧ V + 1 < m ∧
      LeastGridPeriod P g (V : ℤ) m ∧ LeastGridPeriod P g ((V : ℤ) + 1) c := by
  classical
  by_cases hz : LeastGridPeriod P g 0 c
  · exact Or.inl hz
  have hT : LeastGridPeriod P g (↑(c - 1 : ℕ) : ℤ) c := by
    rw [show (↑(c - 1 : ℕ) : ℤ) = (c : ℤ) - 1 by have := D.pos; omega]
    exact D.top
  obtain ⟨n, m, hn, _, hmc, hc, hm⟩ := first_positive_attainment hT hz
  have hmc' := hm.dvd ⟨hc.period.1, fun u hu ↦ hc.period.2 u (by omega)⟩
  have hnm : n < m := by
    by_contra! h
    have he := D.least m (Int.natCast_dvd_natCast.mp hm.period.1) hmc'
      ⟨hm.period.1, fun u hu ↦ hm.period.2 u (by omega)⟩
    omega
  refine Or.inr ⟨n - 1, m, hmc, hmc', by omega, ?_, ?_⟩
  · rwa [show (↑(n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 by omega]
  · rwa [show (↑(n - 1 : ℕ) : ℤ) + 1 = (n : ℤ) by omega]

/-- When the measured period `m` is to be used in the doubled comparison, choose its
first nonnegative attainment. This supplies the positive doubled range without assuming it. -/
theorem LeastAdmissibleWithin.doubled_test (D : LeastAdmissibleWithin P g c)
    (hc : c = 2 * m) {T : ℕ} (hm : LeastGridPeriod P g T m) (hT : T < m) :
    ∃ V : ℕ, V ≤ T ∧ V < m ∧ LeastGridPeriod P g (V : ℤ) m ∧ Regime P g m c V := by
  classical
  by_cases h0 : LeastGridPeriod P g 0 m
  · exact ⟨0, Nat.zero_le _, hm.pos, h0, Regime.full (Or.inr ⟨hc, rfl⟩)⟩
  obtain ⟨V, f, hV, hVT, hfm, hVm, hprev⟩ := first_positive_attainment hm h0
  exact ⟨V, hVT, hVT.trans_lt hT, hVm,
    doubled_regime_of_least_admissible hc hV hfm hVm hprev D.least⟩

/-- The recovered labels of an actual cut sector of length `b+1`. The two seat flags
use its own gauges. At site zero both original labels are put back, and only positive
sites are read from the padded inverse. -/
structure CutSector (Q : Entries K) {c : ℕ} (X Y : Fin c → Bool) (r b : ℕ) (H : K⟦X⟧) where
  /-- The sector fits in the first period. -/
  fits : r + (b + 1) ≤ c
  /-- The finite padded inverse of this weak sector. -/
  inverse : Matrix (Fin (b + 1)) (Fin (b + 1)) K
  /-- The selected input columns. -/
  cols : Finset (Fin (b + 1))
  /-- The selected output test rows. -/
  rows : Finset (Fin (b + 1))
  padded : IsPaddedInverse (mulMat b H) inverse cols rows
  /-- The restored input at the first site is removed for the projection. -/
  suppress : 0 ∉ cols
  /-- Its projection is the first sector of the placed projection. -/
  read : ∀ i j : Fin (b + 1), Q (i.val : ℤ) (j.val : ℤ) = projOp b inverse H i j
  /-- The two recovered support masks away from the restored site. -/
  input : ∀ i : Fin (b + 1), i ≠ 0 →
    (i ∈ cols ↔ Y ⟨r + i.val, by have := i.isLt; omega⟩ = true)
  output : ∀ i : Fin (b + 1), i ≠ 0 →
    (i ∉ rows ↔ X ⟨r + i.val, by have := i.isLt; omega⟩ = true)

/-- For each positive site, upper agreement of the two placed projections identifies both
labels of their cut sectors. The two gauges need not agree. -/
theorem CutSector.labels_agree {X Y : Fin c → Bool} {H : K⟦X⟧} {b V : ℕ}
    {Q₀ Q₁ : Entries K}
    (S₀ : CutSector Q₀ X Y 0 b H) (S₁ : CutSector Q₁ X Y (b + 1) b H)
    (D₀ : Data P Q₀ g (b + 1) c p V B) (D₁ : Data P Q₁ g (b + 1) c p V B)
    [CharZero K] (hH : constantCoeff H = 1) :
    ∀ i : Fin (b + 1), i ≠ 0 →
      X ⟨0 + i.val, by have := S₀.fits; have := i.isLt; omega⟩ =
        X ⟨b + 1 + i.val, by have := S₁.fits; have := i.isLt; omega⟩ ∧
      Y ⟨0 + i.val, by have := S₀.fits; have := i.isLt; omega⟩ =
        Y ⟨b + 1 + i.val, by have := S₁.fits; have := i.isLt; omega⟩ := by
  let : NeZero (b + 1) := ⟨by omega⟩
  let A₀ := projOp b S₀.inverse H
  let A₁ := projOp b S₁.inverse H
  have upper (i j : Fin (b + 1)) (hij : i ≤ j) : A₀ i j = A₁ i j := by
    change projOp b S₀.inverse H i j = projOp b S₁.inverse H i j
    by_cases hi : i = 0
    · subst i
      rw [padded_projection_row_zero _ H _ _ S₀.padded S₀.suppress hH,
        padded_projection_row_zero _ H _ _ S₁.padded S₁.suppress hH]
    · rw [← S₀.read, ← S₁.read]
      have hi' : 0 < i.val := Nat.pos_of_ne_zero fun h ↦ hi (Fin.ext h)
      have h₀ := (first_motion_vanishing D₀).1 i.val j.val hi' hij j.isLt
      have h₁ := (first_motion_vanishing D₁).1 i.val j.val hi' hij j.isLt
      exact (sub_eq_zero.mp h₀).symm.trans (sub_eq_zero.mp h₁)
  have upper' (i j : Fin (b + 1)) (hij : i ≤ j) : (1 - A₀) i j = (1 - A₁) i j := by
    rw [Matrix.sub_apply, Matrix.sub_apply, upper i j hij]
  intro i hi
  have flags₀ := padded_projection_flag_tests S₀.padded S₀.suppress hH i
  have flags₁ := padded_projection_flag_tests S₁.padded S₁.suppress hH i
  have out := (S₀.output i hi).symm.trans (flags₀.2.symm.trans
    ((flags_eq_of_upper_eq (1 - A₀) (1 - A₁) upper' i).trans
      (flags₁.2.trans (S₁.output i hi))))
  have inp := (S₀.input i hi).symm.trans (flags₀.1.symm.trans
    ((flags_eq_of_upper_eq A₀ A₁ upper i).trans (flags₁.1.trans (S₁.input i hi))))
  exact ⟨Bool.eq_iff_iff.mpr out, Bool.eq_iff_iff.mpr inp⟩

/-- A repeat of the actual union masks at divisor `a`, with excess one in the shorter
period. Neither uniqueness of the rises in the original period nor a projection period
is part of this predicate. -/
structure RepeatsWithExcessOne {c : ℕ} (X Y : Fin c → Bool) (a : ℕ) : Prop where
  dvd : a ∣ c
  masks : ∀ i j : Fin c, i.val % a = j.val % a → X i = X j ∧ Y i = Y j
  excess : periodPrefix (unionStep X Y) a = 1

private theorem two_le_mul_of_dvd (hmc : m ∣ c) (hlt : m < c) :
    c = 2 * m ∨ 3 * m ≤ c := by
  obtain ⟨a, rfl⟩ := hmc
  have ha : 2 ≤ a := by
    by_contra! h
    have he : a = 0 ∨ a = 1 := by omega
    rcases he with he | he <;> simp_all
  by_cases he : a = 2
  · exact Or.inl (by rw [he, mul_comm])
  · exact Or.inr (by rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega))

private theorem eq_zero_or_eq_of_doubled {s : ℕ} (hs : s < 2 * m) (hms : m ∣ s) :
    s = 0 ∨ s = m := by
  obtain ⟨k, rfl⟩ := hms
  have hm : 0 < m := by by_contra! h; simp [show m = 0 by omega] at hs
  have hk : k < 2 := by
    by_contra! h
    have he := Nat.mul_le_mul_left m h
    rw [mul_comm m 2] at he
    omega
  have he : k = 0 ∨ k = 1 := by omega
  rcases he with he | he <;> simp [he]

private theorem permanentRises_iff {f : ℤ → ℤ} {y : ℤ} :
    y ∈ permanentRises f (c : ℤ) ↔ (0 ≤ y ∧ y < c) ∧ LastRise f (f y) y := by
  classical
  simp [permanentRises]

/-- If the two phases are the only possible permanent rises, both are present, and
their sectors have the same labels, the actual word repeats with excess one at half
the period. The count comes from the drift walk, not from a separate mask hypothesis. -/
theorem doubled_repeats_with_excess_one {X Y : Fin c → Bool} (hc : c = 2 * m)
    (hm : 0 < m)
    (walk : DriftWalk (periodicHeight (unionStep X Y) c) c (periodPrefix (unionStep X Y) c))
    (zeroRise : (0 : ℤ) ∈ permanentRises (periodicHeight (unionStep X Y) c) c)
    (halfRise : (m : ℤ) ∈ permanentRises (periodicHeight (unionStep X Y) c) c)
    (multiples : ∀ r : ℕ, (r : ℤ) ∈ permanentRises (periodicHeight (unionStep X Y) c) c → m ∣ r)
    (labels : ∀ i : Fin m,
      X ⟨i.val, by have := i.isLt; omega⟩ = X ⟨m + i.val, by have := i.isLt; omega⟩ ∧
      Y ⟨i.val, by have := i.isLt; omega⟩ = Y ⟨m + i.val, by have := i.isLt; omega⟩) :
    RepeatsWithExcessOne X Y m := by
  classical
  have rises : permanentRises (periodicHeight (unionStep X Y) c) (c : ℤ) =
      {0, (m : ℤ)} := by
    ext y
    constructor
    · intro hy
      have hyr := (permanentRises_iff.mp hy).1
      have hnat : (y.toNat : ℤ) = y := Int.toNat_of_nonneg hyr.1
      have hdvd := multiples y.toNat (by simpa only [hnat] using hy)
      rcases eq_zero_or_eq_of_doubled (by omega) hdvd with h | h
      · have : y = 0 := by omega
        simp [this]
      · have : y = m := by omega
        simp [this]
    · intro hy
      rcases (by simpa only [mem_insert, mem_singleton] using hy : y = 0 ∨ y = m) with h | h
      · exact h.symm ▸ zeroRise
      · exact h.symm ▸ halfRise
  have hcount := walk.card_permanentRises
  rw [rises, card_pair (by omega : (0 : ℤ) ≠ m)] at hcount
  have htotal : periodPrefix (unionStep X Y) c = 2 := by
    have := walk.drift_pos
    omega
  have hsum : periodPrefix (unionStep X Y) c = 2 * periodPrefix (unionStep X Y) m := by
    let f := unionStep X Y
    change ∑ j ∈ range c, f j = 2 * ∑ j ∈ range m, f j
    rw [hc, two_mul, Finset.sum_range_add]
    have he : ∑ j ∈ range m, f (m + j) = ∑ j ∈ range m, f j := by
      apply sum_congr rfl
      intro j hj
      have hjm := mem_range.mp hj
      have e := labels ⟨j, hjm⟩
      simp only [f, unionStep, dite_eq_left (show j < c by omega),
        dite_eq_left (show m + j < c by omega)]
      rw [← e.1, ← e.2]
    rw [he, two_mul]
  refine ⟨hc ▸ dvd_mul_left m 2, ?_, by omega⟩
  have phase (i : Fin c) : X ⟨i.val % m, by have := Nat.mod_lt i.val hm; omega⟩ = X i ∧
      Y ⟨i.val % m, by have := Nat.mod_lt i.val hm; omega⟩ = Y i := by
    by_cases hi : i.val < m
    · simp [Nat.mod_eq_of_lt hi]
    · have hmod : i.val % m = i.val - m := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by have := i.isLt; omega)]
      have e := labels ⟨i.val % m, Nat.mod_lt _ hm⟩
      have he : (⟨m + i.val % m, by have := Nat.mod_lt i.val hm; omega⟩ : Fin c) = i :=
        Fin.ext (show m + i.val % m = i.val by omega)
      rwa [he] at e
  intro i j hij
  have eq : (⟨i.val % m, by have := Nat.mod_lt i.val hm; omega⟩ : Fin c) =
      ⟨j.val % m, by have := Nat.mod_lt j.val hm; omega⟩ := Fin.ext hij
  exact ⟨(phase i).1.symm.trans ((congrArg X eq).trans (phase j).1),
    (phase i).2.symm.trans ((congrArg Y eq).trans (phase j).2)⟩

open SkewRestorationClock.Domino SkewRestorationClock.Ribbon
open scoped Matrix

/-- A suppressed weak square for the repeated union with excess one. The input at the start
is omitted from the inverse, not from the union. The positive sites retain both actual masks. -/
structure SuppressedWeakSquare {c : ℕ} (X Y : Fin c → Bool) (a : ℕ) (H : K⟦X⟧) where
  /-- The proposed period is nonempty and embeds into the observed period. -/
  pos : 0 < a
  fits : a ≤ c
  /-- The padded inverse over the short period. -/
  inverse : Matrix (Fin a) (Fin a) K⟦X⟧
  /-- The selected columns with the start suppressed. -/
  cols : Finset (Fin a)
  /-- The rows where the heat output is tested. -/
  rows : Finset (Fin a)
  padded : IsPaddedInverse (phaseMat a H) inverse cols rows
  input : ∀ i : Fin a, i ∈ cols ↔ i.val ≠ 0 ∧ Y ⟨i.val, i.isLt.trans_le fits⟩ = true
  output : ∀ i : Fin a, i ∈ rows ↔ X ⟨i.val, i.isLt.trans_le fits⟩ = false

/-- The physical origin of the excess-one weak square. -/
def SuppressedWeakSquare.start {X Y : Fin c → Bool} {a : ℕ} {H : K⟦X⟧}
    (S : SuppressedWeakSquare X Y a H) : Fin a := ⟨0, S.pos⟩

/-- The normalized solution with unit input at the origin and zero at all later starts. -/
noncomputable def SuppressedWeakSquare.signal {X Y : Fin c → Bool} {a : ℕ} {H : K⟦X⟧}
    (S : SuppressedWeakSquare X Y a H) : K⟦X⟧ := cycSig S.inverse H S.start

/-- The letter derivations of the original reading. The first equality can be tested on
finite prefixes of any required length; every positive input is allowed. The second
is the positive-row neutral log readout, with no premise about a short projection period. -/
def OriginalHallReadout (P : Entries K) (H u : K⟦X⟧) : Prop :=
  ∀ i j : ℕ, 0 < i → 0 < j → ∀ N : ℕ, ∃ D : Derivation ℤ K K,
    (∀ n < N, coeff n (serD D H) = coeff n (H * X ^ j)) ∧
      coeff i (u⁻¹ * serD D u) = -P i j

/-- The actual signals satisfy the union masks after reducing the physical sites modulo `c`. -/
def ObeysUnion {c : ℕ} (hc : 0 < c) (X Y : Fin c → Bool) (H u : K⟦X⟧) : Prop :=
  (∀ n, Y ⟨n % c, Nat.mod_lt _ hc⟩ = false → coeff n u = 0) ∧
    (∀ n, X ⟨n % c, Nat.mod_lt _ hc⟩ = false → coeff n (H * u) = 0)

private theorem phase_point_zero {a : ℕ} (ha : 0 < a) :
    phaseVec a (1 : K⟦X⟧) = Pi.single (⟨0, ha⟩ : Fin a) 1 := by
  classical
  funext j
  have e := phase_X_pow (K := K) (⟨0, ha⟩ : Fin a) j
  simpa [phaseVec, Pi.single_apply] using e

/-- The phase-zero coefficient is the starting-data series of all successive copies.
The weak square determines all other phases from it by a single linear solve. -/
private theorem weak_square_signal {X Y : Fin c → Bool} {a : ℕ} {H u : K⟦X⟧}
    (hc : 0 < c) (R : RepeatsWithExcessOne X Y a) (S : SuppressedWeakSquare X Y a H)
    (hu : ObeysUnion hc X Y H u) :
    phaseVec a u = phase a u 0 • phaseVec a S.signal := by
  classical
  have hmod (n : ℕ) (i : Fin a) : ((n * a + i.val) % c) % a = i.val := by
    rw [Nat.mod_mod_of_dvd _ R.dvd, Nat.add_comm, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt i.isLt]
  have labels (n : ℕ) (i : Fin a) :=
    R.masks ⟨(n * a + i.val) % c, Nat.mod_lt _ hc⟩ ⟨i.val, i.isLt.trans_le S.fits⟩
      ((hmod n i).trans (Nat.mod_eq_of_lt i.isLt).symm)
  have hsup (i : Fin a) (hi : i ∉ S.cols) (h0 : i ≠ S.start) : phaseVec a u i = 0 := by
    have hi₀ : i.val ≠ 0 := fun h ↦ h0 (Fin.ext h)
    have hy := Bool.eq_false_iff.mpr (fun h ↦ hi ((S.input i).mpr ⟨hi₀, h⟩))
    ext n
    simp only [phaseVec, coeff_phase, map_zero]
    exact hu.1 _ ((labels n i).2.trans hy)
  have htest (i : Fin a) (hi : i ∈ S.rows) : (phaseMat a H *ᵥ phaseVec a u) i = 0 := by
    rw [← phaseVec_mul]
    ext n
    simp only [phaseVec, coeff_phase, map_zero]
    exact hu.2 _ ((labels n i).1.trans ((S.output i).mp hi))
  have hz : S.start ∉ S.cols := fun h ↦ ((S.input _).mp h).1 rfl
  have e := signal_unique S.padded hz hsup htest
  have hf := phaseVec_cycSig S.inverse H S.start
  simp only [SuppressedWeakSquare.start, Fin.val_mk, pow_zero] at hf
  change phaseVec a S.signal = _ at hf
  rw [hf, phase_point_zero S.pos]
  exact e

private theorem weak_square_log_agreement {X Y : Fin c → Bool} {a : ℕ} {H u : K⟦X⟧}
    (hc : 0 < c) (R : RepeatsWithExcessOne X Y a) (S : SuppressedWeakSquare X Y a H)
    (hu : ObeysUnion hc X Y H u) (hu₀ : constantCoeff u ≠ 0)
    (D : Derivation ℤ K K) {n : ℕ} (hn : ¬ a ∣ n) :
    coeff n (u⁻¹ * serD D u) = coeff n (S.signal⁻¹ * serD D S.signal) := by
  classical
  let f := S.signal
  let t := phase a u 0
  have hv : phaseVec a u = t • phaseVec a f := weak_square_signal hc R S hu
  have hf₀ : constantCoeff f ≠ 0 := by
    have hz : S.start ∉ S.cols := fun h ↦ ((S.input _).mp h).1 rfl
    have he := (cyclic_input_masks S.padded S.start).1 S.start hz
    rw [ite_eq_left rfl] at he
    have he' := congrArg (coeff 0) he
    simp only [coeff_phase, Nat.zero_mul, zero_add, SuppressedWeakSquare.start, Fin.val_mk,
      coeff_zero_eq_constantCoeff, map_one] at he'
    change constantCoeff f = 1 at he'
    simp [he']
  have hdt : phaseVec a (serD D u) =
      serD D t • phaseVec a f + t • phaseVec a (serD D f) := by
    funext j
    have e : phase a u j.val = t * phase a f j.val := congrFun hv j
    simp only [phaseVec, phase_serD, Pi.add_apply, Pi.smul_apply, smul_eq_mul, e, serD_mul]
  have hdiv : t • phaseVec a (u⁻¹ * f) = phaseVec a (1 : K⟦X⟧) := by
    rw [phaseVec_mul, ← Matrix.mulVec_smul, ← hv, ← phaseVec_mul,
      PowerSeries.inv_mul_cancel _ hu₀]
  have ht : t ≠ 0 := by
    intro h
    have he := congrArg (coeff 0) h
    simp only [t, coeff_phase, Nat.zero_mul, add_zero, coeff_zero_eq_constantCoeff,
      map_zero] at he
    exact hu₀ he
  have hshift (w : K⟦X⟧) :
      t • phaseVec a (u⁻¹ * w) = phaseVec a (f⁻¹ * w) := by
    have e : u⁻¹ * w = (f⁻¹ * w) * (u⁻¹ * f) := by
      calc
        _ = u⁻¹ * w * (f⁻¹ * f) := by rw [PowerSeries.inv_mul_cancel _ hf₀, mul_one]
        _ = _ := by ring
    rw [e, phaseVec_mul, ← Matrix.mulVec_smul, hdiv, ← phaseVec_mul, mul_one]
  have hlog : phaseVec a (u⁻¹ * serD D u) =
      serD D t • phaseVec a (u⁻¹ * f) + phaseVec a (f⁻¹ * serD D f) := by
    rw [phaseVec_mul, hdt, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      ← phaseVec_mul, ← phaseVec_mul, hshift]
  let j : Fin a := ⟨n % a, Nat.mod_lt _ S.pos⟩
  have hj : j ≠ S.start := fun h ↦ hn (Nat.dvd_of_mod_eq_zero (congrArg Fin.val h))
  have hrow := congrFun hdiv j
  change t * phase a (u⁻¹ * f) j.val = _ at hrow
  rw [phase_point_zero S.pos] at hrow
  change _ = (Pi.single S.start (1 : K⟦X⟧) : Fin a → K⟦X⟧) j at hrow
  rw [Pi.single_eq_of_ne hj] at hrow
  have hz := (mul_eq_zero.mp hrow).resolve_left ht
  have he := congrFun hlog j
  simp only [phaseVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hz, mul_zero, zero_add] at he
  have ec := congrArg (coeff (n / a)) he
  rw [coeff_phase, coeff_phase] at ec
  have hn' : n / a * a + j.val = n := by dsimp only [j]; simpa [mul_comm] using Nat.div_add_mod n a
  rwa [hn'] at ec

private theorem phase_entry_shift {a : ℕ} (ha : 0 < a)
    (A : Matrix (Fin a) (Fin a) K⟦X⟧) (i j : ℤ) :
    bilateralPhaseEntry a ha A (i + a) (j + a) = bilateralPhaseEntry a ha A i j := by
  have haZ : (a : ℤ) ≠ 0 := by exact_mod_cast ha.ne'
  have hd (x : ℤ) : (x + (a : ℤ)) / a = x / a + 1 := by
    simpa only [one_mul] using Int.add_mul_ediv_right x 1 haZ
  have hp (x : ℤ) : integerPhase a ha (x + a) = integerPhase a ha x := by
    apply Fin.ext
    simp [integerPhase]
  have he : i / (a : ℤ) + 1 - (j / (a : ℤ) + 1) = i / (a : ℤ) - j / (a : ℤ) := by omega
  simp only [bilateralPhaseEntry, hd, hp, add_le_add_iff_right, he]

private theorem coeff_cycApply_pow {a : ℕ} (ha : 0 < a)
    (A : Matrix (Fin a) (Fin a) K⟦X⟧) (i j : ℕ) :
    coeff i (cycApply A (X ^ j)) = bilateralPhaseEntry a ha A i j := by
  classical
  let j₀ : Fin a := ⟨j % a, Nat.mod_lt _ ha⟩
  have hφ (k : ℕ) (f : K⟦X⟧) (l : Fin a) :
      phase a (X ^ (a * k) * f) l.val = X ^ k * phase a f l.val := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, pow_add, mul_comm (X ^ (a * k) : K⟦X⟧), mul_assoc,
        phase_X_pow_mul _ l.isLt, ih, pow_succ', mul_assoc]
  have hφj : phaseVec a (X ^ j : K⟦X⟧) =
      (X ^ (j / a) : K⟦X⟧) • Pi.single j₀ 1 := by
    have he : a * (j / a) + j₀.val = j := by dsimp only [j₀]; exact Nat.div_add_mod j a
    funext l
    change phase a (X ^ j : K⟦X⟧) l.val = _
    conv_lhs => rw [← he]
    rw [pow_add, hφ, phase_X_pow j₀ l]
    simp [Pi.single_apply]
  have hact := phaseVec_cycApply A (X ^ j)
  rw [hφj, Matrix.mulVec_smul, Matrix.mulVec_single_one] at hact
  let i₀ : Fin a := ⟨i % a, Nat.mod_lt _ ha⟩
  have ec := congrArg (coeff (i / a)) (congrFun hact i₀)
  change coeff (i / a) (phase a (cycApply A (X ^ j)) i₀.val) =
    coeff (i / a) (X ^ (j / a) * A i₀ j₀) at ec
  rw [coeff_phase, coeff_X_pow_mul'] at ec
  have hi : i / a * a + i₀.val = i := by dsimp only [i₀]; simpa [mul_comm] using Nat.div_add_mod i a
  rw [hi] at ec
  simp only [bilateralPhaseEntry, integerPhase, ← Int.natCast_ediv, ← Int.natCast_emod,
    Int.toNat_sub, Int.toNat_natCast, Int.ofNat_le]
  exact ec

/-- Excess-one branch: solve the shorter repeated word with the unmodified positive masks,
compare logarithmic variations, and transport to the signed line. The period of the
suppressed projection is derived from its phase matrix, not assumed for either projection. -/
theorem period_of_excess_one {X Y : Fin c → Bool} {a : ℕ} {H u : K⟦X⟧}
    (hc : 0 < c) (hp : 0 < p) (hpc : c ∣ p) (R : RepeatsWithExcessOne X Y a)
    (S : SuppressedWeakSquare X Y a H)
    (hu : ObeysUnion hc X Y H u) (hu₀ : constantCoeff u ≠ 0)
    (hall : OriginalHallReadout P H u)
    (original : ∀ i j : ℤ, P (i + p) (j + p) = P i j) :
    ∀ v y : ℤ, ¬ (a : ℤ) ∣ y → P (y + a) (y + a - v) = P y (y - v) := by
  let A := cycProj S.inverse H S.signal
  let F := bilateralPhaseEntry a S.pos A
  have agree (i j : ℕ) (hi : 0 < i) (hj : 0 < j) (hig : ¬ a ∣ i) : P i j = F i j := by
    let J := i + 1
    have hf : i < J * a := by
      have hle := Nat.mul_le_mul_left J (show 1 ≤ a by have := S.pos; omega)
      simp only [mul_one] at hle
      exact (Nat.lt_succ_self i).trans_le hle
    obtain ⟨D, hheat, hP⟩ := hall i j hi hj (J * a)
    have hQ := cyc_partial_log_series_mod D J hheat (cycSig_isCycSignal S.padded S.start) hf
    change coeff i (S.signal⁻¹ * serD D S.signal) =
      coeff i (-cycApply A (PowerSeries.X ^ j)) at hQ
    rw [map_neg, coeff_cycApply_pow S.pos] at hQ
    have h := weak_square_log_agreement hc R S hu hu₀ D hig
    rw [hP, hQ] at h
    exact neg_inj.mp h
  intro v y hy
  let n : ℕ := (max 0 (max (-y) (v - y))).toNat + 1
  have hn : (n : ℤ) > max 0 (max (-y) (v - y)) := by dsimp only [n]; omega
  have hp' : 1 ≤ (p : ℤ) := by omega
  have hnp : (n : ℤ) ≤ (n : ℤ) * p := by
    simpa using mul_le_mul_of_nonneg_left hp' (show 0 ≤ (n : ℤ) by omega)
  let x := y + (n : ℤ) * p
  have hx : 0 < x := by dsimp only [x]; omega
  have hcol : 0 < x - v := by dsimp only [x]; omega
  have hax := Int.natCast_dvd_natCast.mpr (R.dvd.trans hpc)
  have hxg := private_add hy (dvd_mul_of_dvd_right hax (n : ℤ))
  have ha : (a : ℤ) ∣ (a : ℤ) := dvd_refl _
  have hxg' := private_add hxg ha
  have shifted (z w : ℤ) : P (z + (n : ℤ) * p) (w + (n : ℤ) * p) = P z w := by
    have he : Function.Periodic (fun k : ℤ ↦ P (z + k) (w + k)) (p : ℤ) := by
      intro k
      simpa only [add_assoc] using original (z + k) (w + k)
    simpa only [zero_add, add_zero, Int.cast_id] using he.int_mul (n : ℤ) 0
  have fit (z w : ℤ) (hz : 0 < z) (hw : 0 < w) (hzg : ¬ (a : ℤ) ∣ z) : P z w = F z w := by
    have hzn := Int.toNat_of_nonneg hz.le
    have hwn := Int.toNat_of_nonneg hw.le
    have h := agree z.toNat w.toNat (by omega) (by omega) (fun hd ↦
      hzg (hzn ▸ Int.natCast_dvd_natCast.mpr hd))
    rwa [hzn, hwn] at h
  calc
    P (y + a) (y + a - v) = P (x + a) (x + a - v) := by
      have h := shifted (y + a) (y + a - v)
      convert h.symm using 2 <;> dsimp only [x] <;> ring
    _ = F (x + a) (x + a - v) := fit _ _ (by omega) (by omega) hxg'
    _ = F x (x - v) := by
      have h := phase_entry_shift S.pos A x (x - v)
      simpa only [show x - v + (a : ℤ) = x + a - v by abel] using h
    _ = P x (x - v) := (fit _ _ hx hcol hxg).symm
    _ = P y (y - v) := by
      dsimp only [x]
      rw [show y + (n : ℤ) * p - v = y - v + (n : ℤ) * p by abel]
      exact shifted _ _

/-- The repeated union's permanent rises represented in the actual first period. -/
noncomputable def unionRises {c : ℕ} (X Y : Fin c → Bool) : Finset ℤ :=
  permanentRises (periodicHeight (unionStep X Y) c) c

/-- The local readouts supplied by the solution with unit input at a permanent rise.
`signal` is the placed series after removing the initial monomial `z^r`. -/
structure PlacedRise (P : Entries K) (H u : K⟦X⟧) (g c p B r : ℕ) where
  /-- The placed signal after removing the initial monomial. -/
  signal : K⟦X⟧
  /-- The local projection after suppressing the start. -/
  projection : Entries K
  increment : PlacedIncrement P g c B r (fun n ↦ coeff n (signal * u⁻¹))
  paired : PlacedProjection P projection g c p B
  euler : PlacedLogEuler P projection c H (signal * u⁻¹)

/-- The geometric inputs to the join. A smaller excess-one word asks only for the
padded inverse of its own suppressed masks. The two cut sectors, when present, are
restrictions of the same rotated projections that supply the placed equations. -/
structure UnionReadouts (P : Entries K) {c : ℕ} (X Y : Fin c → Bool) (H u : K⟦X⟧)
    (g p B : ℕ) where
  /-- Measurements supplied separately by each actual permanent rise. -/
  placed : ∀ r : ℕ, (r : ℤ) ∈ unionRises X Y → PlacedRise P H u g c p B r
  /-- Padded inverses on the two weak sectors in the doubled comparison. -/
  doubled : ∀ b : ℕ, c = 2 * (b + 1) →
    (∀ s : ℕ, (s : ℤ) ∈ unionRises X Y → b + 1 ∣ s) →
    ∀ (h₀ : (0 : ℤ) ∈ unionRises X Y) (h₁ : (↑(b + 1 : ℕ) : ℤ) ∈ unionRises X Y),
    Nonempty (CutSector (placed 0 h₀).projection X Y 0 b H ×
      CutSector (placed (b + 1) h₁).projection X Y (b + 1) b H)
  /-- The suppressed weak inverse for a repeat with excess one. -/
  weak : ∀ a : ℕ, g ∣ a → RepeatsWithExcessOne X Y a →
    Nonempty (SuppressedWeakSquare X Y a H)

private theorem union_rise_labels {X Y : Fin c → Bool} (hc : 0 < c) {i : Fin c}
    (hi : (i.val : ℤ) ∈ unionRises X Y) : X i = true ∧ Y i = true := by
  have hr := (permanentRises_iff.mp hi).2
  have e := repeated_union_rise_has_two_labels hc X Y hr
  have he : ((i.val : ℤ) % c).toNat = i.val := by
    rw [Int.emod_eq_of_lt (by omega) (by have := i.isLt; omega), Int.toNat_natCast]
  have hh : (⟨((i.val : ℤ) % c).toNat, by omega⟩ : Fin c) = i := Fin.ext he
  change X ⟨((i.val : ℤ) % c).toNat, by omega⟩ = true ∧
    Y ⟨((i.val : ℤ) % c).toNat, by omega⟩ = true at e
  rwa [hh] at e

/-- Starting at the placed readouts, the cyclic argument gives one permanent rise and
the all-depth private period. No rise count or all-depth period is an input. -/
theorem unique_rise_and_private_period [CharZero K] {X Y : Fin c → Bool} {H u : K⟦X⟧}
    (D : LeastAdmissibleWithin P g c) (hp : 0 < p) (hcp : c ∣ p) (hH : constantCoeff H = 1)
    (walk : DriftWalk (periodicHeight (unionStep X Y) c) c (periodPrefix (unionStep X Y) c))
    (initial : (0 : ℤ) ∈ unionRises X Y)
    (read : UnionReadouts P X Y H u g p B)
    (hu : ObeysUnion D.pos X Y H u) (hu₀ : constantCoeff u ≠ 0)
    (hall : OriginalHallReadout P H u)
    (original : ∀ i j : ℤ, P (i + p) (j + p) = P i j) :
    unionRises X Y = {0} ∧ periodPrefix (unionStep X Y) c = 1 ∧
      ∀ v y : ℤ, ¬ (c : ℤ) ∣ y → P (y + c) (y + c - v) = P y (y - v) := by
  classical
  have excess_period (a : ℕ) (hga : g ∣ a) (R : RepeatsWithExcessOne X Y a) :=
    period_of_excess_one D.pos hp hcp R (Classical.choice (read.weak a hga R)) hu hu₀ hall original
  have only_full (a : ℕ) (hga : g ∣ a) (R : RepeatsWithExcessOne X Y a) : c ≤ a := by
    have hga' := Int.natCast_dvd_natCast.mpr hga
    refine D.least a hga R.dvd ⟨hga', fun v _ y ↦ ?_⟩
    by_cases hy : (g : ℤ) ∣ y
    · simp [maskedRow, hy, dvd_add hy hga']
    · have hy' : ¬ (a : ℤ) ∣ y := fun h ↦ hy (hga'.trans h)
      have he := excess_period a hga R v y hy'
      simpa [maskedRow, hy, private_add hy hga'] using he
  have only_zero (r : ℕ) (hr : (r : ℤ) ∈ unionRises X Y) : r = 0 := by
    have hr' : r < c := by have := (permanentRises_iff.mp hr).1.2; omega
    let R := read.placed r hr
    rcases D.first_full_period with hc | ⟨V, m, hmc, hmdvd, hV, hm, hc⟩
    · have hcr := hc.dvd (R.increment.period_through hc R.paired.cut_zero (by simp))
      by_contra hn
      exact (Nat.not_le_of_lt hr') (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hcr)
    · rcases two_le_mul_of_dvd hmdvd hmc with hdouble | hlong
      · have hmfit : (max 0 (V : ℤ)) + m ≤ c := by omega
        have multiples (s : ℕ) (hs : (s : ℤ) ∈ unionRises X Y) : m ∣ s := by
          let F := read.placed s hs
          exact hm.dvd (F.increment.period_through hm F.paired.cut_zero hmfit)
        rcases eq_zero_or_eq_of_doubled (by omega) (multiples r hr) with h | h
        · exact h
        have half : (m : ℤ) ∈ unionRises X Y := by simpa only [h] using hr
        obtain ⟨W, _, hW, hperiod, regime⟩ := D.doubled_test hdouble hm (by omega)
        obtain ⟨b, hb⟩ : ∃ b : ℕ, m = b + 1 := ⟨m - 1, by have := hm.pos; omega⟩
        subst hb
        obtain ⟨S₀, S₁⟩ := Classical.choice (read.doubled b hdouble multiples initial half)
        have hlabels := S₀.labels_agree S₁
          ((read.placed 0 initial).paired.first_motion_data hperiod hW regime)
          ((read.placed (b + 1) half).paired.first_motion_data hperiod hW regime) hH
        have hfirst (i : Fin (b + 1)) : i.val < c := i.isLt.trans_le (by rw [hdouble]; omega)
        have hsecond (i : Fin (b + 1)) : b + 1 + i.val < c := by
          rw [hdouble, two_mul]
          exact Nat.add_lt_add_left i.isLt (b + 1)
        have labels (i : Fin (b + 1)) :
            X ⟨i.val, hfirst i⟩ = X ⟨b + 1 + i.val, hsecond i⟩ ∧
            Y ⟨i.val, hfirst i⟩ = Y ⟨b + 1 + i.val, hsecond i⟩ := by
          by_cases hi : i = 0
          · subst i
            have e₀ := union_rise_labels D.pos (i := ⟨0, D.pos⟩) initial
            have e₁ := union_rise_labels D.pos (i := ⟨b + 1, by omega⟩) half
            exact ⟨e₀.1.trans e₁.1.symm, e₀.2.trans e₁.2.symm⟩
          · simpa only [zero_add] using hlabels i hi
        have hrepeat := doubled_repeats_with_excess_one hdouble hm.pos walk initial half
          multiples labels
        have hle := only_full (b + 1) (Int.natCast_dvd_natCast.mp hm.period.1) hrepeat
        omega
      · let : NeZero m := ⟨hm.pos.ne'⟩
        have hcr := R.increment.long_branch R.paired R.euler hm hc hlong hV
        by_contra hn
        exact (Nat.not_le_of_lt hr') (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hcr)
  have hset : unionRises X Y = {0} := by
    ext y
    constructor
    · intro hy
      have hy₀ := (permanentRises_iff.mp hy).1.1
      have he := Int.toNat_of_nonneg hy₀
      have hr := only_zero y.toNat (by simpa only [he] using hy)
      simp [show y = 0 by omega]
    · intro hy
      simpa only [mem_singleton.mp hy] using initial
  have hcount := walk.card_permanentRises
  change (unionRises X Y).card = _ at hcount
  rw [hset, card_singleton] at hcount
  have hex : periodPrefix (unionStep X Y) c = 1 := by have := walk.drift_pos; omega
  have hrefl : RepeatsWithExcessOne X Y c := by
    refine ⟨dvd_refl _, ?_, hex⟩
    intro i j e
    rw [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at e
    rw [Fin.ext e]
    exact ⟨rfl, rfl⟩
  exact ⟨hset, hex, excess_period c (Int.natCast_dvd_natCast.mp D.period.1) hrefl⟩

/-- For the repeated union of a physical connected word, the drift and the initial rise are
provided by the covered first prefix. The conclusion uses the same masks and projection. -/
theorem rise_of_covered_word [CharZero K] {Dg : SkewGluing.Diagram}
    (hDg : SkewGluing.IsConnectedSkew Dg) {X Y : Fin c → Bool} {H u : K⟦X⟧}
    (D : LeastAdmissibleWithin P g c) (hc : c ≤ SkewGluing.span Dg)
    (hX : ∀ j, SkewRestorationClock.Words.wordX Dg j.val = 0 → X j = true)
    (hY : ∀ j, SkewRestorationClock.Words.wordY Dg j.val = 1 → Y j = true)
    (hp : 0 < p) (hcp : c ∣ p) (hH : constantCoeff H = 1)
    (read : UnionReadouts P X Y H u g p B)
    (hu : ObeysUnion D.pos X Y H u) (hu₀ : constantCoeff u ≠ 0)
    (hall : OriginalHallReadout P H u)
    (original : ∀ i j : ℤ, P (i + p) (j + p) = P i j) :
    unionRises X Y = {0} ∧ periodPrefix (unionStep X Y) c = 1 ∧
      ∀ v y : ℤ, ¬ (c : ℤ) ∣ y → P (y + c) (y + c - v) = P y (y - v) := by
  obtain ⟨walk, _, hzero⟩ := permanent_rises_of_covered_word hDg D.pos hc X Y hX hY
  exact unique_rise_and_private_period D hp hcp hH walk
    (permanentRises_iff.mpr ⟨⟨le_rfl, walk.period_pos⟩, hzero⟩) read hu hu₀ hall original

/-- Relate the least admissible divisor on a signed-depth strip to the bilateral entries
used by the placed equations. -/
theorem least_admissible_of_strip {d : ℕ} {A : PeriodPromotion.Strip K} (hc : 0 < c)
    (D : PeriodPromotion.LeastAdmissible p g d A c) :
    LeastAdmissibleWithin (PeriodPromotion.matrixEntry p A) g c := by
  have hp (v y : ℤ) : PeriodPromotion.matrixEntry p A y (y - v) =
      PeriodPromotion.depthEntry p A v y := by
    unfold PeriodPromotion.matrixEntry
    rw [sub_sub_cancel]
  refine ⟨hc, ⟨Int.natCast_dvd_natCast.mpr D.admissible.1, ?_⟩, ?_⟩
  · intro v hv y
    dsimp only [maskedRow]
    by_cases hy : (g : ℤ) ∣ y
    · simp [hy, dvd_add hy (Int.natCast_dvd_natCast.mpr D.admissible.1)]
    · simp only [ite_eq_right hy, ite_eq_right (private_add hy
        (Int.natCast_dvd_natCast.mpr D.admissible.1)), hp]
      exact D.admissible.2.2 v hv y hy
  · intro a hga hac hperiod
    refine D.least a ⟨hga, hac.trans D.admissible.2.1, fun v hv y hy ↦ ?_⟩
    have e := hperiod.2 v hv y
    simpa only [maskedRow, ite_eq_right hy, ite_eq_right (private_add hy hperiod.1), hp] using e

/-- The all-depth output on bilateral entries is exactly the private period needed by
the promotion loop, with the row grid and period both set to the promoted divisor. -/
theorem private_period_of_entries {A : PeriodPromotion.Strip K}
    (h : ∀ v y : ℤ, ¬ (c : ℤ) ∣ y →
      PeriodPromotion.matrixEntry p A (y + c) (y + c - v) =
        PeriodPromotion.matrixEntry p A y (y - v)) :
    PeriodPromotion.PrivatePeriod p c c A := by
  intro v y hy
  simpa only [PeriodPromotion.matrixEntry, sub_sub_cancel] using h v y hy

/-- The original log readout follows from actual neutral readings on arbitrarily large
finite cuts. Only the chosen finite cut is used for a particular entry. -/
theorem original_hall_of_finite_readings
    {P : Entries LambdaField} {u : LambdaField⟦X⟧}
    (cuts : ∀ N : ℕ, ∃ M ≥ N, ∃ F : NeutralContinuation.Reading M jtSeries,
      F.signal = u ∧ ∀ i j : Fin (M + 1), F.projection i j = P (i.val : ℤ) j.val) :
    OriginalHallReadout P jtSeries u := by
  intro i j hi hj N
  obtain ⟨M, hM, F, hu, hP⟩ := cuts (max N (max i j))
  let ii : Fin (M + 1) := ⟨i, by omega⟩
  let jj : Fin (M + 1) := ⟨j, by omega⟩
  obtain ⟨D, hD⟩ := NeutralContinuation.exists_full_hall_variation jj
    (fun e ↦ hj.ne' (congrArg Fin.val e))
  refine ⟨D, fun n hn ↦ hD n (by omega), ?_⟩
  have he := NeutralContinuation.neutral_log_derivative D F.padded F.mask hD i (by omega)
  change coeff i (F.signal⁻¹ * serD D F.signal) = _ at he
  rw [← hu, he]
  simp only [map_add, map_neg, coeff_C_of_ne_zero hi.ne', add_zero,
    NeutralContinuation.neutralResponse]
  change -(coeff ii.val (ofVec M
    (projOpOf F.inverse jtSeries F.signal *ᵥ coeffVec M (X ^ (jj.val))))) = _
  rw [coeff_ofVec_fin, coeffVec_X_pow, Matrix.mulVec_single_one]
  exact congrArg Neg.neg (hP ii jj)

/-- A finite Euler combination and the actual placed Hall log derivatives produce the
weighted coefficient identity for the long branch. The finite range of directions is
allowed to depend on the coefficient being read. -/
theorem placed_log_euler_of_hall {H G : K⟦X⟧} (D : ℕ → Derivation ℤ K K)
    (placed : ∀ k j : ℕ, 0 < k → k < c → 0 < j →
      coeff k (G⁻¹ * serD (D j) G) = discrepancy P Q k j)
    (scaling : ∀ k, 0 < k → k < c → ∃ J : ℕ,
      NeutralContinuation.Through k (X * PowerSeries.derivative G)
        (∑ j ∈ range J, PowerSeries.C (coeff j (logSlope H)) * serD (D (j + 1)) G)) :
    PlacedLogEuler P Q c H G := by
  intro k hk hkc
  obtain ⟨J, hJ⟩ := scaling k hk hkc
  refine ⟨J, ?_⟩
  have h := ((NeutralContinuation.Through.refl G⁻¹).mul hJ) k le_rfl
  rw [show G⁻¹ * (X * PowerSeries.derivative G) = X * logSlope G by unfold logSlope; ring,
    show k = k - 1 + 1 by omega, coeff_succ_X_mul] at h
  rw [show k - 1 + 1 = k by omega, mul_sum, map_sum] at h
  rw [h]
  apply sum_congr rfl
  intro j _
  rw [mul_left_comm G⁻¹, coeff_C_mul, placed k (j + 1) hk hkc (Nat.succ_pos j)]

private theorem ordered_seats_le {a : ℕ} (C I : Finset (Fin a)) (hcard : I.card = C.card)
    (hprefix : ∀ y : Fin a, (I.filter (· ≤ y)).card ≤ (C.filter (· ≤ y)).card) :
    ∀ j : Fin C.card, C.orderEmbOfFin rfl j ≤ I.orderEmbOfFin hcard j := by
  classical
  have unroll (S : Finset (Fin a)) (hS : S.card = C.card) (y : Fin a) :
      (S.filter (· ≤ y)).card =
        ((univ : Finset (Fin C.card)).filter (fun i ↦ S.orderEmbOfFin hS i ≤ y)).card := by
    let e := (S.orderEmbOfFin hS).toEmbedding
    have he : univ.map e = S := map_orderEmbOfFin_univ S hS
    have hf := filter_map (s := (univ : Finset (Fin C.card))) (f := e) (p := (· ≤ y))
    rw [he] at hf
    rw [hf, card_map]
    rfl
  intro j
  by_contra! h
  have hf := hprefix (I.orderEmbOfFin hcard j)
  rw [unroll I hcard, unroll C rfl] at hf
  have hI : ((univ : Finset (Fin C.card)).filter
      (fun i ↦ I.orderEmbOfFin hcard i ≤ I.orderEmbOfFin hcard j)) = Iic j := by
    ext i
    simp
  have hC : ((univ : Finset (Fin C.card)).filter
      (fun i ↦ C.orderEmbOfFin rfl i ≤ I.orderEmbOfFin hcard j)) ⊆ Iio j := by
    intro i hi
    exact mem_Iio.mpr ((C.orderEmbOfFin rfl).lt_iff_lt.mp ((mem_filter.mp hi).2.trans_lt h))
  rw [hI, Fin.card_Iic] at hf
  have he := card_le_card hC
  rw [Fin.card_Iio] at he
  omega

/-- The two suppressed seat sets have the weak-prefix inequality and the same total size. -/
private theorem suppressed_prefix_counts {a : ℕ} {X Y : Fin c → Bool}
    (ha : 0 < a) (hac : a ≤ c) (R : RepeatsWithExcessOne X Y a)
    (zeroRise : (0 : ℤ) ∈ unionRises X Y) :
    let C : Finset (Fin a) := univ.filter fun i ↦ i.val ≠ 0 ∧ Y ⟨i.val, i.isLt.trans_le hac⟩
    let I : Finset (Fin a) := univ.filter fun i ↦ X ⟨i.val, i.isLt.trans_le hac⟩ = false
    I.card = C.card ∧ ∀ y : Fin a, (I.filter (· ≤ y)).card ≤ (C.filter (· ≤ y)).card := by
  classical
  intro C I
  let o : Fin a := ⟨0, ha⟩
  let f := unionStep X Y
  let pref (n : ℕ) : Finset (Fin a) := univ.filter fun i ↦ i.val < n
  have hc := ha.trans_le hac
  have hzero := (permanentRises_iff.mp zeroRise).2
  have hy0 := (union_rise_labels hc (i := ⟨0, hc⟩) zeroRise).2
  have hstep (i : Fin a) : f i.val =
      (if i ∈ C then (1 : ℤ) else 0) - (if i ∈ I then (1 : ℤ) else 0) +
        (if i = o then (1 : ℤ) else 0) := by
    simp only [f, unionStep, dite_eq_left (i.isLt.trans_le hac), C, I, mem_filter, mem_univ,
      true_and]
    by_cases h : i = o
    · subst i
      change (if X ⟨0, hc⟩ then (1 : ℤ) else 0) + (if Y ⟨0, hc⟩ then 1 else 0) - 1 = _
      cases X ⟨0, hc⟩ <;> simp [hy0, o]
    · have hne : i.val ≠ 0 := fun e ↦ h (Fin.ext e)
      cases X ⟨i.val, i.isLt.trans_le hac⟩ <;>
        cases Y ⟨i.val, i.isLt.trans_le hac⟩ <;> simp [h, hne]
  have count (n : ℕ) (hn : n ≤ a) (hn₀ : 0 < n) :
      periodPrefix f n = ((C.filter (fun i ↦ i.val < n)).card : ℤ) -
        ((I.filter (fun i ↦ i.val < n)).card : ℤ) + 1 := by
    have sum_pref : ∑ i ∈ pref n, f i.val = periodPrefix f n := by
      let e : Fin a ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
      have he : (pref n).map e = range n := by
        ext j
        simp only [mem_map, mem_range, pref, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨i, hi, rfl⟩
          exact hi
        · intro hj
          exact ⟨⟨j, hj.trans_le hn⟩, hj, rfl⟩
      rw [periodPrefix, ← he, sum_map]
      rfl
    have ind (S : Finset (Fin a)) : ∑ i ∈ pref n, (if i ∈ S then (1 : ℤ) else 0) =
        ((S.filter fun i ↦ i.val < n).card : ℤ) := by
      rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one]
      congr 2
      ext i
      simp [pref, and_comm]
    have start_count : ∑ i ∈ pref n, (if i = o then (1 : ℤ) else 0) = 1 := by
      have ho : o ∈ pref n := by simp [o, pref, hn₀]
      simp [sum_ite_eq', ho]
    rw [← sum_pref, sum_congr rfl (fun i _ ↦ hstep i), sum_add_distrib, sum_sub_distrib,
      ind C, ind I, start_count]
  have hfull := count a le_rfl ha
  change periodPrefix (unionStep X Y) a = _ at hfull
  rw [R.excess, filter_true_of_mem (fun i _ ↦ i.isLt),
    filter_true_of_mem (fun i _ ↦ i.isLt)] at hfull
  refine ⟨by omega, ?_⟩
  intro y
  have hn : y.val + 1 ≤ a := y.isLt
  have hpos : 0 < periodPrefix f (y.val + 1) := by
    by_cases hlt : y.val + 1 < c
    · have he := hzero.2.2 (y.val + 1 : ℕ) (by omega)
      have hcZ : 0 < (c : ℤ) := by omega
      simp only [periodicHeight, Int.zero_ediv, zero_mul, Int.zero_emod, Int.toNat_zero,
        periodPrefix, range_zero, sum_empty, zero_add,
        Int.ediv_eq_zero_of_lt (by omega : (0 : ℤ) ≤ (↑(y.val + 1 : ℕ) : ℤ))
          (show (↑(y.val + 1 : ℕ) : ℤ) < c by omega),
        Int.emod_eq_of_lt (by omega : (0 : ℤ) ≤ (↑(y.val + 1 : ℕ) : ℤ))
          (show (↑(y.val + 1 : ℕ) : ℤ) < c by omega), Int.toNat_natCast] at he
      exact he
    · have hEq : y.val + 1 = a := by omega
      rw [hEq]
      change 0 < periodPrefix (unionStep X Y) a
      rw [R.excess]
      decide
  have he := count (y.val + 1) hn (Nat.succ_pos _)
  have hs (S : Finset (Fin a)) : S.filter (fun i ↦ i.val < y.val + 1) = S.filter (· ≤ y) := by
    ext i
    simp only [mem_filter]
    change (i ∈ S ∧ i.val < y.val + 1) ↔ (i ∈ S ∧ i.val ≤ y.val)
    rw [Nat.lt_succ_iff]
  rw [hs C, hs I] at he
  omega

/-- The weak inverse at an excess-one repeat exists for the universal Jacobi--Trudi heat.
The first-period prefix orders the input columns before their paired test rows.
The constant phase block is therefore a nonzero Jacobi--Trudi minor. -/
theorem suppressed_weak_square_jt {a : ℕ} {X Y : Fin c → Bool}
    (hc : 0 < c) (R : RepeatsWithExcessOne X Y a) (zeroRise : (0 : ℤ) ∈ unionRises X Y) :
    Nonempty (SuppressedWeakSquare X Y a jtSeries) := by
  classical
  let C : Finset (Fin a) := univ.filter fun i ↦ i.val ≠ 0 ∧
    Y ⟨i.val, i.isLt.trans_le (Nat.le_of_dvd hc R.dvd)⟩
  let I : Finset (Fin a) := univ.filter fun i ↦
    X ⟨i.val, i.isLt.trans_le (Nat.le_of_dvd hc R.dvd)⟩ = false
  have ha := Nat.pos_of_dvd_of_pos R.dvd hc
  have hac := Nat.le_of_dvd hc R.dvd
  obtain ⟨hcard, hprefix⟩ := suppressed_prefix_counts ha hac R zeroRise
  change I.card = C.card at hcard
  have hpre : ∀ y : Fin a, (I.filter (· ≤ y)).card ≤ (C.filter (· ≤ y)).card := hprefix
  let row (j : Fin C.card) := I.orderEmbOfFin hcard j.rev
  let col (j : Fin C.card) := C.orderEmbOfFin rfl j.rev
  have hrev : StrictAnti (Fin.rev (n := C.card)) := fun _ _ h ↦ Fin.rev_lt_rev.mpr h
  have hrow : StrictAnti row := (I.orderEmbOfFin hcard).strictMono.comp_strictAnti hrev
  have hcol : StrictAnti col := (C.orderEmbOfFin rfl).strictMono.comp_strictAnti hrev
  have hrimage : univ.image row = I := by
    rw [show row = (I.orderEmbOfFin hcard) ∘ Fin.revPerm by rfl, ← image_image,
      image_univ_equiv, image_orderEmbOfFin_univ]
  have hcimage : univ.image col = C := by
    rw [show col = (C.orderEmbOfFin rfl) ∘ Fin.revPerm by rfl, ← image_image,
      image_univ_equiv, image_orderEmbOfFin_univ]
  let e := selectEquiv row col hrow.injective hcol.injective
  let ξ (j : Fin C.card) : ℤ := (row j).val
  let ζ (j : Fin C.card) : ℤ := (col j).val
  have hξ : StrictAnti ξ := fun i j h ↦ by
    change (↑(row j).val : ℤ) < (row i).val
    exact Int.ofNat_lt.mpr (hrow h)
  have hζ : StrictAnti ζ := fun i j h ↦ by
    change (↑(col j).val : ℤ) < (col i).val
    exact Int.ofNat_lt.mpr (hcol h)
  have hle (j : Fin C.card) : ζ j ≤ ξ j :=
    Int.ofNat_le.mpr (ordered_seats_le C I hcard hpre j.rev)
  have hdet : (squareOf (toeplitzBlock a) e).det ≠ 0 := by
    change (squareOf (toeplitzBlock a) (selectEquiv row col hrow.injective hcol.injective)).det ≠ 0
    rw [det_squareOf_selectEquiv]
    have hM : Matrix.of (fun i j ↦ toeplitzBlock a (row i) (col j)) =
        (SkewGluing.jtMatrix ξ ζ).map (algebraMap SkewGluing.Lambda LambdaField) := by
      ext i j
      simp only [toeplitzBlock, Matrix.of_apply, Matrix.map_apply, SkewGluing.jtMatrix,
        ← coeff_zero_eq_constantCoeff, coeff_phaseMat, Nat.zero_mul, zero_add]
      split_ifs with h
      · have he : (↑((row i).val - (col j).val : ℕ) : ℤ) = ξ i - ζ j := by
          dsimp only [ξ, ζ]
          omega
        simp only [jtSeries, coeff_mk, ← he]
      · rw [SkewGluing.hh_of_neg (by dsimp only [ξ, ζ]; omega), map_zero]
    rw [hM]
    change ((algebraMap SkewGluing.Lambda LambdaField).mapMatrix (SkewGluing.jtMatrix ξ ζ)).det ≠ 0
    rw [← RingHom.map_det]
    exact (map_ne_zero_iff _ (IsFractionRing.injective SkewGluing.Lambda LambdaField)).mpr
      (SkewGluing.det_jtMatrix_ne_zero hξ hζ hle)
  have hdet' : constantCoeff (squareOf (phaseMat a jtSeries) e).det ≠ 0 := by
    rw [RingHom.map_det]
    exact hdet
  let L := paddedInvR (phaseMat a jtSeries) e
  have hinv : IsPaddedInverse (phaseMat a jtSeries) L C I :=
    (congrArg₂ (IsPaddedInverse (phaseMat a jtSeries) L) hcimage hrimage).mp
      (isPaddedInverse_paddedInvR (phaseMat a jtSeries) e
        (PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hdet')))
  refine ⟨⟨ha, hac, L, C, I, hinv, ?_, ?_⟩⟩ <;> intro i <;> simp [C, I]

/-- For the universal heat the weak-square field of the join is produced by the masks.
Only the individual placed responses and their doubled cut restrictions are supplied. -/
def UnionReadouts.ofJt {P : Entries LambdaField} {X Y : Fin c → Bool}
    {u : LambdaField⟦X⟧} (hc : 0 < c) (zeroRise : (0 : ℤ) ∈ unionRises X Y)
    (placed : ∀ r : ℕ, (r : ℤ) ∈ unionRises X Y → PlacedRise P jtSeries u g c p B r)
    (doubled : ∀ b : ℕ, c = 2 * (b + 1) →
      (∀ s : ℕ, (s : ℤ) ∈ unionRises X Y → b + 1 ∣ s) →
      ∀ (h₀ : (0 : ℤ) ∈ unionRises X Y) (h₁ : (↑(b + 1 : ℕ) : ℤ) ∈ unionRises X Y),
        Nonempty (CutSector (placed 0 h₀).projection X Y 0 b jtSeries ×
          CutSector (placed (b + 1) h₁).projection X Y (b + 1) b jtSeries)) :
    UnionReadouts P X Y jtSeries u g p B where
  placed := placed
  doubled := doubled
  weak _ _ R := suppressed_weak_square_jt hc R zeroRise

end RiseJoin
end SkewRestorationTensor
