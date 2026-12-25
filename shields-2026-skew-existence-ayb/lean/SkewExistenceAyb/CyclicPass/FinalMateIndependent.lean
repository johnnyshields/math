/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CyclicPass.FinalMateFrequency
import SkewExistenceAyb.CyclicPass.FinalMinimumAssembly

/-!
# Locating a positive terminal-weight minimum on the true lag row

At positive cost `u` in `eq:terminal-weight`, the earlier-period lcm places the
small endpoint beyond the current grade. In the stationary-mate case, the
physical missing-arc bound and the visible pivot locate the larger carrier's
output exactly at the true lag. The remaining test is on that actual row.
-/

namespace SkewExistenceAyb.CyclicPass

open Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Coefficient
  SkewExistenceAyb.Layers SkewExistenceAyb.Shifted
open PowerSeries (coeff)

/-- The missing-literal-zero residual is impossible at an actual terminal-weight minimum
with the strict earlier-period growth bound. -/
theorem final_independent_zero_fit {X W : ℕ → ℕ → HField} {N p n u r : ℕ}
    (skX : ∀ a b, X a b = -X b a) (pN : p ∣ N)
    (periodP : ∀ z a, W z (a + p) = W z a)
    (minimum : MinWeight (carrierList X N) W n p) (hu : u < n)
    (growth : n - u < periodLCM (fun z => listPeriod (W z)) (n - u))
    (fit : r + u ≤ N) (roff : ¬ p ∣ r) (soff : ¬ p ∣ r + u)
    (active : carrierList X N u r ≠ 0) :
    r + n < N := by
  let L := periodLCM (fun z => listPeriod (W z)) (n - u)
  have Lp : L ∣ p := actual_periodLCM_dvd W _ p (fun z _ => periodP z)
  obtain ⟨hr, hu'⟩ := carrier_two_axes skX pN Lp minimum rfl hu.le fit roff soff active
  have hq : L ∣ N - u - r := Nat.dvd_sub (Nat.dvd_sub (Lp.trans pN) hu') hr
  have hq0 : 0 < N - u - r := by
    have ne : r + u ≠ N := fun h => soff (h ▸ pN)
    omega
  have hqL := Nat.le_of_dvd hq0 hq
  change n - u < L at growth
  omega

/-- A real visible pivot and the strict support give the lag floor at the full earlier lcm.
If the pivot row starts below `p`, its visible pivot must be diagonal in unreflected
coordinates. Only the age-zero minimum at that actual diagonal is needed. -/
theorem final_independent_lag_floor {X W : ℕ → ℕ → HField} {N p n D : ℕ}
    (hp : 0 < p) (pN : p ∣ N) (periodP : ∀ z a, W z (a + p) = W z a)
    (strict : ∀ a b, a + b < N → X a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (minimum : MinWeight (carrierList X N) W n p)
    (D0 : 0 < D) (pivot : ∃ a, D + a ≤ N ∧ X D a ≠ 0) :
    periodLCM (fun z => listPeriod (W z)) n ≤ D := by
  let L := periodLCM (fun z => listPeriod (W z)) n
  have Lp : L ∣ p := actual_periodLCM_dvd W n p (fun z _ => periodP z)
  by_cases hD : p ≤ D
  · exact (Nat.le_of_dvd hp Lp).trans hD
  · obtain ⟨a, fit, nonzero⟩ := pivot
    have Doff : ¬ p ∣ D := Nat.not_dvd_of_pos_of_lt D0 (by omega)
    have eq : D + a = N := by
      by_contra h
      exact Doff ((strict D a (lt_of_le_of_ne fit h) nonzero).1)
    have aoff : ¬ p ∣ a := by
      intro da
      have h := Nat.dvd_sub pN da
      rw [show N - a = D by omega] at h
      exact Doff h
    have xa : carrierList X N 0 a ≠ 0 := by
      simpa [carrierList, show N - a = D by omega] using nonzero
    have La : L ∣ a := by
      simpa using actual_periodLCM_dvd W n a
        (by simpa using minimum 0 a (Nat.zero_le n) xa aoff (by simpa using aoff))
    have LD := Nat.dvd_sub (Lp.trans pN) La
    rw [show N - a = D by omega] at LD
    exact Nat.le_of_dvd D0 LD

/-- At a stationary-mate obstruction, the current period divides the *true row* `N-r`.
The missing arc forces that row below `Lₙ + K`, where `K` is the current period.
Since both `Lₙ` and the row are multiples of `K`, the actual visible pivot floor and
substituted lag turn this strict inequality into `N-r = D = Lₙ`. -/
theorem final_independent_stationary_lag {X W : ℕ → ℕ → HField} {N p n u r D b : ℕ}
    (hp : 0 < p) (pN : p ∣ N)
    (skX : ∀ a b, X a b = -X b a)
    (strict : ∀ a c, a + c < N → X a c ≠ 0 → p ∣ a ∧ p ∣ c)
    (periodP : ∀ z a, W z (a + p) = W z a)
    (minimum : MinWeight (carrierList X N) W n p) (hu0 : 0 < u) (hu : u < n)
    (earlyGrowth : n - u < periodLCM (fun z => listPeriod (W z)) (n - u))
    (fullGrowth : n < periodLCM (fun z => listPeriod (W z)) n)
    (fit : r + u ≤ N) (roff : ¬ p ∣ r) (soff : ¬ p ∣ r + u)
    (active : carrierList X N u r ≠ 0)
    (mate : ∀ a, W (n - u) (a + (N - r)) = W (n - u) a)
    (positive : PositiveBox X W N p n u)
    (move : W (n - u) (b + u) ≠ W (n - u) b)
    (D0 : 0 < D) (pivot : ∃ a, D + a ≤ N ∧ X D a ≠ 0)
    (low : ∀ i < D, ∀ a, X i a = 0) :
    D = periodLCM (fun z => listPeriod (W z)) n ∧
      N - r = D ∧
      D - n + 1 + Nat.gcd (listPeriod (W (n - u))) u < listPeriod (W (n - u)) := by
  let K := listPeriod (W (n - u))
  let L := periodLCM (fun z => listPeriod (W z)) n
  have f := final_independent_zero_fit skX pN periodP minimum hu earlyGrowth fit roff soff active
  obtain ⟨_, _, _, _, arc⟩ :=
    final_frequency_minimum_arc_bound hp pN hu skX strict periodP minimum f.le roff soff
      active mate positive move
  have KL : K ∣ L := period_dvd_periodLCM _ (by omega : n - u < n)
  have Ki : K ∣ N - r := listPeriod_dvd _ mate
  have LD : L ≤ D := final_independent_lag_floor hp pN periodP strict minimum D0 pivot
  have Di : D ≤ N - r := by
    by_contra h
    exact active (low _ (by omega) _)
  have idiv : K ∣ N - r - L := Nat.dvd_sub Ki KL
  have small : N - r - L < K := by
    change n < L at fullGrowth
    change N - n - r + 1 + Nat.gcd K u < K at arc
    omega
  have same : N - r = L := by
    by_contra ne
    exact (Nat.not_dvd_of_pos_of_lt (by omega) small) idiv
  exact ⟨by omega, by omega, by omega⟩

/-- In the same actual array, every positive transverse coefficient of the lag row
through half the selected weight vanishes whenever the two exponents are private.
This uses the earlier-grade growth at `n-t`, not a full-grid owner. -/
theorem final_independent_lag_transverse_early {X W : ℕ → ℕ → HField}
    {N p n D t : ℕ}
    (skX : ∀ a b, X a b = -X b a) (pN : p ∣ N)
    (periodP : ∀ z a, W z (a + p) = W z a)
    (minimum : MinWeight (carrierList X N) W n p)
    (growth : n - t < periodLCM (fun z => listPeriod (W z)) (n - t))
    (t0 : 0 < t) (ht : 2 * t ≤ n) (tD : t ≤ D) (DN : D ≤ N)
    (privateRow : ¬ p ∣ D) (privateCol : ¬ p ∣ N - D + t) :
    X D (N - D + t) = 0 := by
  by_contra h
  have rowOff : ¬ p ∣ N - D := by
    intro d
    have dd := Nat.dvd_sub pN d
    rw [Nat.sub_sub_self DN] at dd
    exact privateRow dd
  have act : carrierList X N t (N - D) ≠ 0 := by
    simpa [carrierList, Nat.sub_sub_self DN] using h
  have Lp := actual_periodLCM_dvd W (n - t) p (fun z _ => periodP z)
  have axes := carrier_two_axes skX pN Lp minimum rfl (by omega) (by omega)
    rowOff privateCol act
  have hle := Nat.le_of_dvd t0 axes.2
  omega

/-- A missing-arc mover in the real substituted carrier is necessarily a nonzero
transverse coefficient of the true lag row. In particular, the lag-row support alone
would suffice to settle this branch; it need not give any unfitted cycle comparison. -/
theorem final_independent_actual_lag_transverse {F G : Diagram} {N p n u r D b : ℕ}
    (h : Coequal F G N) (φ : PowerSeries HField) (W : ℕ → ℕ → HField)
    (hp : 0 < p) (pN : p ∣ N)
    (strict : ∀ a c, a + c < N → substXY φ (ent h.xM) a c ≠ 0 → p ∣ a ∧ p ∣ c)
    (periodP : ∀ z a, W z (a + p) = W z a)
    (minimum : MinWeight (carrierList (substXY φ (ent h.xM)) N) W n p)
    (hu0 : 0 < u) (hu : u < n)
    (earlyGrowth : n - u < periodLCM (fun z => listPeriod (W z)) (n - u))
    (fullGrowth : n < periodLCM (fun z => listPeriod (W z)) n)
    (fit : r + u ≤ N) (roff : ¬ p ∣ r) (soff : ¬ p ∣ r + u)
    (active : carrierList (substXY φ (ent h.xM)) N u r ≠ 0)
    (mate : ∀ a, W (n - u) (a + (N - r)) = W (n - u) a)
    (positive : PositiveBox (substXY φ (ent h.xM)) W N p n u)
    (move : W (n - u) (b + u) ≠ W (n - u) b)
    (D0 : 0 < D) (DN : D ≤ N) (low : ∀ i < D, uA h.left i = uA h.right i)
    (pivot : ∃ a, D + a ≤ N ∧ substXY φ (ent h.xM) D a ≠ 0) :
    D = periodLCM (fun z => listPeriod (W z)) n ∧ N - r = D ∧ 2 * D ≤ p ∧
      substXY φ (ent h.xM) D (N - D) ≠ 0 ∧
      substXY φ (ent h.xM) D (N - D + u) ≠ 0 := by
  obtain ⟨eqL, row, _⟩ := final_independent_stationary_lag hp pN
    (substXY_skew φ (ent h.xM) h.ent_skew) strict periodP minimum hu0 hu earlyGrowth
    fullGrowth fit roff soff active mate positive move D0 pivot
    (final_minimum_substituted_lag_rows h φ D0 DN low)
  have Doff : ¬ p ∣ D := by
    intro d
    apply roff
    simpa [show N - D = r by omega] using Nat.dvd_sub pN d
  have Dp : D ∣ p := eqL ▸ actual_periodLCM_dvd W n p (fun z _ => periodP z)
  have two : 2 * D ≤ p := by
    obtain ⟨k, hk⟩ := Dp
    have k2 : 2 ≤ k := by
      by_contra hlt
      interval_cases k
      · simp at hk
        omega
      · simp at hk
        exact Doff (hk ▸ dvd_refl D)
    simpa [Nat.mul_comm 2 D, hk] using Nat.mul_le_mul_left D k2
  obtain ⟨a, ha, act⟩ := pivot
  have aEq : a = N - D := by
    by_contra hne
    exact Doff ((strict D a (by omega) act).1)
  refine ⟨eqL, row, two, aEq ▸ act, ?_⟩
  simpa [carrierList, row, show N - D = r by omega] using active

/-- On a physical lag row a common tangent substitution acts only in the other
coordinate. In particular the outstanding transverse test is one finite raw-row sum,
not an equality at a missing opposite-cycle residue. -/
theorem final_independent_subst_lag_row {F G : Diagram} {N D j : ℕ}
    (h : Coequal F G N) (φ : PowerSeries HField)
    (φ0 : PowerSeries.constantCoeff φ = 0) (φ1 : coeff 1 φ = 1)
    (D0 : 0 < D) (DN : D ≤ N) (jN : j ≤ N)
    (low : ∀ i < D, uA h.left i = uA h.right i) :
    substXY φ (ent h.xM) D j =
      ∑ a ∈ range (j + 1), powC φ j a * ent h.xM D a := by
  unfold substXY
  rw [sum_eq_single D]
  · simp [powC_self φ0 φ1]
  · intro b hb bD
    have bd : b < D := by
      have := mem_range.mp hb
      omega
    exact sum_eq_zero fun a ha => by
      rw [rows_below_lag h D0 low bd (by omega) a (by
        have := mem_range.mp ha
        omega), mul_zero]
  · simp

/-- The first visible raw pivot of the true lag survives the triangular normalization.
Thus pivot existence in the localization lemma is supplied by the manuscript's
actual visible-pivot statement, not by a post-grid owner. -/
theorem final_independent_visible_pivot {F G : Diagram} {N D a : ℕ}
    (h : Coequal F G N) (φ : PowerSeries HField)
    (φ0 : PowerSeries.constantCoeff φ = 0) (φ1 : coeff 1 φ = 1)
    (D0 : 0 < D) (low : ∀ i < D, uA h.left i = uA h.right i)
    (fit : D + a ≤ N)
    (raw : ent h.xM D a ≠ 0) (before : ∀ b < a, ent h.xM D b = 0) :
    ∃ b, D + b ≤ N ∧ substXY φ (ent h.xM) D b ≠ 0 := by
  refine ⟨a, fit, ?_⟩
  rw [final_independent_subst_lag_row h φ φ0 φ1 D0 (by omega) (by omega) low,
    sum_eq_single a]
  · simpa [powC_self φ0 φ1] using raw
  · intro b hb bne
    rw [before b (by have := mem_range.mp hb; omega), mul_zero]
  · simp

end SkewExistenceAyb.CyclicPass
