/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CyclicPass.FinalMateOverrun
import SkewExistenceAyb.Periods.Increments

/-!
# Frequency support in the short current-period window

The full-period sum of a cyclic increment is zero.  Thus a nonzero current cost increment
cannot be supported on a single missing residue, regardless of the earlier-period lcm.
-/

namespace SkewExistenceAyb.CyclicPass

open Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.Coefficient SkewExistenceAyb.Layers SkewExistenceAyb.Shifted

/-- On every finite additive orbit, one moving increment forces a second distinct moving
increment in the **same** cost-shift orbit. -/
theorem final_frequency_orbit_second {G K : Type*} [AddCommGroup G] [Finite G]
    [AddCommGroup K] (B : G → K) (a x : G) (move : B (x + a) ≠ B x) :
    ∃ t, t < addOrderOf a ∧ t • a ≠ 0 ∧
      B (x + t • a + a) ≠ B (x + t • a) := by
  by_contra h
  apply move
  apply increment_eq_zero_of_others
  intro t ht ht0
  by_contra hne
  exact h ⟨t, ht, ht0, hne⟩

/-- Evaluating the cyclic realization of a periodic list reads exactly its original value. -/
theorem final_frequency_cyclic_read {K : Type*} [Field K] {f : ℕ → K} {M : ℕ}
    (period : ∀ a, f (a + M) = f a) (a : ℕ) :
    f ((a : ZMod M).val) = f a := by
  have e := periodic_mul period (a / M) (a % M)
  have split : a % M + a / M * M = a := by
    simpa [Nat.mul_comm] using Nat.mod_add_div a M
  rw [split] at e
  simpa [ZMod.val_natCast] using e.symm

/-- Two distinct moving representatives can be chosen in the same cost-shift orbit, rather
than merely somewhere in the full cycle. -/
theorem final_frequency_two_in_orbit {K : Type*} [Field K] {f : ℕ → K} {M s v : ℕ}
    (hM : 0 < M) (period : ∀ a, f (a + M) = f a)
    (move : f (v + s) ≠ f v) :
    ∃ t w, t < addOrderOf (s : ZMod M) ∧ (t : ZMod M) * s ≠ 0 ∧
      w = (v + t * s) % M ∧ w < M ∧ w ≠ v ∧ f (w + s) ≠ f w := by
  have : NeZero M := ⟨hM.ne'⟩
  let B : ZMod M → K := fun x => f x.val
  have read : ∀ a : ℕ, B (a : ZMod M) = f a := fun a => final_frequency_cyclic_read period a
  have bmove : B ((v : ZMod M) + s) ≠ B v := by
    rw [← Nat.cast_add, read, read]
    exact move
  obtain ⟨t, ht, htnz, hm⟩ := final_frequency_orbit_second B (s : ZMod M) (v : ZMod M) bmove
  let w := (v + t * s) % M
  have eq : (w : ZMod M) = (v : ZMod M) + t • (s : ZMod M) := by
    simp [w, nsmul_eq_mul, Nat.cast_add, Nat.cast_mul]
  have wne : w ≠ v := by
    intro h
    have eq' : (v : ZMod M) = (v : ZMod M) + t • (s : ZMod M) := by simpa [h] using eq
    have hzero : t • (s : ZMod M) = 0 := by
      apply add_left_cancel (a := (v : ZMod M))
      simpa using eq'.symm
    exact htnz hzero
  have wm : f (w + s) ≠ f w := by
    rw [← eq] at hm
    rw [← Nat.cast_add, read, read] at hm
    exact hm
  refine ⟨t, w, ht, ?_, rfl, Nat.mod_lt _ hM, wne, wm⟩
  simpa [nsmul_eq_mul] using htnz

/-- A nonzero increment of a periodic list has at least two distinct moving residues in
its actual cycle.  The second residue is obtained by the exact full-cycle sum. -/
theorem final_frequency_two_moving {K : Type*} [Field K] {f : ℕ → K} {M s v : ℕ}
    (period : ∀ a, f (a + M) = f a) (vM : v < M) (move : f (v + s) ≠ f v) :
    ∃ w, w < M ∧ w ≠ v ∧ f (w + s) ≠ f w := by
  by_contra h
  have zero : ∀ w < M, w ≠ v → f (w + s) - f w = 0 := by
    intro w hw hne
    by_contra hn
    apply h
    exact ⟨w, hw, hne, sub_ne_zero.mp hn⟩
  have total : ∑ a ∈ range M, (f (a + s) - f a) = 0 := by
    rw [sum_sub_distrib, periodic_range_sum_shift f M period s, sub_self]
  have single : (∑ a ∈ range M, (f (a + s) - f a)) = f (v + s) - f v := by
    apply sum_eq_single v
    · intro w hw hne
      exact zero w (mem_range.mp hw) hne
    · intro hv
      exact (hv (mem_range.mpr vM)).elim
  rw [single] at total
  exact move (sub_eq_zero.mp total)

/-- Under the actual positive-box payment, the second moving current-period residue is also
unfitted.  This is a support constraint, not a claimed raw-array value at a missing point. -/
theorem final_frequency_two_unfitted {X W : ℕ → ℕ → HField} {N p n u r b : ℕ}
    (hp : 0 < p) (pN : p ∣ N) (hu : u < n)
    (strict : ∀ a b, a + b < N → X a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (periodP : ∀ a, W (n - u) (a + p) = W (n - u) a)
    (fitR : r ≤ N) (roff : ¬ p ∣ r) (active : carrierList X N u r ≠ 0)
    (mate : ∀ a, W (n - u) (a + (N - r)) = W (n - u) a)
    (positive : PositiveBox X W N p n u)
    (move : W (n - u) (b + u) ≠ W (n - u) b) :
    ∃ v w, v < listPeriod (W (n - u)) ∧ w < listPeriod (W (n - u)) ∧ v ≠ w ∧
      W (n - u) (v + u) ≠ W (n - u) v ∧
      W (n - u) (w + u) ≠ W (n - u) w ∧ N < r + v + n ∧ N < r + w + n := by
  let M := listPeriod (W (n - u))
  have per : ∀ a, W (n - u) (a + M) = W (n - u) a := listPeriod_periodic _
  obtain ⟨v, vM, vm, vover⟩ :=
    final_stationary_missing_current_probe hp pN hu strict periodP fitR roff active mate positive move
  obtain ⟨w, wM, wv, wm⟩ := final_frequency_two_moving per vM vm
  have wover : N < r + w + n := by
    by_contra h
    exact wm (final_stationary_true_probe hp pN hu strict periodP fitR roff active mate positive
      w wM (by omega))
  exact ⟨v, w, vM, wM, wv.symm, vm, wm, vover, wover⟩

/-- Two distinct moving residues in the same cost orbit are both outside the true fitting
window.  No completed-list reflection is needed for this direct support constraint. -/
theorem final_frequency_direct_orbit_unfitted {X W : ℕ → ℕ → HField} {N p n u r b : ℕ}
    (hp : 0 < p) (pN : p ∣ N) (hu : u < n)
    (strict : ∀ a b, a + b < N → X a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (periodP : ∀ a, W (n - u) (a + p) = W (n - u) a)
    (fitR : r ≤ N) (roff : ¬ p ∣ r) (active : carrierList X N u r ≠ 0)
    (mate : ∀ a, W (n - u) (a + (N - r)) = W (n - u) a)
    (positive : PositiveBox X W N p n u)
    (move : W (n - u) (b + u) ≠ W (n - u) b) :
    ∃ v t w, v < listPeriod (W (n - u)) ∧ w < listPeriod (W (n - u)) ∧
      t < addOrderOf (u : ZMod (listPeriod (W (n - u)))) ∧
      (t : ZMod (listPeriod (W (n - u)))) * u ≠ 0 ∧
      w = (v + t * u) % listPeriod (W (n - u)) ∧ v ≠ w ∧
      W (n - u) (v + u) ≠ W (n - u) v ∧ W (n - u) (w + u) ≠ W (n - u) w ∧
      N < r + v + n ∧ N < r + w + n := by
  let K := listPeriod (W (n - u))
  have Kpos : 0 < K := listPeriod_pos (W (n - u)) hp periodP
  have per : ∀ a, W (n - u) (a + K) = W (n - u) a := listPeriod_periodic _
  obtain ⟨v, vK, vm, vover⟩ :=
    final_stationary_missing_current_probe hp pN hu strict periodP fitR roff active mate positive move
  obtain ⟨t, w, ht, htnz, eq, wK, hne, wm⟩ := final_frequency_two_in_orbit Kpos per vm
  have wover : N < r + w + n := by
    by_contra h
    exact wm (final_stationary_true_probe hp pN hu strict periodP fitR roff active mate positive
      w wK (by omega))
  exact ⟨v, t, w, vK, wK, ht, htnz, eq, hne.symm, vm, wm, vover, wover⟩

/-- A moving current residue and its true reflected residue are both unfitted. -/
theorem final_frequency_one_mover_double_unfitted {X W : ℕ → ℕ → HField}
    {N p n u r v : ℕ}
    (hp : 0 < p) (pN : p ∣ N) (wide : 4 * p ≤ N) (hn : 2 * n ≤ p)
    (hu : u < n) (strict : ∀ a b, a + b < N → X a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (periodP : ∀ a, W (n - u) (a + p) = W (n - u) a)
    (fitR : r ≤ N) (roff : ¬ p ∣ r) (active : carrierList X N u r ≠ 0)
    (mate : ∀ a, W (n - u) (a + (N - r)) = W (n - u) a)
    (refl : Reflect W N) (positive : PositiveBox X W N p n u)
    (vK : v < listPeriod (W (n - u)))
    (move : W (n - u) (v + u) ≠ W (n - u) v) :
    N < r + v + n ∧ N < r + ((N - n - v) % listPeriod (W (n - u))) + n := by
  let K := listPeriod (W (n - u))
  have Kpos : 0 < K := listPeriod_pos (W (n - u)) hp periodP
  have Kle : K ≤ p := Nat.le_of_dvd hp (listPeriod_dvd (W (n - u)) periodP)
  have per : ∀ a, W (n - u) (a + K) = W (n - u) a := listPeriod_periodic _
  constructor
  · by_contra h
    exact move (final_stationary_true_probe hp pN hu strict periodP fitR roff active mate positive
      v vK (by omega))
  · by_contra h
    change ¬ N < r + ((N - n - v) % K) + n at h
    have wlt : (N - n - v) % K < K := Nat.mod_lt _ Kpos
    have test := final_stationary_true_probe hp pN hu strict periodP fitR roff active mate positive
      ((N - n - v) % K) wlt (by omega)
    exact move (final_mate_reflected_residue_eq hu.le (by omega) per refl test)

/-- A current cost frequency has two distinct moving residues in the same cost-shift orbit,
and both of their direct and reflected representatives are physically unfitted. -/
theorem final_frequency_orbit_unfitted {X W : ℕ → ℕ → HField} {N p n u r b : ℕ}
    (hp : 0 < p) (pN : p ∣ N) (wide : 4 * p ≤ N) (hn : 2 * n ≤ p)
    (hu : u < n) (strict : ∀ a b, a + b < N → X a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (periodP : ∀ a, W (n - u) (a + p) = W (n - u) a)
    (fitR : r ≤ N) (roff : ¬ p ∣ r) (active : carrierList X N u r ≠ 0)
    (mate : ∀ a, W (n - u) (a + (N - r)) = W (n - u) a)
    (refl : Reflect W N) (positive : PositiveBox X W N p n u)
    (move : W (n - u) (b + u) ≠ W (n - u) b) :
    ∃ v t w, v < listPeriod (W (n - u)) ∧ w < listPeriod (W (n - u)) ∧
      t < addOrderOf (u : ZMod (listPeriod (W (n - u)))) ∧
      (t : ZMod (listPeriod (W (n - u)))) * u ≠ 0 ∧
      w = (v + t * u) % listPeriod (W (n - u)) ∧ v ≠ w ∧
      W (n - u) (v + u) ≠ W (n - u) v ∧ W (n - u) (w + u) ≠ W (n - u) w ∧
      N < r + v + n ∧ N < r + w + n ∧
      N < r + ((N - n - v) % listPeriod (W (n - u))) + n ∧
      N < r + ((N - n - w) % listPeriod (W (n - u))) + n := by
  let K := listPeriod (W (n - u))
  have Kpos : 0 < K := listPeriod_pos (W (n - u)) hp periodP
  have per : ∀ a, W (n - u) (a + K) = W (n - u) a := listPeriod_periodic _
  obtain ⟨v, vK, vm, _⟩ :=
    final_stationary_missing_current_probe hp pN hu strict periodP fitR roff active mate positive move
  obtain ⟨t, w, ht, htnz, eq, wK, hne, wm⟩ := final_frequency_two_in_orbit Kpos per vm
  have vout := final_frequency_one_mover_double_unfitted hp pN wide hn hu strict periodP fitR
    roff active mate refl positive vK vm
  have wout := final_frequency_one_mover_double_unfitted hp pN wide hn hu strict periodP fitR
    roff active mate refl positive wK wm
  exact ⟨v, t, w, vK, wK, ht, htnz, eq, hne.symm, vm, wm, vout.1, wout.1, vout.2, wout.2⟩

/-- Two distinct residues in a terminal arc of length at most `gcd(K,u)` cannot belong to
the same `u`-orbit. -/
theorem final_frequency_missing_arc_orbit_unique {K u I v w t : ℕ}
    (vK : v < K) (wK : w < K) (vout : I < v) (wout : I < w)
    (hne : v ≠ w) (orbit : w = (v + t * u) % K)
    (short : K ≤ I + 1 + Nat.gcd K u) : False := by
  let g := Nat.gcd K u
  have gdK : g ∣ K := Nat.gcd_dvd_left K u
  have gdu : g ∣ u := Nat.gcd_dvd_right K u
  have hmod : v ≡ w [MOD g] := by
    change v % g = w % g
    rw [orbit, Nat.mod_mod_of_dvd _ gdK]
    have hmul : g ∣ t * u := dvd_mul_of_dvd_right gdu t
    simp [Nat.add_mod, Nat.mod_eq_zero_of_dvd hmul]
  rcases lt_or_gt_of_ne hne with hvw | hwv
  · have div : g ∣ w - v := hmod.dvd'
    exact (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)) div
  · have div : g ∣ v - w := hmod.symm.dvd'
    exact (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)) div

/-- If the actual missing arc has at most `gcd(K,u)` residues, every cost orbit has at most
one missing site; the orbit-sum argument closes the stationary-mate obstruction. -/
theorem final_frequency_gcd_window_exit {X W : ℕ → ℕ → HField} {N p n u r b : ℕ}
    (hp : 0 < p) (pN : p ∣ N)
    (hu : u < n) (strict : ∀ a b, a + b < N → X a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (periodP : ∀ a, W (n - u) (a + p) = W (n - u) a)
    (fit : r + n ≤ N) (roff : ¬ p ∣ r) (active : carrierList X N u r ≠ 0)
    (mate : ∀ a, W (n - u) (a + (N - r)) = W (n - u) a)
    (positive : PositiveBox X W N p n u)
    (room : listPeriod (W (n - u)) ≤
      (N - n - r) + 1 + Nat.gcd (listPeriod (W (n - u))) u)
    (move : W (n - u) (b + u) ≠ W (n - u) b) : False := by
  obtain ⟨v, t, w, vK, wK, _, _, orbit, hne, _, _, vover, wover⟩ :=
    final_frequency_direct_orbit_unfitted hp pN hu strict periodP (by omega) roff active mate
      positive move
  exact final_frequency_missing_arc_orbit_unique vK wK (by omega) (by omega) hne orbit room

/-- At any positive-grade actual carrier with both endpoints off `p`, the grade-zero period
`d` divides the carrier cost.  This uses only the earlier lcm, never the current-grade period. -/
theorem final_frequency_minimum_cost_floor {X W : ℕ → ℕ → HField}
    {N p n u r d : ℕ}
    (skX : ∀ a b, X a b = -X b a) (pN : p ∣ N)
    (periodP : ∀ z a, W z (a + p) = W z a)
    (periodD : listPeriod (W 0) = d)
    (minimum : MinWeight (carrierList X N) W n p)
    (hu : u < n) (fit : r + u ≤ N)
    (roff : ¬ p ∣ r) (soff : ¬ p ∣ r + u) (active : carrierList X N u r ≠ 0) :
    d ∣ u := by
  have Lp : periodLCM (fun z => listPeriod (W z)) (n - u) ∣ p :=
    actual_periodLCM_dvd W (n - u) p (fun z _ => periodP z)
  have axes := carrier_two_axes skX pN Lp minimum rfl hu.le fit roff soff active
  have dL : d ∣ periodLCM (fun z => listPeriod (W z)) (n - u) := by
    rw [← periodD]
    exact period_dvd_periodLCM _ (z := n - u) (v := 0) (by omega)
  exact dL.trans axes.2

/-- When the selected minimum is at most `d`, no positive moving-cost stationary-mate
obstruction exists: the earlier `d`-period already forces its positive cost to be at least
`d`. -/
theorem final_frequency_small_minimum_exit {X W : ℕ → ℕ → HField}
    {N p n u r d b : ℕ}
    (skX : ∀ a b, X a b = -X b a) (pN : p ∣ N)
    (periodP : ∀ z a, W z (a + p) = W z a)
    (periodD : listPeriod (W 0) = d)
    (minimum : MinWeight (carrierList X N) W n p)
    (nd : n ≤ d) (hu : u < n) (fit : r + u ≤ N)
    (roff : ¬ p ∣ r) (soff : ¬ p ∣ r + u) (active : carrierList X N u r ≠ 0)
    (costMove : W (n - u) (b + u) ≠ W (n - u) b) : False := by
  have u0 := final_boundary_cost_motion_positive costMove
  have div := final_frequency_minimum_cost_floor skX pN periodP periodD minimum hu fit roff soff active
  have := Nat.le_of_dvd u0 div
  omega

/-- The exact minimum/frequency obstruction: earlier periods divide `u`, the current period
divides `r` but not `u`, and its physically missing terminal arc contains more than one
representative per possible `u`-orbit. -/
theorem final_frequency_minimum_arc_bound {X W : ℕ → ℕ → HField} {N p n u r b : ℕ}
    (hp : 0 < p) (pN : p ∣ N)
    (hu : u < n) (skX : ∀ a b, X a b = -X b a)
    (strict : ∀ a b, a + b < N → X a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (periodP : ∀ z a, W z (a + p) = W z a)
    (minimum : MinWeight (carrierList X N) W n p)
    (fit : r + n ≤ N) (roff : ¬ p ∣ r) (soff : ¬ p ∣ r + u)
    (active : carrierList X N u r ≠ 0)
    (mate : ∀ a, W (n - u) (a + (N - r)) = W (n - u) a)
    (positive : PositiveBox X W N p n u)
    (move : W (n - u) (b + u) ≠ W (n - u) b) :
    periodLCM (fun z => listPeriod (W z)) (n - u) ∣ u ∧
      listPeriod (W (n - u)) ∣ r ∧ 2 * listPeriod (W (n - u)) ≤ p ∧
      ¬ listPeriod (W (n - u)) ∣ u ∧
      (N - n - r) + 1 + Nat.gcd (listPeriod (W (n - u))) u <
        listPeriod (W (n - u)) := by
  have gap := final_boundary_obstruction_period_gap skX pN periodP minimum hu (by omega)
    roff soff active move
  have proper := final_mate_current_period_proper hp pN (by omega) roff (periodP _) mate
  refine ⟨gap.1, proper.1, proper.2.2, gap.2, ?_⟩
  by_contra h
  exact final_frequency_gcd_window_exit hp pN hu strict (periodP _) fit roff active mate
    positive (by omega) move

/-- Every surviving minimum obstruction has cost on the earlier `d`-grid and the current
period on the actual carrier exponent.  Either even the zero representative fails to fit,
or the missing arc is strictly larger than the `gcd(K,u)` orbit spacing. -/
theorem final_frequency_minimum_fit_or_arc {X W : ℕ → ℕ → HField} {N p n u r d b : ℕ}
    (hp : 0 < p) (pN : p ∣ N) (hu : u < n) (skX : ∀ a b, X a b = -X b a)
    (strict : ∀ a b, a + b < N → X a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (periodP : ∀ z a, W z (a + p) = W z a)
    (periodD : listPeriod (W 0) = d)
    (minimum : MinWeight (carrierList X N) W n p)
    (fitCarrier : r + u ≤ N) (roff : ¬ p ∣ r) (soff : ¬ p ∣ r + u)
    (active : carrierList X N u r ≠ 0)
    (mate : ∀ a, W (n - u) (a + (N - r)) = W (n - u) a)
    (positive : PositiveBox X W N p n u)
    (move : W (n - u) (b + u) ≠ W (n - u) b) :
    d ∣ u ∧ d < n ∧ listPeriod (W (n - u)) ∣ r ∧
      2 * listPeriod (W (n - u)) ≤ p ∧ ¬ listPeriod (W (n - u)) ∣ u ∧
      (N < r + n ∨
        (N - n - r) + 1 + Nat.gcd (listPeriod (W (n - u))) u <
          listPeriod (W (n - u))) := by
  have du := final_frequency_minimum_cost_floor skX pN periodP periodD minimum hu fitCarrier
    roff soff active
  have u0 := final_boundary_cost_motion_positive move
  have dn : d < n := lt_of_le_of_lt (Nat.le_of_dvd u0 du) hu
  have gap := final_boundary_obstruction_period_gap skX pN periodP minimum hu fitCarrier
    roff soff active move
  have proper := final_mate_current_period_proper hp pN (by omega) roff (periodP _) mate
  refine ⟨du, dn, proper.1, proper.2.2, gap.2, ?_⟩
  by_cases fit : r + n ≤ N
  · right
    exact (final_frequency_minimum_arc_bound hp pN hu skX strict periodP minimum fit roff soff
      active mate positive move).2.2.2.2
  · exact Or.inl (by omega)

/-- A stationary-mate cost motion needs at least two unfitted current-period residues. -/
theorem final_frequency_two_missing_bound {X W : ℕ → ℕ → HField} {N p n u r b : ℕ}
    (hp : 0 < p) (pN : p ∣ N) (hu : u < n)
    (strict : ∀ a b, a + b < N → X a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (periodP : ∀ a, W (n - u) (a + p) = W (n - u) a)
    (fitR : r ≤ N) (roff : ¬ p ∣ r) (active : carrierList X N u r ≠ 0)
    (mate : ∀ a, W (n - u) (a + (N - r)) = W (n - u) a)
    (positive : PositiveBox X W N p n u)
    (move : W (n - u) (b + u) ≠ W (n - u) b) :
    N < r + n + (listPeriod (W (n - u)) - 2) := by
  obtain ⟨v, w, vM, wM, hne, _, _, hv, hw⟩ :=
    final_frequency_two_unfitted hp pN hu strict periodP fitR roff active mate positive move
  omega

/-- If only the last two cycle positions may move and their increments agree, the full-cycle
sum kills both.  No carrier entry or joint value is inferred to be zero. -/
theorem final_frequency_two_equal_tail {K : Type*} [Field K] [CharZero K]
    {f : ℕ → K} {M s : ℕ} (hM : 2 ≤ M) (period : ∀ a, f (a + M) = f a)
    (front : ∀ a < M - 2, f (a + s) = f a)
    (equal : f ((M - 2) + s) - f (M - 2) = f ((M - 1) + s) - f (M - 1)) :
    ∀ a < M, f (a + s) = f a := by
  have total : ∑ a ∈ range M, (f (a + s) - f a) = 0 := by
    rw [sum_sub_distrib, periodic_range_sum_shift f M period s, sub_self]
  have frontSum : ∑ a ∈ range (M - 2), (f (a + s) - f a) = 0 := by
    apply sum_eq_zero
    intro a ha
    rw [front a (mem_range.mp ha), sub_self]
  have two : (2 : K) * (f ((M - 2) + s) - f (M - 2)) = 0 := by
    rw [show M = (M - 2) + 1 + 1 by omega, sum_range_succ, sum_range_succ,
      frontSum, zero_add, show (M - 2) + 1 = M - 1 by omega] at total
    linear_combination total + equal
  have tail : f ((M - 2) + s) = f (M - 2) :=
    sub_eq_zero.mp ((mul_eq_zero.mp two).resolve_left two_ne_zero)
  have tail' : f ((M - 1) + s) = f (M - 1) := by
    have := equal
    rw [tail, sub_self] at this
    exact (sub_eq_zero.mp this.symm)
  intro a ha
  rcases lt_trichotomy a (M - 2) with h | h | h
  · exact front a h
  · simpa [h] using tail
  · have : a = M - 1 := by omega
    simpa [this] using tail'

/-- In the true short-window geometry with exactly two missing residues, actual reflection
exchanges those two increments.  Together with the full-cycle sum this closes that case,
even though neither missing point is itself assigned a physical endpoint value. -/
theorem final_frequency_two_missing_reflected {X W : ℕ → ℕ → HField}
    {N p n u r b : ℕ}
    (hp : 0 < p) (pN : p ∣ N) (wide : 4 * p ≤ N) (hn : 2 * n ≤ p)
    (hu : u < n) (strict : ∀ a b, a + b < N → X a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (periodP : ∀ a, W (n - u) (a + p) = W (n - u) a)
    (fit : r + n ≤ N) (roff : ¬ p ∣ r) (active : carrierList X N u r ≠ 0)
    (mate : ∀ a, W (n - u) (a + (N - r)) = W (n - u) a)
    (refl : Reflect W N) (positive : PositiveBox X W N p n u)
    (size : 3 ≤ listPeriod (W (n - u)))
    (window : N - n - r = listPeriod (W (n - u)) - 3)
    (move : W (n - u) (b + u) ≠ W (n - u) b) : False := by
  let M := listPeriod (W (n - u))
  have Mpos : 0 < M := by omega
  have Mp : M ∣ p := listPeriod_dvd (W (n - u)) periodP
  have Mle : M ≤ p := Nat.le_of_dvd hp Mp
  have per : ∀ a, W (n - u) (a + M) = W (n - u) a := listPeriod_periodic _
  have rper := final_boundary_complement_period pN (by omega) periodP mate
  have Mr : M ∣ r := listPeriod_dvd (W (n - u)) rper
  have rM : M ≤ r := by omega
  have tailDiv : M ∣ r - M := Nat.dvd_sub Mr (dvd_refl M)
  have left := refl (n - u) ((M - 2) + u) (by omega)
  have right := refl (n - u) (M - 2) (by omega)
  have leftidx : N - ((M - 2) + u) - (n - u) = (M - 1) + (r - M) := by omega
  have rightidx : N - (M - 2) - (n - u) = ((M - 1) + u) + (r - M) := by omega
  rw [leftidx, periodic_of_dvd per tailDiv (M - 1)] at left
  rw [rightidx, periodic_of_dvd per tailDiv ((M - 1) + u)] at right
  have equal : W (n - u) ((M - 2) + u) - W (n - u) (M - 2) =
      W (n - u) ((M - 1) + u) - W (n - u) (M - 1) := by
    linear_combination left - right
  have front : ∀ a < M - 2, W (n - u) (a + u) = W (n - u) a := by
    intro a ha
    exact final_stationary_true_probe hp pN hu strict periodP (by omega) roff active mate positive
      a (by omega) (by omega)
  have all := final_frequency_two_equal_tail (by omega) per front equal
  obtain ⟨_, moved⟩ := final_minimum_reduce_witness Mpos per move
  exact moved (all (b % M) (Nat.mod_lt _ Mpos))

/-- With an actually fitting zero representative, any surviving current-frequency
obstruction has at least three missing consecutive residues. -/
theorem final_frequency_three_missing_bound {X W : ℕ → ℕ → HField} {N p n u r b : ℕ}
    (hp : 0 < p) (pN : p ∣ N) (wide : 4 * p ≤ N) (hn : 2 * n ≤ p)
    (hu : u < n) (strict : ∀ a b, a + b < N → X a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (periodP : ∀ a, W (n - u) (a + p) = W (n - u) a)
    (fit : r + n ≤ N) (roff : ¬ p ∣ r) (active : carrierList X N u r ≠ 0)
    (mate : ∀ a, W (n - u) (a + (N - r)) = W (n - u) a)
    (refl : Reflect W N) (positive : PositiveBox X W N p n u)
    (move : W (n - u) (b + u) ≠ W (n - u) b) :
    N < r + n + (listPeriod (W (n - u)) - 3) := by
  obtain ⟨v, w, vM, wM, hne, _, _, hv, hw⟩ :=
    final_frequency_two_unfitted hp pN hu strict periodP (by omega) roff active mate positive move
  have size : 3 ≤ listPeriod (W (n - u)) := by omega
  have two := final_frequency_two_missing_bound hp pN hu strict periodP (by omega) roff active
    mate positive move
  by_contra h
  have window : N - n - r = listPeriod (W (n - u)) - 3 := by omega
  exact final_frequency_two_missing_reflected hp pN wide hn hu strict periodP fit roff active mate
    refl positive size window move

/-- A current cycle of size at most three cannot support the stationary-mate obstruction
when the zero representative really fits. -/
theorem final_frequency_small_cycle_exit {X W : ℕ → ℕ → HField} {N p n u r b : ℕ}
    (hp : 0 < p) (pN : p ∣ N) (wide : 4 * p ≤ N) (hn : 2 * n ≤ p)
    (hu : u < n) (strict : ∀ a b, a + b < N → X a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (periodP : ∀ a, W (n - u) (a + p) = W (n - u) a)
    (fit : r + n ≤ N) (roff : ¬ p ∣ r) (active : carrierList X N u r ≠ 0)
    (mate : ∀ a, W (n - u) (a + (N - r)) = W (n - u) a)
    (refl : Reflect W N) (positive : PositiveBox X W N p n u)
    (smallCycle : listPeriod (W (n - u)) ≤ 3)
    (move : W (n - u) (b + u) ≠ W (n - u) b) : False := by
  have short := final_frequency_three_missing_bound hp pN wide hn hu strict periodP fit roff
    active mate refl positive move
  omega

end SkewExistenceAyb.CyclicPass
