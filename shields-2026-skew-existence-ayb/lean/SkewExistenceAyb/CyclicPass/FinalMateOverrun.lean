/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CyclicPass.FinalStationaryMate

/-!
# Reflected probes in a short current-period window

No current-period divisibility by the cost is inferred from the earlier lcm.  Reflection is
used only at real points of the completed-list domain; the available probe is an actual
fitting positive-grade product.
-/

namespace SkewExistenceAyb.CyclicPass

open Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.Coefficient SkewExistenceAyb.Layers SkewExistenceAyb.Shifted

/-- The exact reflection of a cost increment before reducing to the current cycle. -/
theorem final_mate_increment_reflection {W : ℕ → ℕ → HField} {N n u v : ℕ}
    (hu : u ≤ n) (fit : v + n ≤ N) (refl : Reflect W N) :
    W (n - u) (v + u) - W (n - u) v =
      W (n - u) ((N - n - v) + u) - W (n - u) (N - n - v) := by
  have a := refl (n - u) (v + u) (by omega)
  have b := refl (n - u) v (by omega)
  rw [show N - (v + u) - (n - u) = N - n - v by omega] at a
  rw [show N - v - (n - u) = N - n - v + u by omega] at b
  linear_combination a - b

/-- On an actual private-or-literal-zero triple at the smaller endpoint, both opposite
current-grade products in the full boundary equation are paid individually by the proven
positive descent.  The remaining grades stay in the equation; no omitted term is assigned
a value. -/
theorem final_mate_small_balance_after_payment {X W : ℕ → ℕ → HField}
    {N p n u r j k : ℕ} (hu : u < n) (fit : r + u ≤ N)
    (hs : (N - u - r) + j + k + n = N)
    (Aq : Admissible X N (N - u - r)) (Aj : Admissible X N j) (Ak : Admissible X N k)
    (qoff : N - u - r = 0 ∨ ¬ p ∣ N - u - r)
    (joff : j = 0 ∨ ¬ p ∣ j) (koff : k = 0 ∨ ¬ p ∣ k)
    (mate : ∀ b, W (n - u) (b + (N - r)) = W (n - u) b)
    (positive : PositiveBox X W N p n u)
    (equation : cycSum (carrierList X N) W n (N - u - r) j k = 0) :
    mv (carrierList X N) W n u j k = 0 ∧
      mv (carrierList X N) W n u k (N - u - r) = 0 ∧
      (∑ t ∈ range u, triple (carrierList X N) W n t (N - u - r) j k) +
        (∑ t ∈ Ico (u + 1) (n + 1),
          triple (carrierList X N) W n t (N - u - r) j k) = 0 := by
  have first := positive j k Aj Ak joff koff (by omega)
  have second := positive k (N - u - r) Ak Aq koff qoff (by omega)
  have balance := final_stationary_small_endpoint_balance hu.le fit mate equation
  rw [first, second, add_zero, add_zero] at balance
  exact ⟨first, second, balance⟩

/-- A tested reflected residue transfers the cost step back to the original true position. -/
theorem final_mate_reflected_residue_eq {W : ℕ → ℕ → HField} {N n u K v : ℕ}
    (hu : u ≤ n) (fit : v + n ≤ N)
    (period : ∀ a, W (n - u) (a + K) = W (n - u) a) (refl : Reflect W N)
    (test : W (n - u) (((N - n - v) % K) + u) = W (n - u) ((N - n - v) % K)) :
    W (n - u) (v + u) = W (n - u) v := by
  let t := N - n - v
  let w := t % K
  have split : w + t / K * K = t := by
    dsimp [w]
    simpa [Nat.mul_comm] using Nat.mod_add_div t K
  have e1 := periodic_mul period (t / K) w
  rw [split] at e1
  have e2 := periodic_mul period (t / K) (w + u)
  have e2idx : w + u + t / K * K = t + u := by omega
  rw [e2idx] at e2
  have actual : W (n - u) (t + u) = W (n - u) t := e2.trans (test.trans e1.symm)
  have reflection := final_mate_increment_reflection (W := W) (N := N) (n := n) (u := u)
    hu fit refl
  apply sub_eq_zero.mp
  rw [reflection, show N - n - v = t from rfl, actual, sub_self]

/-- Two true fitting intervals cover the current cycle: each unfitted residue is required
to have its actual reflected residue fitted.  This formulation makes the exact finite
coverage input visible and does not require `K ∣ n`. -/
theorem final_mate_two_window_coverage {X W : ℕ → ℕ → HField} {N p n u r b : ℕ}
    (hp : 0 < p) (pN : p ∣ N) (wide : 4 * p ≤ N) (hn : 2 * n ≤ p)
    (hu : u < n) (strict : ∀ a b, a + b < N → X a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (periodP : ∀ a, W (n - u) (a + p) = W (n - u) a)
    (fit : r + n ≤ N) (roff : ¬ p ∣ r) (active : carrierList X N u r ≠ 0)
    (mate : ∀ a, W (n - u) (a + (N - r)) = W (n - u) a)
    (refl : Reflect W N) (positive : PositiveBox X W N p n u)
    (coverage : ∀ v, v < listPeriod (W (n - u)) → N < r + v + n →
      r + ((N - n - v) % listPeriod (W (n - u))) + n ≤ N)
    (move : W (n - u) (b + u) ≠ W (n - u) b) : False := by
  let K := listPeriod (W (n - u))
  have Kpos : 0 < K := listPeriod_pos (W (n - u)) hp periodP
  have Kp : K ∣ p := listPeriod_dvd (W (n - u)) periodP
  have Kle : K ≤ p := Nat.le_of_dvd hp Kp
  have per : ∀ a, W (n - u) (a + K) = W (n - u) a := listPeriod_periodic (W (n - u))
  obtain ⟨vlt, vm⟩ := final_minimum_reduce_witness Kpos per move
  let v := b % K
  have vlt' : v < K := vlt
  have vm' : W (n - u) (v + u) ≠ W (n - u) v := vm
  by_cases firstFit : r + v + n ≤ N
  · exact vm' (final_stationary_true_probe hp pN hu strict periodP (by omega) roff active mate
      positive v vlt' firstFit)
  let t := N - n - v
  let w := t % K
  have wlt : w < K := Nat.mod_lt t Kpos
  have wfit : r + w + n ≤ N := coverage v vlt' (by omega)
  have tested := final_stationary_true_probe hp pN hu strict periodP (by omega) roff active mate
    positive w wlt wfit
  have split : w + t / K * K = t := by
    dsimp [w]
    simpa [Nat.mul_comm] using Nat.mod_add_div t K
  have e1 := periodic_mul per (t / K) w
  rw [split] at e1
  have e2 := periodic_mul per (t / K) (w + u)
  have e2idx : w + u + t / K * K = t + u := by omega
  rw [e2idx] at e2
  have actual : W (n - u) (t + u) = W (n - u) t := e2.trans (tested.trans e1.symm)
  have reflection := final_mate_increment_reflection (W := W) (N := N) (n := n) (u := u)
    hu.le (v := v) (by omega) refl
  apply vm'
  apply sub_eq_zero.mp
  rw [reflection, show N - n - v = t from rfl, actual, sub_self]

/-- The current period at a stationary mate is a proper divisor of `p`: it divides both
`p` and the actual off-`p` carrier exponent. -/
theorem final_mate_current_period_proper {W : ℕ → ℕ → HField} {N p n u r : ℕ}
    (hp : 0 < p) (pN : p ∣ N) (fitR : r ≤ N) (roff : ¬ p ∣ r)
    (periodP : ∀ a, W (n - u) (a + p) = W (n - u) a)
    (mate : ∀ a, W (n - u) (a + (N - r)) = W (n - u) a) :
    listPeriod (W (n - u)) ∣ r ∧ listPeriod (W (n - u)) ∣ p ∧
      2 * listPeriod (W (n - u)) ≤ p := by
  let K := listPeriod (W (n - u))
  have Kpos : 0 < K := listPeriod_pos (W (n - u)) hp periodP
  have Kp : K ∣ p := listPeriod_dvd (W (n - u)) periodP
  have perR := final_boundary_complement_period pN fitR periodP mate
  have Kr : K ∣ r := listPeriod_dvd (W (n - u)) perR
  have Kne : K ≠ p := fun e => roff (by simpa [e] using Kr)
  obtain ⟨t, ht⟩ := Kp
  have t2 : 2 ≤ t := by
    by_contra h
    have t01 : t = 0 ∨ t = 1 := by omega
    rcases t01 with rfl | rfl <;> simp_all
  refine ⟨Kr, ⟨t, ht⟩, ?_⟩
  nlinarith

/-- In particular the stationary-mate case is impossible when the current list really has
full least period `p`, regardless of whether its physical probe window is short. -/
theorem final_mate_full_period_impossible {W : ℕ → ℕ → HField} {N p n u r : ℕ}
    (hp : 0 < p) (pN : p ∣ N) (fitR : r ≤ N) (roff : ¬ p ∣ r)
    (periodP : ∀ a, W (n - u) (a + p) = W (n - u) a)
    (mate : ∀ a, W (n - u) (a + (N - r)) = W (n - u) a)
    (full : listPeriod (W (n - u)) = p) : False := by
  have pr := final_mate_current_period_proper hp pN fitR roff periodP mate
  rw [full] at pr
  omega

/-- A surviving stationary-mate obstruction has an actual moving current-cycle residue
whose own and reflected representatives both lie beyond the physical fitting window. -/
theorem final_mate_double_unfitted {X W : ℕ → ℕ → HField} {N p n u r b : ℕ}
    (hp : 0 < p) (pN : p ∣ N) (wide : 4 * p ≤ N) (hn : 2 * n ≤ p)
    (hu : u < n) (strict : ∀ a b, a + b < N → X a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (periodP : ∀ a, W (n - u) (a + p) = W (n - u) a)
    (fitR : r ≤ N) (roff : ¬ p ∣ r) (active : carrierList X N u r ≠ 0)
    (mate : ∀ a, W (n - u) (a + (N - r)) = W (n - u) a)
    (refl : Reflect W N) (positive : PositiveBox X W N p n u)
    (move : W (n - u) (b + u) ≠ W (n - u) b) :
    ∃ v, v < listPeriod (W (n - u)) ∧ W (n - u) (v + u) ≠ W (n - u) v ∧
      N < r + v + n ∧
      N < r + ((N - n - v) % listPeriod (W (n - u))) + n := by
  let K := listPeriod (W (n - u))
  have Kpos : 0 < K := listPeriod_pos (W (n - u)) hp periodP
  have Kle : K ≤ p := Nat.le_of_dvd hp (listPeriod_dvd (W (n - u)) periodP)
  have per : ∀ a, W (n - u) (a + K) = W (n - u) a := listPeriod_periodic (W (n - u))
  obtain ⟨v, vlt, vm, overrun⟩ :=
    final_stationary_missing_current_probe hp pN hu strict periodP fitR roff active mate positive move
  refine ⟨v, vlt, vm, overrun, ?_⟩
  by_contra h
  change ¬ N < r + ((N - n - v) % K) + n at h
  have wlt : (N - n - v) % K < K := Nat.mod_lt _ Kpos
  have tested := final_stationary_true_probe hp pN hu strict periodP fitR roff active mate positive
    ((N - n - v) % K) wlt (by omega)
  exact vm (final_mate_reflected_residue_eq hu.le (by omega) per refl tested)

/-- At a real minimum, any remaining stationary-mate obstruction has a moving residue and
its reflection both outside the physical test interval, while the earlier/current period
distinction is retained. -/
theorem final_mate_minimum_double_boundary {X W : ℕ → ℕ → HField}
    {N p n u r b : ℕ}
    (hp : 0 < p) (pN : p ∣ N) (wide : 4 * p ≤ N) (hn : 2 * n ≤ p)
    (hup : 0 < u) (hu : u < n) (skX : ∀ a b, X a b = -X b a)
    (strict : ∀ a b, a + b < N → X a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (periodP : ∀ z a, W z (a + p) = W z a)
    (minimum : MinWeight (carrierList X N) W n p)
    (fit : r + u ≤ N) (roff : ¬ p ∣ r) (soff : ¬ p ∣ r + u)
    (active : carrierList X N u r ≠ 0)
    (mate : ∀ a, W (n - u) (a + (N - r)) = W (n - u) a)
    (refl : Reflect W N) (positive : PositiveBox X W N p n u)
    (move : W (n - u) (b + u) ≠ W (n - u) b) :
    periodLCM (fun z => listPeriod (W z)) (n - u) ∣ u ∧
      periodLCM (fun z => listPeriod (W z)) (n - u) ≤ u ∧
      listPeriod (W (n - u)) ∣ r ∧ 2 * listPeriod (W (n - u)) ≤ p ∧
      ¬ listPeriod (W (n - u)) ∣ u ∧
      ∃ v, v < listPeriod (W (n - u)) ∧ W (n - u) (v + u) ≠ W (n - u) v ∧
        N < r + v + n ∧
        N < r + ((N - n - v) % listPeriod (W (n - u))) + n := by
  have gap := final_boundary_obstruction_period_gap skX pN periodP minimum hu fit roff soff active move
  have proper := final_mate_current_period_proper hp pN (by omega) roff (periodP _) mate
  exact ⟨gap.1, Nat.le_of_dvd hup gap.1, proper.1, proper.2.2, gap.2,
    final_mate_double_unfitted hp pN wide hn hu strict (periodP _) (by omega) roff active mate
      refl positive move⟩

/-- If `K ∣ r`, reflection about the true remaining width preserves the missing arc of an
incomplete `K`-window.  This arithmetic fact explains why reflecting the current list alone
cannot create a new fitting probe. -/
theorem final_mate_missing_arc_invariant {N n r K v : ℕ}
    (fit : r + n ≤ N) (Kr : K ∣ r) (rK : K ≤ r)
    (short : N - n - r < K) (vlt : v < K) (outside : N - n - r < v) :
    N - n - r < (N - n - v) % K := by
  let I := N - n - r
  have hI : I < K := short
  have hv : I < v := outside
  have small : K + I - v < K := by omega
  have div : K ∣ r - K := Nat.dvd_sub Kr (dvd_refl K)
  have idx : N - n - v = (r - K) + (K + I - v) := by dsimp [I]; omega
  rw [idx]
  have e : ((r - K) + (K + I - v)) % K = K + I - v := by
    simp [Nat.add_mod, Nat.mod_eq_zero_of_dvd div, Nat.mod_eq_of_lt small]
  rw [e]
  omega

/-- In a truly short current window, every missed residue has a missed reflected residue.
This follows from stationarity of the actual mate, not from a synthetic endpoint value. -/
theorem final_mate_reflection_cannot_extend_short_window
    {W : ℕ → ℕ → HField} {N p n u r v : ℕ}
    (hp : 0 < p) (pN : p ∣ N) (wide : 4 * p ≤ N) (hn : 2 * n ≤ p)
    (periodP : ∀ b, W (n - u) (b + p) = W (n - u) b)
    (fit : r + n ≤ N) (short : N - n - r < listPeriod (W (n - u)))
    (mate : ∀ b, W (n - u) (b + (N - r)) = W (n - u) b)
    (vlt : v < listPeriod (W (n - u))) (outside : N - n - r < v) :
    N - n - r < (N - n - v) % listPeriod (W (n - u)) := by
  let K := listPeriod (W (n - u))
  have Kpos : 0 < K := listPeriod_pos (W (n - u)) hp periodP
  have Kle : K ≤ p := Nat.le_of_dvd hp (listPeriod_dvd (W (n - u)) periodP)
  have rper := final_boundary_complement_period pN (by omega) periodP mate
  have Kr : K ∣ r := listPeriod_dvd (W (n - u)) rper
  have rK : K ≤ r := by omega
  exact final_mate_missing_arc_invariant fit Kr rK short vlt outside

/-- In the stationary-mate geometry, asking the direct and reflected intervals to cover
every current residue is no weaker than asking for the complete direct window. -/
theorem final_mate_coverage_implies_complete_window
    {W : ℕ → ℕ → HField} {N p n u r : ℕ}
    (hp : 0 < p) (pN : p ∣ N) (wide : 4 * p ≤ N) (hn : 2 * n ≤ p)
    (periodP : ∀ b, W (n - u) (b + p) = W (n - u) b)
    (fit : r + n ≤ N)
    (mate : ∀ b, W (n - u) (b + (N - r)) = W (n - u) b)
    (coverage : ∀ v, v < listPeriod (W (n - u)) → N < r + v + n →
      r + ((N - n - v) % listPeriod (W (n - u))) + n ≤ N) :
    r + n + (listPeriod (W (n - u)) - 1) ≤ N := by
  by_contra h
  let I := N - n - r
  let v := I + 1
  have vlt : v < listPeriod (W (n - u)) := by dsimp [v, I]; omega
  have outside : I < v := by dsimp [v]; omega
  have short : I < listPeriod (W (n - u)) := by omega
  have mirror := final_mate_reflection_cannot_extend_short_window hp pN wide hn periodP fit
    short mate vlt outside
  have cover := coverage v vlt (by dsimp [v, I]; omega)
  omega

end SkewExistenceAyb.CyclicPass
