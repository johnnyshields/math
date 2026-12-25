/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CyclicPass.FinalMinimumBoundary

/-!
# Stationary skew mate and the true positive-grade probes

The current list's own least period, not the lcm of earlier periods, determines how many
physical representatives must fit.  Literal zero is permitted only through `PositiveBox`,
whose paired grade-zero equation is already proved on actual placements.
-/

namespace SkewExistenceAyb.CyclicPass

open Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.Coefficient SkewExistenceAyb.Layers SkewExistenceAyb.Shifted

/-- Every genuinely fitting representative of the current list tests the cost shift.  The
stationary mate gives the original exponent as a period, while the actual positive-box
product supplies the physical equality. -/
theorem final_stationary_true_probe {X W : ℕ → ℕ → HField} {N p n u r : ℕ}
    (hp : 0 < p) (pN : p ∣ N) (hu : u < n)
    (strict : ∀ a b, a + b < N → X a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (periodP : ∀ b, W (n - u) (b + p) = W (n - u) b)
    (fitR : r ≤ N) (roff : ¬ p ∣ r) (active : carrierList X N u r ≠ 0)
    (mate : ∀ b, W (n - u) (b + (N - r)) = W (n - u) b)
    (positive : PositiveBox X W N p n u) :
    ∀ v, v < listPeriod (W (n - u)) → r + v + n ≤ N →
      W (n - u) (v + u) = W (n - u) v := by
  have kdiv : listPeriod (W (n - u)) ∣ p := listPeriod_dvd (W (n - u)) periodP
  have kp : listPeriod (W (n - u)) ≤ p := Nat.le_of_dvd hp kdiv
  have rper := final_boundary_complement_period pN fitR periodP mate
  intro v vk fit
  have voff : v = 0 ∨ ¬ p ∣ v := by
    by_cases vz : v = 0
    · exact Or.inl vz
    · exact Or.inr (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero vz) (by omega))
  have Ar : Admissible X N r := admissible_of_strict strict pN (by omega) (Or.inr roff)
  have Av : Admissible X N v := admissible_of_strict strict pN (by omega) voff
  have prod := positive r v Ar Av (Or.inr roff) voff fit
  unfold mv at prod
  have e : W (n - u) v = W (n - u) (v + r + u) :=
    sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left active)
  have shift := rper (v + u)
  rw [show v + u + r = v + r + u by omega] at shift
  exact shift.symm.trans e.symm

/-- The moving cost must have an actually unfitted representative modulo the *current*
least period.  A full current-period window closes this branch. -/
theorem final_stationary_missing_current_probe {X W : ℕ → ℕ → HField} {N p n u r b : ℕ}
    (hp : 0 < p) (pN : p ∣ N) (hu : u < n)
    (strict : ∀ a b, a + b < N → X a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (periodP : ∀ a, W (n - u) (a + p) = W (n - u) a)
    (fitR : r ≤ N) (roff : ¬ p ∣ r) (active : carrierList X N u r ≠ 0)
    (mate : ∀ a, W (n - u) (a + (N - r)) = W (n - u) a)
    (positive : PositiveBox X W N p n u)
    (costMove : W (n - u) (b + u) ≠ W (n - u) b) :
    ∃ v, v < listPeriod (W (n - u)) ∧
      W (n - u) (v + u) ≠ W (n - u) v ∧ N < r + v + n := by
  have kpos : 0 < listPeriod (W (n - u)) := listPeriod_pos (W (n - u)) hp periodP
  have per := listPeriod_periodic (W (n - u))
  obtain ⟨vlt, vm⟩ := final_minimum_reduce_witness kpos per costMove
  refine ⟨b % listPeriod (W (n - u)), vlt, vm, ?_⟩
  by_contra h
  have e := final_stationary_true_probe hp pN hu strict periodP fitR roff active mate positive
    _ vlt (by omega)
  exact vm e

/-- Exact residual size: with the current period `K`, the physically available remaining
width is too short to contain even the `K` representatives starting at zero. -/
theorem final_stationary_current_window_short {X W : ℕ → ℕ → HField}
    {N p n u r b : ℕ}
    (hp : 0 < p) (pN : p ∣ N) (hu : u < n)
    (strict : ∀ a b, a + b < N → X a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (periodP : ∀ a, W (n - u) (a + p) = W (n - u) a)
    (fitR : r ≤ N) (roff : ¬ p ∣ r) (active : carrierList X N u r ≠ 0)
    (mate : ∀ a, W (n - u) (a + (N - r)) = W (n - u) a)
    (positive : PositiveBox X W N p n u)
    (costMove : W (n - u) (b + u) ≠ W (n - u) b) :
    N < r + n + (listPeriod (W (n - u)) - 1) := by
  obtain ⟨v, vlt, _, hfit⟩ :=
    final_stationary_missing_current_probe hp pN hu strict periodP fitR roff active mate positive costMove
  omega

/-- A physically fitting window of one complete current period rules out the stationary-mate
obstruction.  The period is the current list's own period, with no inferred divisibility by
the earlier lcm. -/
theorem final_stationary_full_current_window {X W : ℕ → ℕ → HField}
    {N p n u r b : ℕ}
    (hp : 0 < p) (pN : p ∣ N) (hu : u < n)
    (strict : ∀ a b, a + b < N → X a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (periodP : ∀ a, W (n - u) (a + p) = W (n - u) a)
    (fitR : r ≤ N) (roff : ¬ p ∣ r) (active : carrierList X N u r ≠ 0)
    (mate : ∀ a, W (n - u) (a + (N - r)) = W (n - u) a)
    (positive : PositiveBox X W N p n u)
    (costMove : W (n - u) (b + u) ≠ W (n - u) b)
    (room : r + n + (listPeriod (W (n - u)) - 1) ≤ N) : False := by
  have short := final_stationary_current_window_short hp pN hu strict periodP fitR roff active
    mate positive costMove
  omega

/-- On a true fitting triple at the small skew endpoint `q=N-u-r`, the current-grade `q`-leg
is stationary.  The two other actual cyclic products remain, along with every other grade;
the boundary equation does not silently set that opposite pair to zero. -/
theorem final_stationary_small_endpoint_balance {X W : ℕ → ℕ → HField}
    {N n u r j k : ℕ} (hu : u ≤ n) (fit : r + u ≤ N)
    (mate : ∀ b, W (n - u) (b + (N - r)) = W (n - u) b)
    (equation : cycSum (carrierList X N) W n (N - u - r) j k = 0) :
    (∑ t ∈ range u, triple (carrierList X N) W n t (N - u - r) j k) +
      (mv (carrierList X N) W n u j k + mv (carrierList X N) W n u k (N - u - r)) +
      (∑ t ∈ Ico (u + 1) (n + 1),
        triple (carrierList X N) W n t (N - u - r) j k) = 0 := by
  have small : mv (carrierList X N) W n u (N - u - r) j = 0 := by
    unfold mv
    rw [show j + (N - u - r) + u = j + (N - r) by omega, mate, sub_self, mul_zero]
  have hs := cycSum_split (carrierList X N) W hu (N - u - r) j k
  unfold triple at hs
  rw [small, zero_add, equation] at hs
  exact hs.symm

/-- The stationary-mate alternative at an actual minimum has exactly a current-period
fit obstruction: every earlier list period divides the cost, the current one does not,
and its complete window overruns the physical end. -/
theorem final_stationary_minimum_geometry {X W : ℕ → ℕ → HField}
    {N p n u r b : ℕ}
    (hp : 0 < p) (pN : p ∣ N) (hup : 0 < u) (hu : u < n)
    (skX : ∀ a b, X a b = -X b a)
    (strict : ∀ a b, a + b < N → X a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (periodP : ∀ z a, W z (a + p) = W z a)
    (minimum : MinWeight (carrierList X N) W n p) (fit : r + u ≤ N)
    (roff : ¬ p ∣ r) (soff : ¬ p ∣ r + u) (active : carrierList X N u r ≠ 0)
    (mate : ∀ a, W (n - u) (a + (N - r)) = W (n - u) a)
    (positive : PositiveBox X W N p n u)
    (costMove : W (n - u) (b + u) ≠ W (n - u) b) :
    0 < listPeriod (W (n - u)) ∧ listPeriod (W (n - u)) ∣ p ∧
      periodLCM (fun z => listPeriod (W z)) (n - u) ≤ u ∧
      ¬ listPeriod (W (n - u)) ∣ u ∧
      N < r + n + (listPeriod (W (n - u)) - 1) := by
  have gap := final_boundary_obstruction_period_gap skX pN periodP minimum hu fit roff soff
    active costMove
  exact ⟨listPeriod_pos (W (n - u)) hp (periodP _),
    listPeriod_dvd (W (n - u)) (periodP _), Nat.le_of_dvd hup gap.1, gap.2,
    final_stationary_current_window_short hp pN hu strict (periodP _) (by omega) roff active mate
      positive costMove⟩

/-- The same paired boundary balance derived from the actual fitted box equation.  At grade
zero, private reads and literal caps transfer only the whole triple; no individual omitted
entry is replaced by a periodic value. -/
theorem final_stationary_fitted_balance {X Y : ℕ → ℕ → HField}
    {N p n u r j k : ℕ} (F₀ : ℕ → HField)
    (skX : ∀ a b, X a b = -X b a) (skY : ∀ a b, Y a b = -Y b a)
    (pol : ∀ a ≤ N, ∀ b ≤ N, ∀ c ≤ N,
      SkewExistenceAyb.polTerm X Y a b c + SkewExistenceAyb.polTerm X Y b c a +
        SkewExistenceAyb.polTerm X Y c a b = 0)
    (vY : ∀ a b, a + b < N → Y a b = 0)
    (fitPeriod : ∀ z b, 0 < z → z ≤ n → z + (b + p) ≤ N →
      oppositeList Y N z (b + p) = oppositeList Y N z b)
    (strict : ∀ a b, a + b < N → X a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (hp : 0 < p) (pN : p ∣ N) (hu : u ≤ n) (fitR : r + u ≤ N)
    (roff : ¬ p ∣ r) (soff : ¬ p ∣ r + u) (active : carrierList X N u r ≠ 0)
    (hs : (N - u - r) + j + k + n = N)
    (hj : j = 0 ∨ ¬ p ∣ j) (hk : k = 0 ∨ ¬ p ∣ k)
    (mate : ∀ b, fittedCompletion Y N p F₀ (n - u) (b + (N - r)) =
      fittedCompletion Y N p F₀ (n - u) b)
    (x0 : carrierList X N n 0 = 0) (hzero : F₀ 0 = 0)
    (base : ∀ b < p, ¬ p ∣ b → F₀ b = oppositeList Y N 0 b)
    (step : ∀ b, b + p ≤ N → ¬ p ∣ b →
      oppositeList Y N 0 (b + p) = oppositeList Y N 0 b) :
    (∑ t ∈ range u,
      triple (carrierList X N) (fittedCompletion Y N p F₀) n t (N - u - r) j k) +
      (mv (carrierList X N) (fittedCompletion Y N p F₀) n u j k +
        mv (carrierList X N) (fittedCompletion Y N p F₀) n u k (N - u - r)) +
      (∑ t ∈ Ico (u + 1) (n + 1),
        triple (carrierList X N) (fittedCompletion Y N p F₀) n t (N - u - r) j k) = 0 := by
  have hmate := final_boundary_actual_mate skX pN fitR roff soff active
  have qoff : (N - u - r) = 0 ∨ ¬ p ∣ N - u - r := Or.inr hmate.2.1
  have Aq : Admissible X N (N - u - r) :=
    admissible_of_strict strict pN (by omega) qoff
  have Aj : Admissible X N j := admissible_of_strict strict pN (by omega) hj
  have Ak : Admissible X N k := admissible_of_strict strict pN (by omega) hk
  have pair := paired_zero_from_private skX skY pN hs x0 qoff hj hk
    (fittedCompletion_private F₀ hp base step) (fittedCompletion_caps (Y := Y) F₀ pN hzero)
  have eqn := fitted_box_equation skX pol vY hs Aq Aj Ak
    (fittedCompletion_agrees F₀ fitPeriod) pair
  exact final_stationary_small_endpoint_balance hu fitR mate eqn

end SkewExistenceAyb.CyclicPass
