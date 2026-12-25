/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CyclicPass.FinalMateFrequency

/-!
# The smaller endpoint with a larger missing arc

The smaller-endpoint triple is fitted directly, even when zero does not fit at the original
carrier.  The two current-grade opposite terms remain in the genuine physical equation.
-/

namespace SkewExistenceAyb.CyclicPass

open Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.Coefficient SkewExistenceAyb.Layers SkewExistenceAyb.Shifted

/-- The original zero probe is unfitted exactly when the actual smaller endpoint is less
than the current grade `n-u`. -/
theorem final_large_zero_fit_iff {N n u r : ℕ} (hu : u ≤ n) (fit : r + u ≤ N) :
    N < r + n ↔ N - u - r < n - u := by omega

/-- Construct a real private-or-literal-zero split at the small skew endpoint.  If the
remaining sum lies on `p`, use the two actual private arguments `1` and `S-1`. -/
theorem final_large_small_endpoint_pair {N p n u r : ℕ}
    (hp : 1 < p) (pN : p ∣ N) (hu : u ≤ n) (fit : r + u ≤ N)
    (room : n - u + 2 ≤ r) (soff : ¬ p ∣ r + u) :
    ∃ j k, (N - u - r) + j + k + n = N ∧
      ¬ p ∣ N - u - r ∧ (j = 0 ∨ ¬ p ∣ j) ∧ (k = 0 ∨ ¬ p ∣ k) := by
  let S := r - (n - u)
  have qoff : ¬ p ∣ N - u - r := by
    have e := off_axis_box_reflect pN (b := r + u) (by omega) soff
    simpa [Nat.sub_sub, Nat.add_comm] using e
  by_cases axis : p ∣ S
  · have oneoff : ¬ p ∣ 1 := Nat.not_dvd_of_pos_of_lt (by omega) hp
    have koff : ¬ p ∣ S - 1 := by
      intro h
      have h1 := Nat.dvd_sub axis h
      have e : S - (S - 1) = 1 := by dsimp [S]; omega
      exact oneoff (by rwa [e] at h1)
    refine ⟨1, S - 1, ?_, qoff, Or.inr oneoff, Or.inr koff⟩
    dsimp [S]
    omega
  · refine ⟨0, S, ?_, qoff, Or.inl rfl, Or.inr axis⟩
    dsimp [S]
    omega

/-- The manuscript's size bounds and genuine orientation imply the small endpoint has
room for the preceding physical split, even if the original zero probe does not fit. -/
theorem final_large_small_endpoint_room {N p n u r : ℕ}
    (wide : 4 * p ≤ N) (hn : 2 * n ≤ p) (hp : 1 < p)
    (hu : u < n) (fit : r + u ≤ N) (far : N - u - r < r) :
    n - u + 2 ≤ r := by
  have hpp := hp
  omega

/-- One genuine smaller-endpoint triple, including both opposite current-grade products.
The products are subsequently paid by the actual positive-box descent, leaving the exact
sum of all other grades.  No missing joint value is assigned separately. -/
theorem final_large_actual_fitted_pair {X Y : ℕ → ℕ → HField}
    {N p n u r : ℕ} (F₀ : ℕ → HField)
    (skX : ∀ a b, X a b = -X b a) (skY : ∀ a b, Y a b = -Y b a)
    (pol : ∀ a ≤ N, ∀ b ≤ N, ∀ c ≤ N,
      SkewExistenceAyb.polTerm X Y a b c + SkewExistenceAyb.polTerm X Y b c a +
        SkewExistenceAyb.polTerm X Y c a b = 0)
    (vY : ∀ a b, a + b < N → Y a b = 0)
    (fitPeriod : ∀ z b, 0 < z → z ≤ n → z + (b + p) ≤ N →
      oppositeList Y N z (b + p) = oppositeList Y N z b)
    (strict : ∀ a b, a + b < N → X a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (hp : 1 < p) (pN : p ∣ N) (wide : 4 * p ≤ N) (hn : 2 * n ≤ p)
    (hu : u < n) (fit : r + u ≤ N) (far : N - u - r < r)
    (roff : ¬ p ∣ r) (soff : ¬ p ∣ r + u) (active : carrierList X N u r ≠ 0)
    (mate : ∀ a, fittedCompletion Y N p F₀ (n - u) (a + (N - r)) =
      fittedCompletion Y N p F₀ (n - u) a)
    (x0 : carrierList X N n 0 = 0) (hzero : F₀ 0 = 0)
    (base : ∀ b < p, ¬ p ∣ b → F₀ b = oppositeList Y N 0 b)
    (step : ∀ b, b + p ≤ N → ¬ p ∣ b →
      oppositeList Y N 0 (b + p) = oppositeList Y N 0 b)
    (positive : PositiveBox X (fittedCompletion Y N p F₀) N p n u) :
    ∃ j k, (N - u - r) + j + k + n = N ∧
      (j = 0 ∨ ¬ p ∣ j) ∧ (k = 0 ∨ ¬ p ∣ k) ∧
      mv (carrierList X N) (fittedCompletion Y N p F₀) n u j k = 0 ∧
      mv (carrierList X N) (fittedCompletion Y N p F₀) n u k (N - u - r) = 0 ∧
      (∑ t ∈ range u,
        triple (carrierList X N) (fittedCompletion Y N p F₀) n t (N - u - r) j k) +
      (∑ t ∈ Ico (u + 1) (n + 1),
        triple (carrierList X N) (fittedCompletion Y N p F₀) n t (N - u - r) j k) = 0 := by
  have room := final_large_small_endpoint_room wide hn hp hu fit far
  obtain ⟨j, k, hs, qoff, hj, hk⟩ := final_large_small_endpoint_pair hp pN hu.le fit room soff
  have Aq : Admissible X N (N - u - r) :=
    admissible_of_strict strict pN (by omega) (Or.inr qoff)
  have Aj : Admissible X N j := admissible_of_strict strict pN (by omega) hj
  have Ak : Admissible X N k := admissible_of_strict strict pN (by omega) hk
  have bal := final_stationary_fitted_balance F₀ skX skY pol vY fitPeriod strict (by omega) pN
    hu.le fit roff soff active hs hj hk mate x0 hzero base step
  have one := positive j k Aj Ak hj hk (by omega)
  have two := positive k (N - u - r) Ak Aq hk (Or.inr qoff) (by omega)
  rw [one, two, add_zero, add_zero] at bal
  exact ⟨j, k, hs, hj, hk, one, two, bal⟩

/-- At an actual minimum, the larger-arc residual either has small endpoint below the
current grade (so no original zero probe fits), or the fitted missing arc exceeds the
cost-orbit gcd spacing.  Earlier-period divisibility and current-period nondivisibility
are retained simultaneously. -/
theorem final_large_minimum_frequency_alternatives {X W : ℕ → ℕ → HField}
    {N p n u r d b : ℕ}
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
      (N - u - r < n - u ∨
        (N - n - r) + 1 + Nat.gcd (listPeriod (W (n - u))) u <
          listPeriod (W (n - u))) := by
  obtain ⟨du, dn, Kr, Kp, off, boundary⟩ :=
    final_frequency_minimum_fit_or_arc hp pN hu skX strict periodP periodD minimum fitCarrier
      roff soff active mate positive move
  refine ⟨du, dn, Kr, Kp, off, ?_⟩
  rcases boundary with missingZero | arc
  · exact Or.inl ((final_large_zero_fit_iff hu.le fitCarrier).mp missingZero)
  · exact Or.inr arc

/-- A nonvacuous cycle-level configuration for the unfitted-zero alternative.  It has
an odd primitive earlier `d=4` cycle, a primitive period-8 earlier cycle, and an odd
primitive current `K=10` cycle whose cost `u=8` moves.  The arithmetic realizes the
larger-carrier/smaller-endpoint geometry and the earlier-lcm constraints.  It is not a
polarized array or a coequal-pair witness. -/
theorem final_large_cycle_only_obstruction :
    ∃ (A : ZMod 4 → ℚ) (E : ZMod 8 → ℚ) (C : ZMod 10 → ℚ),
      (∀ x, A (-x) = -A x) ∧
      (∀ s, (∀ x, A (x + s) = A x) → s = 0) ∧
      (∀ x, E (7 - x) = -E x) ∧
      (∀ s, (∀ x, E (x + s) = E x) → s = 0) ∧
      (∀ x, C (5 - x) = -C x) ∧
      (∀ s, (∀ x, C (x + s) = C x) → s = 0) ∧
      (∀ x, C (x + (320 - 310 : ℕ)) = C x) ∧ C (0 + 8) ≠ C 0 ∧
      (80 : ℕ) ∣ 320 ∧ (4 : ℕ) ∣ 8 ∧ (8 : ℕ) ∣ 80 ∧ (8 : ℕ) ∣ 8 ∧
      Nat.lcm 8 10 = 40 ∧ 5 < 8 ∧ 13 < 40 ∧ 2 * 40 ≤ 80 ∧
      (10 : ℕ) ∣ 80 ∧ (10 : ℕ) ∣ 310 ∧ ¬ (10 : ℕ) ∣ 8 ∧
      ¬ (80 : ℕ) ∣ 310 ∧ ¬ (80 : ℕ) ∣ 310 + 8 ∧
      4 * 80 ≤ 320 ∧ 2 * 13 ≤ 80 ∧ 310 + 8 ≤ 320 ∧ 320 < 310 + 13 ∧
      320 - 8 - 310 = 2 ∧ 2 + 0 + 305 + 13 = 320 ∧ ¬ (80 : ℕ) ∣ 305 := by
  let A : ZMod 4 → ℚ := fun x => if x = 1 then 1 else if x = 3 then -1 else 0
  let E : ZMod 8 → ℚ := fun x =>
    if x = 0 then 1 else if x = 1 then 2 else if x = 2 then 3 else if x = 3 then 4
    else if x = 4 then -4 else if x = 5 then -3 else if x = 6 then -2 else -1
  let C : ZMod 10 → ℚ := fun x =>
    if x = 0 then 1 else if x = 1 then 2 else if x = 2 then 3 else if x = 3 then -3
    else if x = 4 then -2 else if x = 5 then -1 else if x = 6 then 4 else if x = 7 then 5
    else if x = 8 then -5 else -4
  refine ⟨A, E, C, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [A]; decide
  · dsimp [A]; decide
  · dsimp [E]; decide
  · dsimp [E]; decide
  · dsimp [C]; decide
  · dsimp [C]; decide
  · dsimp [C]; decide
  · dsimp [C]; decide
  · norm_num

/-- A separate cycle-level configuration has a genuinely fitted zero representative and
one further fitted probe, yet a larger missing current arc supports motion.  The primitive
cycle periods `4,16,10` realize the displayed earlier/current lcm arithmetic.  No array,
polarized equation or coequal pair is asserted. -/
theorem final_large_cycle_fitted_arc_obstruction :
    ∃ (A : ZMod 4 → ℚ) (E : ZMod 16 → ℚ) (C : ZMod 10 → ℚ),
      (∀ x, A (-x) = -A x) ∧
      (∀ s, (∀ x, A (x + s) = A x) → s = 0) ∧
      (∀ x, E (15 - x) = -E x) ∧
      (∀ s, (∀ x, E (x + s) = E x) → s = 0) ∧
      (∀ x, C (7 - x) = -C x) ∧
      (∀ s, (∀ x, C (x + s) = C x) → s = 0) ∧
      C (0 + 16) = C 0 ∧ C (1 + 16) = C 1 ∧ C (2 + 16) ≠ C 2 ∧
      (160 : ℕ) ∣ 640 ∧ (4 : ℕ) ∣ 16 ∧ (16 : ℕ) ∣ 160 ∧
      (16 : ℕ) ∣ 16 ∧ Nat.lcm 16 10 = 80 ∧ 3 < 16 ∧ 19 < 80 ∧ 2 * 80 ≤ 160 ∧
      (10 : ℕ) ∣ 160 ∧ (10 : ℕ) ∣ 620 ∧ ¬ (10 : ℕ) ∣ 16 ∧
      ¬ (160 : ℕ) ∣ 620 ∧ ¬ (160 : ℕ) ∣ 620 + 16 ∧
      4 * 160 ≤ 640 ∧ 2 * 19 ≤ 160 ∧ 620 + 16 ≤ 640 ∧ 620 + 19 ≤ 640 ∧
      640 - 19 - 620 = 1 ∧ 1 + 1 + Nat.gcd 10 16 < 10 ∧
      620 + 0 + 19 ≤ 640 ∧ 620 + 1 + 19 ≤ 640 ∧ 640 < 620 + 2 + 19 ∧
      640 - 16 - 620 = 4 ∧ 4 + 0 + 617 + 19 = 640 ∧ ¬ (160 : ℕ) ∣ 617 := by
  let A : ZMod 4 → ℚ := fun x => if x = 1 then 1 else if x = 3 then -1 else 0
  let E : ZMod 16 → ℚ := fun x => if x = 0 then 1 else if x = 15 then -1 else 0
  let C : ZMod 10 → ℚ := fun x =>
    if x = 0 then 1 else if x = 1 then -1 else if x = 2 then 2 else if x = 3 then 3
    else if x = 4 then -3 else if x = 5 then -2 else if x = 6 then 1 else if x = 7 then -1
    else if x = 8 then 4 else -4
  refine ⟨A, E, C, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [A]; decide
  · dsimp [A]; decide
  · dsimp [E]; decide
  · dsimp [E]; decide
  · dsimp [C]; decide
  · dsimp [C]; decide
  · dsimp [C]; decide
  · dsimp [C]; decide
  · dsimp [C]; decide
  · norm_num

end SkewExistenceAyb.CyclicPass
