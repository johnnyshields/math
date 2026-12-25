/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CyclicPass.FinalMinimumAssembly

/-!
# Orienting the minimum witness before fitting

Skewness reflects the actual carrier at a fixed cost `u`.  The two list shifts are
`r+u` and `N-r`; they need not move together.  The residual is exactly motion by `u`.
-/

namespace SkewExistenceAyb.CyclicPass

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.Coefficient SkewExistenceAyb.Layers SkewExistenceAyb.Shifted

/-- A stationary complementary shift forces the original unshifted exponent to be a
period, by the measured `p`-period and `p ∣ N`. -/
theorem final_boundary_complement_period {W : ℕ → HField} {N p r : ℕ}
    (pN : p ∣ N) (hr : r ≤ N) (perP : ∀ b, W (b + p) = W b)
    (mate : ∀ b, W (b + (N - r)) = W b) : ∀ b, W (b + r) = W b := by
  intro b
  have whole := periodic_of_dvd perP pN b
  have m := mate (b + r)
  rw [show b + r + (N - r) = b + N by omega, whole] at m
  exact m.symm

/-- If a moving shift `r+u` becomes stationary at the skew-mate shift `N-r`, then the
cost `u` itself genuinely moves the same list.  This is the exact orientation obstruction. -/
theorem final_boundary_stationary_mate_cost_moves {W : ℕ → HField} {N p r u b : ℕ}
    (pN : p ∣ N) (hr : r ≤ N) (perP : ∀ a, W (a + p) = W a)
    (mate : ∀ a, W (a + (N - r)) = W a)
    (move : W (b + (r + u)) ≠ W b) : W (b + u) ≠ W b := by
  have rper := final_boundary_complement_period pN hr perP mate
  intro h
  apply move
  have e := rper (b + u)
  rw [show b + u + r = b + (r + u) by omega] at e
  exact e.trans h

/-- A cost-period makes movement pass to the true skew-mate shift. -/
theorem final_boundary_mate_moves_of_cost_period {W : ℕ → HField} {N p r u b : ℕ}
    (pN : p ∣ N) (hr : r ≤ N) (perP : ∀ a, W (a + p) = W a)
    (cost : ∀ a, W (a + u) = W a)
    (move : W (b + (r + u)) ≠ W b) : ∃ a, W (a + (N - r)) ≠ W a := by
  by_contra h
  push Not at h
  exact (final_boundary_stationary_mate_cost_moves pN hr perP h move) (cost b)

/-- The smaller actual skew endpoint leaves room for an entire `p`-window, under the
paper's `N ≥ 4p` and `2n ≤ p`. -/
theorem final_boundary_smaller_room {N p n u r : ℕ}
    (wide : 4 * p ≤ N) (smallN : 2 * n ≤ p) (hu : u ≤ n) (fit : r + u ≤ N) :
    min r (N - u - r) + n + p ≤ N := by
  have hnu := hu
  rcases le_total r (N - u - r) with h | h
  · rw [Nat.min_eq_left h]
    omega
  · rw [Nat.min_eq_right h]
    omega

/-- Actual skew reflection of a carrier at cost `u`, including both off-`p` axes. -/
theorem final_boundary_actual_mate {X : ℕ → ℕ → HField} {N p u r : ℕ}
    (skX : ∀ a b, X a b = -X b a) (pN : p ∣ N) (fit : r + u ≤ N)
    (roff : ¬ p ∣ r) (soff : ¬ p ∣ r + u)
    (active : carrierList X N u r ≠ 0) :
    carrierList X N u (N - u - r) ≠ 0 ∧ ¬ p ∣ N - u - r ∧
      ¬ p ∣ (N - u - r) + u := by
  have m := carrier_skew_retime skX (B := N) (n := u) (u := u) (c := r) le_rfl fit
  have nz : carrierList X N u (N - u - r) ≠ 0 := by rw [m]; simpa using active
  have moff : ¬ p ∣ N - u - r := by
    have h := off_axis_box_reflect pN (b := r + u) (by omega) soff
    simpa [Nat.sub_sub, Nat.add_comm] using h
  have shoff : ¬ p ∣ (N - u - r) + u := by
    have h := off_axis_box_reflect pN (b := r) (by omega) roff
    rwa [show (N - u - r) + u = N - r by omega]
  exact ⟨nz, moff, shoff⟩

/-- Orient the actual carrier before choosing the completed-list probe.  Either the smaller
skew endpoint has a fitted moving probe and an entire `p`-window, or the mate shift is
stationary and the cost itself moves.  No preservation of movement is presumed. -/
theorem final_boundary_oriented_or_cost_motion {X W : ℕ → ℕ → HField}
    {N p n u r z b : ℕ}
    (hp : 0 < p) (pN : p ∣ N) (wide : 4 * p ≤ N) (hn : 2 * n ≤ p)
    (skX : ∀ a b, X a b = -X b a) (hu : u ≤ n) (fit : r + u ≤ N)
    (period : ∀ a, W z (a + p) = W z a)
    (roff : ¬ p ∣ r) (soff : ¬ p ∣ r + u) (active : carrierList X N u r ≠ 0)
    (move : W z (b + (r + u)) ≠ W z b) :
    (∃ q v, q = min r (N - u - r) ∧ q + n + p ≤ N ∧ v < p ∧
      carrierList X N u q ≠ 0 ∧ ¬ p ∣ q ∧ ¬ p ∣ q + u ∧
      W z (v + (q + u)) ≠ W z v ∧ q + v + n ≤ N) ∨
    (N - u - r < r ∧
      (∀ a, W z (a + (N - r)) = W z a) ∧ W z (b + u) ≠ W z b) := by
  have room := final_boundary_smaller_room wide hn hu fit
  have mate := final_boundary_actual_mate skX pN fit roff soff active
  have finish : ∀ q, q = min r (N - u - r) → carrierList X N u q ≠ 0 →
      ¬ p ∣ q → ¬ p ∣ q + u → (∃ a, W z (a + (q + u)) ≠ W z a) →
      ∃ q v, q = min r (N - u - r) ∧ q + n + p ≤ N ∧ v < p ∧
        carrierList X N u q ≠ 0 ∧ ¬ p ∣ q ∧ ¬ p ∣ q + u ∧
        W z (v + (q + u)) ≠ W z v ∧ q + v + n ≤ N := by
    intro q heq hq hqo hqs ⟨a, ha⟩
    obtain ⟨vlt, vm⟩ := final_minimum_reduce_witness hp period ha
    refine ⟨q, a % p, heq, ?_, vlt, hq, hqo, hqs, vm, ?_⟩
    · simpa [heq] using room
    · rw [heq]
      omega
  rcases le_total r (N - u - r) with near | far
  · left
    exact finish r (Nat.min_eq_left near).symm active roff soff ⟨b, move⟩
  · by_cases mm : ∃ a, W z (a + (N - r)) ≠ W z a
    · left
      have mm' : ∃ a, W z (a + ((N - u - r) + u)) ≠ W z a := by
        simpa [show (N - u - r) + u = N - r by omega] using mm
      exact finish (N - u - r) (Nat.min_eq_right far).symm mate.1 mate.2.1 mate.2.2 mm'
    · right
      have stationary : ∀ a, W z (a + (N - r)) = W z a := by
        intro a
        by_contra h
        exact mm ⟨a, h⟩
      have farStrict : N - u - r < r := by
        by_contra h
        have he : N - r = r + u := by omega
        apply mm
        exact ⟨b, by simpa [he] using move⟩
      refine ⟨farStrict, stationary, ?_⟩
      exact final_boundary_stationary_mate_cost_moves pN (by omega) period stationary move

/-- After true skew orientation, both short-fit alternatives are ruled out whenever
movement transfers to the smaller endpoint.  Otherwise the exact residual is a moving
cost `u` with stationary mate shift. -/
theorem final_boundary_minimum_or_cost_motion {X W : ℕ → ℕ → HField}
    {N p n d D : ℕ}
    (hp : 0 < p) (pN : p ∣ N) (wide : 4 * p ≤ N) (hn : 2 * n ≤ p)
    (hd : 0 < d) (h2 : 2 * d ≤ p) (Dp : D ≤ p)
    (skX : ∀ a b, X a b = -X b a)
    (strict : ∀ a b, a + b < N → X a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (periodP : ∀ z a, W z (a + p) = W z a)
    (periodD : ∀ a, W 0 (a + d) = W 0 a) (zero : W 0 0 = 0)
    (B : ZMod d → HField) (odd : ∀ x, B (-x) = -B x)
    (least : ∀ s, (∀ x, B (x + s) = B x) → s = 0)
    (initial : ∀ a, 0 < a → a < d → W 0 a = B a)
    (inBox : ∀ u r, u ≤ n → carrierList X N u r ≠ 0 → ¬ p ∣ r → ¬ p ∣ r + u →
      r + u ≤ N)
    (witness : WeightWitness (carrierList X N) W p n)
    (positive : ∀ u < n, PositiveBox X W N p n u)
    (regular : ∀ c v, ¬ d ∣ c → ¬ p ∣ c → ¬ p ∣ v → c + v + n ≤ N →
      carrierList X N n c ≠ 0 → W 0 v = W 0 (v + c + n)) :
    (∃ q, 0 < q ∧ d ∣ q ∧ ¬ p ∣ q ∧ ¬ d ∣ q + n ∧
      carrierList X N n q ≠ 0 ∧ q + n + D ≤ N) ∨
    (∃ u r b, u ≤ n ∧ r + u ≤ N ∧ N - u - r < r ∧
      carrierList X N u r ≠ 0 ∧ ¬ p ∣ r ∧ ¬ p ∣ r + u ∧
      W (n - u) (b + (r + u)) ≠ W (n - u) b ∧
      (∀ a, W (n - u) (a + (N - r)) = W (n - u) a) ∧
      W (n - u) (b + u) ≠ W (n - u) b) := by
  obtain ⟨u, r, z, b, active, roff, soff, move, weight⟩ := witness
  have hu : u ≤ n := by omega
  have fit : r + u ≤ N := inBox u r hu active roff soff
  have he : z = n - u := by omega
  subst z
  rcases final_boundary_oriented_or_cost_motion hp pN wide hn skX hu fit (periodP (n - u))
      roff soff active move with oriented | residual
  · obtain ⟨q, v, _, room, vlt, qactive, qoff, qsoff, qmove, qfit⟩ := oriented
    by_cases hz : u = n
    swap
    · have hu' : u < n := by omega
      have voff : v = 0 ∨ ¬ p ∣ v := by
        by_cases vz : v = 0
        · exact Or.inl vz
        · exact Or.inr (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero vz) vlt)
      have Aq : Admissible X N q := admissible_of_strict strict pN (by omega) (Or.inr qoff)
      have Av : Admissible X N v := admissible_of_strict strict pN (by omega) voff
      have prod := positive u hu' q v Aq Av (Or.inr qoff) voff qfit
      unfold mv at prod
      have hdiff : W (n - u) v - W (n - u) (v + q + u) ≠ 0 := by
        apply sub_ne_zero.mpr
        intro e
        apply qmove
        simpa [Nat.add_assoc] using e.symm
      exact (mul_ne_zero qactive hdiff prod).elim
    subst u
    simp only [Nat.sub_self] at qmove
    have qfitD : q + n + d ≤ N := by omega
    obtain ⟨q0, qd, qs, _⟩ :=
      final_minimum_grade_zero_mixed hd h2 periodD zero B odd least initial regular qoff qactive
        qfitD qmove
    exact Or.inl ⟨q, q0, qd, qoff, qs, qactive, by omega⟩
  · exact Or.inr ⟨u, r, b, hu, fit, residual.1, active, roff, soff, move,
      residual.2.1, residual.2.2⟩

/-- At grade zero, a stationary skew-mate shift makes the original carrier index a `d`-multiple;
a moving cost then makes the mixed shift genuinely off `d`. -/
theorem final_boundary_grade_zero_stationary {W : ℕ → ℕ → HField} {N p n d r b : ℕ}
    (pN : p ∣ N) (fit : r + n ≤ N)
    (periodP : ∀ a, W 0 (a + p) = W 0 a) (periodD : listPeriod (W 0) = d)
    (stationary : ∀ a, W 0 (a + (N - r)) = W 0 a)
    (costMove : W 0 (b + n) ≠ W 0 b) :
    d ∣ r ∧ ¬ d ∣ r + n := by
  have rper := final_boundary_complement_period pN (by omega) periodP stationary
  have rd : d ∣ r := by
    rw [← periodD]
    exact listPeriod_dvd (W 0) rper
  have offn : ¬ d ∣ n := by
    intro h
    have perD : ∀ a, W 0 (a + d) = W 0 a := fun a => by
      simpa [periodD] using listPeriod_periodic (W 0) a
    exact costMove (periodic_of_dvd perD h b)
  have shift : ¬ d ∣ r + n := by
    intro h
    apply offn
    have z := Nat.dvd_sub h rd
    simpa using z
  exact ⟨rd, shift⟩

/-- At the orientation obstruction, the minimum forces the cost onto every *earlier* period,
but the current positive-grade list does not have the cost as a period.  Thus identifying
these two period statements would be an additional, generally nontrivial implication. -/
theorem final_boundary_obstruction_period_gap {X W : ℕ → ℕ → HField}
    {N p n u r b : ℕ}
    (skX : ∀ a b, X a b = -X b a) (pN : p ∣ N)
    (periodP : ∀ z a, W z (a + p) = W z a)
    (hm : MinWeight (carrierList X N) W n p) (hu : u < n)
    (fit : r + u ≤ N) (roff : ¬ p ∣ r) (soff : ¬ p ∣ r + u)
    (active : carrierList X N u r ≠ 0)
    (costMove : W (n - u) (b + u) ≠ W (n - u) b) :
    periodLCM (fun z => listPeriod (W z)) (n - u) ∣ u ∧
      ¬ listPeriod (W (n - u)) ∣ u := by
  have divP : periodLCM (fun z => listPeriod (W z)) (n - u) ∣ p :=
    actual_periodLCM_dvd W (n - u) p (fun z _ => periodP z)
  have axes := carrier_two_axes skX pN divP hm rfl hu.le fit roff soff active
  refine ⟨axes.2, ?_⟩
  intro h
  exact costMove (periodic_of_dvd (listPeriod_periodic (W (n - u))) h b)

/-- The failure of oriented movement cannot occur at cost zero. -/
theorem final_boundary_cost_motion_positive {W : ℕ → ℕ → HField} {n u b : ℕ}
    (move : W (n - u) (b + u) ≠ W (n - u) b) : 0 < u := by
  by_contra h
  have e : u = 0 := by omega
  subst u
  simp at move

/-- The fitted minimum has only the two genuine residuals: at positive grade the mate may
be stationary while the cost moves, or at grade zero an actual mixed carrier may have
remaining width below `D`.  The ordinary positive and private short-fit failures have been
eliminated by orienting before choosing the probe. -/
theorem final_boundary_fitted_cost_or_short_mixed
    {X Y : ℕ → ℕ → HField} {N p n d D : ℕ} (F₀ : ℕ → HField)
    (skX : ∀ a b, X a b = -X b a) (skY : ∀ a b, Y a b = -Y b a)
    (pol : ∀ a ≤ N, ∀ b ≤ N, ∀ c ≤ N,
      SkewExistenceAyb.polTerm X Y a b c + SkewExistenceAyb.polTerm X Y b c a +
        SkewExistenceAyb.polTerm X Y c a b = 0)
    (vY : ∀ a b, a + b < N → Y a b = 0)
    (fitPeriod : ∀ z b, 0 < z → z ≤ n → z + (b + p) ≤ N →
      oppositeList Y N z (b + p) = oppositeList Y N z b)
    (strict : ∀ a b, a + b < N → X a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (pN : p ∣ N) (wide : 4 * p ≤ N) (hn : 2 * n ≤ p)
    (hd : 0 < d) (h2 : 2 * d ≤ p) (hdp : d ∣ p) (dD : d ≤ D) (Dp : D ≤ p)
    (periodD : listPeriod (fittedCompletion Y N p F₀ 0) = d)
    (small : ∀ a, 0 < a → a < d → ¬ d ∣ a + n → carrierList X N n a = 0)
    (B : ZMod d → HField) (odd : ∀ x, B (-x) = -B x)
    (least : ∀ s, (∀ x, B (x + s) = B x) → s = 0)
    (initial : ∀ a, 0 < a → a < d → fittedCompletion Y N p F₀ 0 a = B a)
    (refl : Reflect (fittedCompletion Y N p F₀) N)
    (x0 : carrierList X N n 0 = 0) (hzero : F₀ 0 = 0)
    (base : ∀ b < p, ¬ p ∣ b → F₀ b = oppositeList Y N 0 b)
    (step : ∀ b, b + p ≤ N → ¬ p ∣ b →
      oppositeList Y N 0 (b + p) = oppositeList Y N 0 b)
    (positive : ∀ u < n, PositiveBox X (fittedCompletion Y N p F₀) N p n u)
    (inBox : ∀ u r, u ≤ n → carrierList X N u r ≠ 0 → ¬ p ∣ r → ¬ p ∣ r + u →
      r + u ≤ N)
    (witness : WeightWitness (carrierList X N) (fittedCompletion Y N p F₀) p n)
    (minimum : MinWeight (carrierList X N) (fittedCompletion Y N p F₀) n p) :
    (∃ u r b, 0 < u ∧ u < n ∧ r + u ≤ N ∧ N - u - r < r ∧
      carrierList X N u r ≠ 0 ∧ ¬ p ∣ r ∧ ¬ p ∣ r + u ∧
      fittedCompletion Y N p F₀ (n - u) (b + (r + u)) ≠
        fittedCompletion Y N p F₀ (n - u) b ∧
      (∀ a, fittedCompletion Y N p F₀ (n - u) (a + (N - r)) =
        fittedCompletion Y N p F₀ (n - u) a) ∧
      fittedCompletion Y N p F₀ (n - u) (b + u) ≠ fittedCompletion Y N p F₀ (n - u) b ∧
      periodLCM (fun z => listPeriod (fittedCompletion Y N p F₀ z)) (n - u) ∣ u ∧
      ¬ listPeriod (fittedCompletion Y N p F₀ (n - u)) ∣ u) ∨
    (∃ r, 0 < r ∧ d ∣ r ∧ ¬ p ∣ r ∧ ¬ d ∣ r + n ∧
      carrierList X N n r ≠ 0 ∧ r + n ≤ N ∧ N < r + n + D) := by
  let W := fittedCompletion Y N p F₀
  have hp : 0 < p := by omega
  have pD : ∀ b, W 0 (b + d) = W 0 b := fun b => by
    simpa [W, periodD] using listPeriod_periodic (fittedCompletion Y N p F₀ 0) b
  have zero : W 0 0 = 0 := by simp [W, fittedCompletion, hzero]
  have regular := final_regular_fitted_no_moving F₀ skX skY pol vY fitPeriod strict pN hd h2 hdp
    periodD small B odd least initial refl x0 hzero base step positive
  have outcome := final_boundary_minimum_or_cost_motion hp pN wide hn hd h2 Dp skX strict
    (fittedCompletion_periodic Y N p F₀) pD zero B odd least initial inBox witness positive regular
  rcases outcome with ⟨q, q0, qd, qp, qs, qa, qwidth⟩ |
      ⟨u, r, b, hu, fit, near, active, roff, soff, move, stationary, costMove⟩
  · exact (final_mixed_fitted_of_regular F₀ skX skY pol vY fitPeriod strict pN hd h2 hdp
      periodD small q0 qd qp (by omega) (by omega) dD qs qa B odd least initial refl
      x0 hzero base step positive).elim
  · have u0 : 0 < u := final_boundary_cost_motion_positive costMove
    by_cases un : u = n
    swap
    · have gap := final_boundary_obstruction_period_gap skX pN (fittedCompletion_periodic Y N p F₀)
        minimum (show u < n by omega) fit roff soff active costMove
      exact Or.inl ⟨u, r, b, u0, by omega, fit, near, active, roff, soff, move,
        stationary, costMove, gap.1, gap.2⟩
    subst u
    simp only [Nat.sub_self] at stationary costMove
    have rdShift := final_boundary_grade_zero_stationary pN fit
      (fittedCompletion_periodic Y N p F₀ 0) periodD stationary costMove
    have r0 : 0 < r := by
      by_contra h
      have : r = 0 := by omega
      subst r
      exact roff (dvd_zero _)
    by_cases width : r + n + D ≤ N
    · exact (final_mixed_fitted_of_regular F₀ skX skY pol vY fitPeriod strict pN hd h2 hdp
        periodD small r0 rdShift.1 roff fit (by omega) dD rdShift.2 active B odd least initial refl
        x0 hzero base step positive).elim
    · exact Or.inr ⟨r, r0, rdShift.1, roff, rdShift.2, active, fit, by omega⟩

/-- A finite periodic list can exhibit the orientation obstruction: with `N=16`, `p=4`,
`r=14`, `u=1`, the original shift moves while the true mate shift is stationary.  This is
only a list-level example, not a coequal-pair witness. -/
theorem final_boundary_orientation_list_example :
    ∃ f : ℕ → ℚ,
      (∀ b, f (b + 4) = f b) ∧ (∀ b, f (b + (16 - 14)) = f b) ∧
      f (0 + (14 + 1)) ≠ f 0 ∧ f (0 + 1) ≠ f 0 ∧
      14 + 1 ≤ 16 ∧ 16 - 1 - 14 < 14 := by
  refine ⟨fun b => ((b % 2 : ℕ) : ℚ), ?_, ?_, ?_, ?_, by norm_num, by norm_num⟩
  · intro b
    simp [Nat.add_mod]
  · intro b
    simp
  · norm_num
  · norm_num

end SkewExistenceAyb.CyclicPass
