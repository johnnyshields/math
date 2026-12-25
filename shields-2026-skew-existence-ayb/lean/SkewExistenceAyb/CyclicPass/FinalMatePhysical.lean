/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CyclicPass.FinalMateFrequency

/-!
# Two actual smaller-endpoint placements

Both triples fit before the real end.  A measured `p`-step moves the two private arguments
in opposite directions; the carrier differences are retained rather than assumed periodic.
-/

namespace SkewExistenceAyb.CyclicPass

open Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.Coefficient SkewExistenceAyb.Layers SkewExistenceAyb.Shifted

/-- The larger-carrier orientation leaves room for two true placements at a `p`-step. -/
theorem final_physical_two_placement_room {N p n u r : ℕ}
    (wide : 4 * p ≤ N) (hn : 2 * n ≤ p) (hu0 : 0 < u) (hu : u < n)
    (fit : r + u ≤ N) (far : N - u - r < r) :
    4 ≤ p ∧ p + 3 ≤ r - (n - u) := by omega

/-- Construct two physical triples with the same actual smaller endpoint.  All four moving
arguments are positive and off the `p`-axis; no literal joint value is needed. -/
theorem final_physical_two_placements {N p n u r : ℕ}
    (pN : p ∣ N) (wide : 4 * p ≤ N) (hn : 2 * n ≤ p) (hu0 : 0 < u) (hu : u < n)
    (fit : r + u ≤ N) (far : N - u - r < r) (soff : ¬ p ∣ r + u) :
    ∃ j k, 0 < j ∧ j ≤ 2 ∧ p < k ∧
      (N - u - r) + j + k + n = N ∧
      ¬ p ∣ N - u - r ∧ ¬ p ∣ j ∧ ¬ p ∣ k ∧
      ¬ p ∣ j + p ∧ ¬ p ∣ k - p ∧
      (N - u - r) + (j + p) + (k - p) + n = N := by
  obtain ⟨p4, room⟩ := final_physical_two_placement_room wide hn hu0 hu fit far
  let S := r - (n - u)
  have qoff : ¬ p ∣ N - u - r := by
    have h := off_axis_box_reflect pN (b := r + u) (by omega) soff
    simpa [Nat.sub_sub, Nat.add_comm] using h
  have choose : ∃ j, 0 < j ∧ j ≤ 2 ∧ ¬ p ∣ j ∧ ¬ p ∣ S - j := by
    by_cases h1 : ¬ p ∣ S - 1
    · exact ⟨1, by omega, by omega, Nat.not_dvd_of_pos_of_lt (by omega) (by omega), h1⟩
    · have hdiv : p ∣ S - 1 := not_not.mp h1
      have h2 : ¬ p ∣ S - 2 := by
        intro h
        have one : p ∣ 1 := by
          have d := Nat.dvd_sub hdiv h
          have e : S - 1 - (S - 2) = 1 := by dsimp [S]; omega
          rwa [e] at d
        exact (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)) one
      exact ⟨2, by omega, by omega, Nat.not_dvd_of_pos_of_lt (by omega) (by omega), h2⟩
  obtain ⟨j, j0, j2, jp, kp⟩ := choose
  let k := S - j
  have pk : p < k := by dsimp [k, S]; omega
  have jP : ¬ p ∣ j + p := by simpa using jp
  have kP : ¬ p ∣ k - p := by
    intro h
    apply kp
    have d := dvd_add h (dvd_refl p)
    rwa [Nat.sub_add_cancel (by omega : p ≤ k)] at d
  refine ⟨j, k, j0, j2, pk, ?_, qoff, jp, kp, jP, kP, ?_⟩ <;> dsimp [k, S] <;> omega

/-- At a positive-grade minimum the true small skew endpoint lies on the leading `d`-grid.
Only the **earlier** lcm is used; no period of the current grade is inferred. -/
theorem final_physical_small_endpoint_on_d {X W : ℕ → ℕ → HField}
    {N p n u r d : ℕ} (skX : ∀ a b, X a b = -X b a) (pN : p ∣ N) (hdp : d ∣ p)
    (periodP : ∀ z a, W z (a + p) = W z a) (periodD : listPeriod (W 0) = d)
    (minimum : MinWeight (carrierList X N) W n p) (hu : u < n) (fit : r + u ≤ N)
    (roff : ¬ p ∣ r) (soff : ¬ p ∣ r + u) (active : carrierList X N u r ≠ 0) :
    d ∣ N - u - r := by
  have Lp : periodLCM (fun z => listPeriod (W z)) (n - u) ∣ p :=
    actual_periodLCM_dvd W (n - u) p (fun z _ => periodP z)
  have axes := carrier_two_axes skX pN Lp minimum rfl hu.le fit roff soff active
  have dL : d ∣ periodLCM (fun z => listPeriod (W z)) (n - u) := by
    rw [← periodD]
    exact period_dvd_periodLCM _ (z := n - u) (v := 0) (by omega)
  exact Nat.dvd_sub (Nat.dvd_sub (hdp.trans pN) (dL.trans axes.2)) (dL.trans axes.1)

/-- At one grade, opposite `p`-shifts cancel the common small-endpoint leg exactly.  The two
actual carrier differences remain; no carrier periodicity is assumed. -/
theorem final_physical_two_placement_grade {K : Type*} [Field K]
    (x W : ℕ → ℕ → K) {n t p q j k : ℕ} (pk : p ≤ k)
    (period : ∀ z a, W z (a + p) = W z a) :
    triple x W n t q (j + p) (k - p) - triple x W n t q j k =
      (x t (j + p) - x t j) * (W (n - t) k - W (n - t) (k + j + t)) +
      (x t (k - p) - x t k) * (W (n - t) q - W (n - t) (q + k + t)) := by
  have hj : W (n - t) (j + p) = W (n - t) j := period _ _
  have hjq : W (n - t) (j + p + q + t) = W (n - t) (j + q + t) := by
    rw [show j + p + q + t = (j + q + t) + p by omega, period]
  have hk : W (n - t) (k - p) = W (n - t) k := by
    have e := period (n - t) (k - p)
    rw [Nat.sub_add_cancel pk] at e
    exact e.symm
  have hkq : W (n - t) (q + (k - p) + t) = W (n - t) (q + k + t) := by
    have e := period (n - t) (q + (k - p) + t)
    rw [show q + (k - p) + t + p = q + k + t by omega] at e
    exact e.symm
  unfold triple mv
  rw [hj, hjq, hk, show k - p + (j + p) + t = k + j + t by omega, hkq]
  ring

/-- Comparing the full sums preserves every grade and leaves exactly the two physical
carrier-difference terms.  Any cancellation or a new period must still be proved. -/
theorem final_physical_intergrade_of_two_equations {K : Type*} [Field K]
    (x W : ℕ → ℕ → K) {n p q j k : ℕ} (pk : p ≤ k)
    (period : ∀ z a, W z (a + p) = W z a)
    (first : cycSum x W n q j k = 0)
    (second : cycSum x W n q (j + p) (k - p) = 0) :
    ∑ t ∈ range (n + 1),
      ((x t (j + p) - x t j) * (W (n - t) k - W (n - t) (k + j + t)) +
       (x t (k - p) - x t k) * (W (n - t) q - W (n - t) (q + k + t))) = 0 := by
  have e : (∑ t ∈ range (n + 1),
      ((x t (j + p) - x t j) * (W (n - t) k - W (n - t) (k + j + t)) +
       (x t (k - p) - x t k) * (W (n - t) q - W (n - t) (q + k + t)))) =
      cycSum x W n q (j + p) (k - p) - cycSum x W n q j k := by
    unfold cycSum
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro t ht
    exact (final_physical_two_placement_grade x W pk period).symm
  rw [e, second, first, sub_self]

/-- Both physically constructed `p`-separated triples satisfy the full fitted equation.
At every positive grade, both retained carrier-difference products vanish separately by
the established physical descent.  Their remaining grade-zero sum is stated explicitly. -/
theorem final_physical_actual_two_histories {X Y : ℕ → ℕ → HField}
    {N p n u r : ℕ} (F₀ : ℕ → HField)
    (skX : ∀ a b, X a b = -X b a) (skY : ∀ a b, Y a b = -Y b a)
    (pol : ∀ a ≤ N, ∀ b ≤ N, ∀ c ≤ N,
      SkewExistenceAyb.polTerm X Y a b c + SkewExistenceAyb.polTerm X Y b c a +
        SkewExistenceAyb.polTerm X Y c a b = 0)
    (vY : ∀ a b, a + b < N → Y a b = 0)
    (fitPeriod : ∀ z b, 0 < z → z ≤ n → z + (b + p) ≤ N →
      oppositeList Y N z (b + p) = oppositeList Y N z b)
    (strict : ∀ a b, a + b < N → X a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (pN : p ∣ N) (wide : 4 * p ≤ N) (hn : 2 * n ≤ p)
    (hu0 : 0 < u) (hu : u < n) (fit : r + u ≤ N) (far : N - u - r < r)
    (soff : ¬ p ∣ r + u)
    (x0 : carrierList X N n 0 = 0) (hzero : F₀ 0 = 0)
    (base : ∀ b < p, ¬ p ∣ b → F₀ b = oppositeList Y N 0 b)
    (step : ∀ b, b + p ≤ N → ¬ p ∣ b →
      oppositeList Y N 0 (b + p) = oppositeList Y N 0 b)
    (positive : ∀ t < n, PositiveBox X (fittedCompletion Y N p F₀) N p n t) :
    ∃ j k, 0 < j ∧ j ≤ 2 ∧ p < k ∧
      (N - u - r) + j + k + n = N ∧
      ¬ p ∣ N - u - r ∧ ¬ p ∣ j ∧ ¬ p ∣ k ∧ ¬ p ∣ j + p ∧ ¬ p ∣ k - p ∧
      (∀ t < n,
        (carrierList X N t (j + p) - carrierList X N t j) *
          (fittedCompletion Y N p F₀ (n - t) k -
            fittedCompletion Y N p F₀ (n - t) (k + j + t)) = 0 ∧
        (carrierList X N t (k - p) - carrierList X N t k) *
          (fittedCompletion Y N p F₀ (n - t) (N - u - r) -
            fittedCompletion Y N p F₀ (n - t) ((N - u - r) + k + t)) = 0) ∧
      (carrierList X N n (j + p) - carrierList X N n j) *
        (fittedCompletion Y N p F₀ 0 k -
          fittedCompletion Y N p F₀ 0 (k + j + n)) +
      (carrierList X N n (k - p) - carrierList X N n k) *
        (fittedCompletion Y N p F₀ 0 (N - u - r) -
          fittedCompletion Y N p F₀ 0 ((N - u - r) + k + n)) = 0 := by
  have hp : 0 < p := by omega
  obtain ⟨j, k, j0, j2, pk, hs, qoff, jp, kp, jP, kP, hs'⟩ :=
    final_physical_two_placements pN wide hn hu0 hu fit far soff
  let q := N - u - r
  let x := carrierList X N
  let W := fittedCompletion Y N p F₀
  have Aq : Admissible X N q := admissible_of_strict strict pN (by dsimp [q]; omega) (Or.inr qoff)
  have Aj : Admissible X N j := admissible_of_strict strict pN (by omega) (Or.inr jp)
  have Ak : Admissible X N k := admissible_of_strict strict pN (by omega) (Or.inr kp)
  have Aj' : Admissible X N (j + p) := admissible_of_strict strict pN (by omega) (Or.inr jP)
  have Ak' : Admissible X N (k - p) := admissible_of_strict strict pN (by omega) (Or.inr kP)
  have privateRead := fittedCompletion_private F₀ hp base step
  have caps := fittedCompletion_caps (Y := Y) F₀ pN hzero
  have paired₁ := paired_zero_from_private skX skY pN hs x0 (Or.inr qoff) (Or.inr jp)
    (Or.inr kp) privateRead caps
  have paired₂ := paired_zero_from_private skX skY pN hs' x0 (Or.inr qoff) (Or.inr jP)
    (Or.inr kP) privateRead caps
  have eq₁ : cycSum x W n q j k = 0 :=
    fitted_box_equation skX pol vY hs Aq Aj Ak (fittedCompletion_agrees F₀ fitPeriod) paired₁
  have eq₂ : cycSum x W n q (j + p) (k - p) = 0 :=
    fitted_box_equation skX pol vY hs' Aq Aj' Ak' (fittedCompletion_agrees F₀ fitPeriod) paired₂
  have per : ∀ z a, W z (a + p) = W z a := fittedCompletion_periodic Y N p F₀
  have histories : ∀ t < n,
      (x t (j + p) - x t j) * (W (n - t) k - W (n - t) (k + j + t)) = 0 ∧
      (x t (k - p) - x t k) * (W (n - t) q - W (n - t) (q + k + t)) = 0 := by
    intro t ht
    have a := positive t ht (j + p) (k - p) Aj' Ak' (Or.inr jP) (Or.inr kP) (by omega)
    have b := positive t ht j k Aj Ak (Or.inr jp) (Or.inr kp) (by omega)
    have c := positive t ht (k - p) q Ak' Aq (Or.inr kP) (Or.inr qoff) (by dsimp [q]; omega)
    have e := positive t ht k q Ak Aq (Or.inr kp) (Or.inr qoff) (by dsimp [q]; omega)
    have wk : W (n - t) (k - p) = W (n - t) k := by
      have z := per (n - t) (k - p)
      rw [Nat.sub_add_cancel (by omega : p ≤ k)] at z
      exact z.symm
    have wq : W (n - t) (q + (k - p) + t) = W (n - t) (q + k + t) := by
      have z := per (n - t) (q + (k - p) + t)
      rw [show q + (k - p) + t + p = q + k + t by omega] at z
      exact z.symm
    dsimp [W] at wk wq
    unfold mv at a b c e
    rw [wk, show k - p + (j + p) + t = k + j + t by omega] at a
    rw [wq] at c
    constructor
    · dsimp [x, W]
      linear_combination a - b
    · dsimp [x, W]
      linear_combination c - e
  have full := final_physical_intergrade_of_two_equations x W (by omega : p ≤ k) per eq₁ eq₂
  have histSum : (∑ t ∈ range n,
      ((x t (j + p) - x t j) * (W (n - t) k - W (n - t) (k + j + t)) +
       (x t (k - p) - x t k) * (W (n - t) q - W (n - t) (q + k + t)))) = 0 := by
    apply sum_eq_zero
    intro t ht
    have z := histories t (mem_range.mp ht)
    rw [z.1, z.2, add_zero]
  rw [sum_range_succ, histSum, zero_add, Nat.sub_self] at full
  exact ⟨j, k, j0, j2, pk, hs, qoff, jp, kp, jP, kP, histories, full⟩

/-- On the terminal grade, true skewness and reflection rewrite the remaining two-term
history balance as one relation between actual `p`-increments of the carrier at `j` and
`q+j`.  No individual carrier increment is assumed to vanish. -/
theorem final_physical_terminal_skew_row {X W : ℕ → ℕ → HField} {N p n q j k : ℕ}
    (skX : ∀ a b, X a b = -X b a) (refl : Reflect W N)
    (hs : q + j + k + n = N) (pk : p ≤ k)
    (row :
      (carrierList X N n (j + p) - carrierList X N n j) *
        (W 0 k - W 0 (k + j + n)) +
      (carrierList X N n (k - p) - carrierList X N n k) *
        (W 0 q - W 0 (q + k + n)) = 0) :
    (carrierList X N n (j + p) - carrierList X N n j) * (W 0 k + W 0 q) -
      (carrierList X N n (q + j + p) - carrierList X N n (q + j)) *
        (W 0 q + W 0 j) = 0 := by
  have refQ := refl 0 q (by omega)
  have refJ := refl 0 j (by omega)
  simp only [Nat.sub_zero] at refQ refJ
  have mateK := carrier_skew_retime skX (B := N) (n := n) (u := n) (c := q + j)
    le_rfl (by omega)
  have mateKP := carrier_skew_retime skX (B := N) (n := n) (u := n) (c := q + j + p)
    le_rfl (by omega)
  have km : carrierList X N n k = -carrierList X N n (q + j) := by
    simpa [show N - n - (q + j) = k by omega] using mateK
  have kpm : carrierList X N n (k - p) = -carrierList X N n (q + j + p) := by
    simpa [show N - n - (q + j + p) = k - p by omega] using mateKP
  rw [show k + j + n = N - q by omega, show q + k + n = N - j by omega, km, kpm] at row
  linear_combination row + (carrierList X N n (j + p) - carrierList X N n j) * refQ
    - (carrierList X N n (q + j + p) - carrierList X N n (q + j)) * refJ

/-- The genuine `d`-grid zero at the small endpoint reduces the terminal two-placement row
to a weighted equality between carrier increments at `j` and `q+j`. -/
theorem final_physical_terminal_row_on_grid {X W : ℕ → ℕ → HField} {N p n d q j k : ℕ}
    (skX : ∀ a b, X a b = -X b a) (refl : Reflect W N)
    (periodD : listPeriod (W 0) = d) (zero : W 0 0 = 0) (qd : d ∣ q)
    (hs : q + j + k + n = N) (pk : p ≤ k)
    (row :
      (carrierList X N n (j + p) - carrierList X N n j) *
        (W 0 k - W 0 (k + j + n)) +
      (carrierList X N n (k - p) - carrierList X N n k) *
        (W 0 q - W 0 (q + k + n)) = 0) :
    (carrierList X N n (j + p) - carrierList X N n j) * W 0 k =
      (carrierList X N n (q + j + p) - carrierList X N n (q + j)) * W 0 j := by
  have per : ∀ a, W 0 (a + d) = W 0 a := fun a => by
    simpa [periodD] using listPeriod_periodic (W 0) a
  have wq : W 0 q = 0 := by
    have e := periodic_of_dvd per qd 0
    simpa [zero] using e
  have e := final_physical_terminal_skew_row skX refl hs pk row
  rw [wq, add_zero, zero_add, sub_eq_zero] at e
  exact e

/-- The completed `d`-grid value at a physically private site is the genuine raw opposite
entry there.  The equality is not applied on a shared `p`-axis. -/
theorem final_physical_true_private_grid_zero {Y : ℕ → ℕ → HField} {N p d q : ℕ}
    (F₀ : ℕ → HField) (hp : 0 < p)
    (periodD : listPeriod (fittedCompletion Y N p F₀ 0) = d) (zero : F₀ 0 = 0)
    (qd : d ∣ q) (qN : q ≤ N) (qoff : ¬ p ∣ q)
    (base : ∀ b < p, ¬ p ∣ b → F₀ b = oppositeList Y N 0 b)
    (step : ∀ b, b + p ≤ N → ¬ p ∣ b →
      oppositeList Y N 0 (b + p) = oppositeList Y N 0 b) :
    oppositeList Y N 0 q = 0 := by
  have per : ∀ a, fittedCompletion Y N p F₀ 0 (a + d) = fittedCompletion Y N p F₀ 0 a :=
    fun a => by simpa [periodD] using listPeriod_periodic (fittedCompletion Y N p F₀ 0) a
  have zero' : fittedCompletion Y N p F₀ 0 0 = 0 := by simp [fittedCompletion, zero]
  have z := periodic_of_dvd per qd 0
  simp only [zero_add] at z
  have actual := fittedCompletion_private F₀ hp base step q qN qoff
  rw [← actual, z, zero']

/-- On a genuine weighted row, a verified initial carrier step propagates to the translated
carrier only when the actual leading multiplier is nonzero. -/
theorem final_physical_terminal_step_of_initial {X W : ℕ → ℕ → HField}
    {N p n q j k : ℕ}
    (row : (carrierList X N n (j + p) - carrierList X N n j) * W 0 k =
      (carrierList X N n (q + j + p) - carrierList X N n (q + j)) * W 0 j)
    (initialStep : carrierList X N n (j + p) = carrierList X N n j)
    (level : W 0 j ≠ 0) :
    carrierList X N n (q + j + p) = carrierList X N n (q + j) := by
  rw [initialStep, sub_self, zero_mul] at row
  exact sub_eq_zero.mp ((mul_eq_zero.mp row.symm).resolve_right level)

/-- The two physical placements at a genuine positive-grade minimum give a terminal
carrier-increment row on the actual leading `d`-grid.  All earlier histories are retained
and then paid individually before the terminal equation is extracted. -/
theorem final_physical_minimum_increment_row {X Y : ℕ → ℕ → HField}
    {N p n u r d : ℕ} (F₀ : ℕ → HField)
    (skX : ∀ a b, X a b = -X b a) (skY : ∀ a b, Y a b = -Y b a)
    (pol : ∀ a ≤ N, ∀ b ≤ N, ∀ c ≤ N,
      SkewExistenceAyb.polTerm X Y a b c + SkewExistenceAyb.polTerm X Y b c a +
        SkewExistenceAyb.polTerm X Y c a b = 0)
    (vY : ∀ a b, a + b < N → Y a b = 0)
    (fitPeriod : ∀ z b, 0 < z → z ≤ n → z + (b + p) ≤ N →
      oppositeList Y N z (b + p) = oppositeList Y N z b)
    (strict : ∀ a b, a + b < N → X a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (pN : p ∣ N) (wide : 4 * p ≤ N) (hn : 2 * n ≤ p)
    (hu0 : 0 < u) (hu : u < n) (fit : r + u ≤ N) (far : N - u - r < r)
    (hdp : d ∣ p) (periodD : listPeriod (fittedCompletion Y N p F₀ 0) = d)
    (minimum : MinWeight (carrierList X N) (fittedCompletion Y N p F₀) n p)
    (roff : ¬ p ∣ r) (soff : ¬ p ∣ r + u) (active : carrierList X N u r ≠ 0)
    (refl : Reflect (fittedCompletion Y N p F₀) N)
    (x0 : carrierList X N n 0 = 0) (hzero : F₀ 0 = 0)
    (base : ∀ b < p, ¬ p ∣ b → F₀ b = oppositeList Y N 0 b)
    (step : ∀ b, b + p ≤ N → ¬ p ∣ b →
      oppositeList Y N 0 (b + p) = oppositeList Y N 0 b)
    (positive : ∀ t < n, PositiveBox X (fittedCompletion Y N p F₀) N p n t) :
    ∃ j k, 0 < j ∧ j ≤ 2 ∧ p < k ∧
      (N - u - r) + j + k + n = N ∧ d ∣ N - u - r ∧
      ¬ p ∣ N - u - r ∧ ¬ p ∣ j ∧ ¬ p ∣ k ∧ ¬ p ∣ j + p ∧ ¬ p ∣ k - p ∧
      oppositeList Y N 0 (N - u - r) = 0 ∧
      (carrierList X N n (j + p) - carrierList X N n j) *
          fittedCompletion Y N p F₀ 0 k =
        (carrierList X N n ((N - u - r) + j + p) -
          carrierList X N n ((N - u - r) + j)) * fittedCompletion Y N p F₀ 0 j := by
  have hp : 0 < p := by omega
  obtain ⟨j, k, j0, j2, pk, hs, qoff, jp, kp, jP, kP, _, row⟩ :=
    final_physical_actual_two_histories F₀ skX skY pol vY fitPeriod strict pN wide hn hu0 hu fit far
      soff x0 hzero base step positive
  have qd := final_physical_small_endpoint_on_d skX pN hdp
    (fittedCompletion_periodic Y N p F₀) periodD minimum hu fit roff soff active
  have qzero := final_physical_true_private_grid_zero F₀ hp periodD hzero qd (by omega) qoff base step
  have zero : fittedCompletion Y N p F₀ 0 0 = 0 := by simp [fittedCompletion, hzero]
  have e := final_physical_terminal_row_on_grid skX refl periodD zero qd hs (by omega) row
  exact ⟨j, k, j0, j2, pk, hs, qd, qoff, jp, kp, jP, kP, qzero, e⟩

end SkewExistenceAyb.CyclicPass
