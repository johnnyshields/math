/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CyclicPass.FinalMatePhysical

/-!
# Actual terminal carrier steps

A regular carrier with a moving `d`-shift and a fully fitting private window vanishes by
actual regular payment.  The true carrier entries at `j` and `j+p` can therefore be compared
without assigning a value to an omitted endpoint.
-/

namespace SkewExistenceAyb.CyclicPass

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.Coefficient SkewExistenceAyb.Layers SkewExistenceAyb.Shifted

/-- A regular non-grid carrier with a moving leading shift is a genuine zero when its
full private `d`-window fits. -/
theorem final_terminal_regular_carrier_zero {X W : ℕ → ℕ → HField}
    {N p n d c : ℕ}
    (hd : 0 < d) (h2 : 2 * d ≤ p)
    (periodD : listPeriod (W 0) = d) (zero : W 0 0 = 0)
    (B : ZMod d → HField) (odd : ∀ x, B (-x) = -B x)
    (least : ∀ s, (∀ x, B (x + s) = B x) → s = 0)
    (initial : ∀ a, 0 < a → a < d → W 0 a = B a)
    (regular : ∀ a v, ¬ d ∣ a → ¬ p ∣ a → ¬ p ∣ v → a + v + n ≤ N →
      carrierList X N n a ≠ 0 → W 0 v = W 0 (v + a + n))
    (coffd : ¬ d ∣ c) (coffp : ¬ p ∣ c) (shift : ¬ d ∣ c + n)
    (fit : c + n + d ≤ N) : carrierList X N n c = 0 := by
  by_contra active
  have per : ∀ a, W 0 (a + d) = W 0 a := fun a => by
    simpa [periodD] using listPeriod_periodic (W 0) a
  have move : ∃ b, W 0 (b + (c + n)) ≠ W 0 b := by
    by_contra h
    apply shift
    rw [← periodD]
    apply listPeriod_dvd (W 0)
    intro b
    by_contra bad
    exact h ⟨b, bad⟩
  obtain ⟨b, hm⟩ := move
  have mixed := final_minimum_grade_zero_mixed hd h2 per zero B odd least initial regular coffp
    active fit hm
  exact coffd mixed.2.1

/-- The two actual initial terminal carriers at `j` and `j+p` are both zero, provided their
leading residues move and the later carrier's full private window really fits. -/
theorem final_terminal_initial_p_step {X W : ℕ → ℕ → HField}
    {N p n d j : ℕ}
    (hd : 0 < d) (h2 : 2 * d ≤ p) (hdp : d ∣ p)
    (periodD : listPeriod (W 0) = d) (zero : W 0 0 = 0)
    (B : ZMod d → HField) (odd : ∀ x, B (-x) = -B x)
    (least : ∀ s, (∀ x, B (x + s) = B x) → s = 0)
    (initial : ∀ a, 0 < a → a < d → W 0 a = B a)
    (regular : ∀ a v, ¬ d ∣ a → ¬ p ∣ a → ¬ p ∣ v → a + v + n ≤ N →
      carrierList X N n a ≠ 0 → W 0 v = W 0 (v + a + n))
    (j0 : 0 < j) (jd : j < d) (shift : ¬ d ∣ j + n)
    (room : j + p + n + d ≤ N) :
    carrierList X N n j = 0 ∧ carrierList X N n (j + p) = 0 := by
  have joffd : ¬ d ∣ j := Nat.not_dvd_of_pos_of_lt j0 jd
  have joffp : ¬ p ∣ j := Nat.not_dvd_of_pos_of_lt j0 (by omega)
  have jpOffP : ¬ p ∣ j + p := by
    intro h
    apply joffp
    have z := Nat.dvd_sub h (dvd_refl p)
    simpa using z
  have jpOffD : ¬ d ∣ j + p := by
    intro h
    apply joffd
    have z := Nat.dvd_sub h hdp
    simpa using z
  have jpShift : ¬ d ∣ (j + p) + n := by
    intro h
    apply shift
    have z := Nat.dvd_sub h hdp
    rwa [show j + p + n - p = j + n by omega] at z
  exact ⟨final_terminal_regular_carrier_zero hd h2 periodD zero B odd least initial regular
      joffd joffp shift (by omega),
    final_terminal_regular_carrier_zero hd h2 periodD zero B odd least initial regular
      jpOffD jpOffP jpShift room⟩

/-- An odd primitive nontrivial leading cycle has a nonzero private level whose `n`-shift
is also private.  This uses actual cycle oddness and does not fill either omitted endpoint. -/
theorem final_terminal_exists_nonzero_private_level {d n : ℕ}
    (hd : 1 < d) (B : ZMod d → HField) (odd : ∀ x, B (-x) = -B x)
    (least : ∀ s, (∀ x, B (x + s) = B x) → s = 0) :
    ∃ j, 0 < j ∧ j < d ∧ ¬ d ∣ j + n ∧ B j ≠ 0 := by
  have : NeZero d := ⟨by omega⟩
  have : Fact (1 < d) := ⟨hd⟩
  have B0 : B 0 = 0 := by
    have z := odd 0
    simp only [neg_zero] at z
    exact CharZero.eq_neg_self_iff.mp z
  by_contra no
  have offZero : ∀ x : ZMod d, x ≠ 0 → x ≠ -(n : ZMod d) → B x = 0 := by
    intro x hx hn
    by_contra hnz
    have xpos : 0 < x.val := by
      have nz : x.val ≠ 0 := fun z => hx (by rw [← ZMod.natCast_zmod_val x, z, Nat.cast_zero])
      omega
    have xshift : ¬ d ∣ x.val + n := by
      intro z
      have e : x + (n : ZMod d) = 0 := by
        rw [← ZMod.natCast_zmod_val x, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]
        exact z
      exact hn (eq_neg_of_add_eq_zero_left e)
    apply no
    refine ⟨x.val, xpos, ZMod.val_lt x, xshift, ?_⟩
    rwa [ZMod.natCast_zmod_val]
  have axisZero : B (-(n : ZMod d)) = 0 := by
    by_cases nz : (n : ZMod d) = 0
    · rw [nz, neg_zero, B0]
    · by_cases self : (n : ZMod d) = -(n : ZMod d)
      · have z := odd (n : ZMod d)
        rw [← self] at z
        have nzero : B (n : ZMod d) = 0 := CharZero.eq_neg_self_iff.mp z
        rwa [← self]
      · have nzero := offZero (n : ZMod d) nz self
        rw [odd, nzero, neg_zero]
  have all : ∀ x : ZMod d, B x = 0 := by
    intro x
    by_cases h0 : x = 0
    · rw [h0, B0]
    · by_cases h1 : x = -(n : ZMod d)
      · rw [h1, axisZero]
      · exact offZero x h0 h1
  have bad : (1 : ZMod d) = 0 := least 1 (fun x => by rw [all, all])
  exact one_ne_zero bad

/-- Every chosen nonzero private level with private `n`-shift yields two actual `p`-separated
placements at the small endpoint.  The large-side room is derived from the original size and
orientation bounds; `d ∣ r,u` is kept as the minimum-derived arithmetic input. -/
theorem final_terminal_private_level_placements {N p n u r d j : ℕ}
    (pN : p ∣ N) (hd : 0 < d) (h2 : 2 * d ≤ p) (hdp : d ∣ p)
    (wide : 4 * p ≤ N) (hn : 2 * n ≤ p) (hu0 : 0 < u) (hu : u < n)
    (fit : r + u ≤ N) (far : N - u - r < r)
    (soff : ¬ p ∣ r + u)
    (rd : d ∣ r) (ud : d ∣ u) (j0 : 0 < j) (jd : j < d) (jshift : ¬ d ∣ j + n) :
    ∃ k, p < k ∧ (N - u - r) + j + k + n = N ∧
      ¬ p ∣ N - u - r ∧ ¬ p ∣ j ∧ ¬ p ∣ k ∧ ¬ p ∣ j + p ∧ ¬ p ∣ k - p ∧
      (N - u - r) + (j + p) + (k - p) + n = N := by
  let S := r - (n - u)
  have large : p + d < S := by dsimp [S]; omega
  let k := S - j
  have pk : p < k := by dsimp [k]; omega
  have qoff : ¬ p ∣ N - u - r := by
    have h := off_axis_box_reflect pN (b := r + u) (by omega) soff
    simpa [Nat.sub_sub, Nat.add_comm] using h
  have jp : ¬ p ∣ j := Nat.not_dvd_of_pos_of_lt j0 (by omega)
  have jp' : ¬ p ∣ j + p := by simpa using jp
  have kd : ¬ d ∣ k := by
    intro hk
    apply jshift
    have all : d ∣ k + (j + n) := by
      have e := dvd_add rd ud
      have eq : k + (j + n) = r + u := by dsimp [k, S]; omega
      rwa [eq]
    have z := Nat.dvd_sub all hk
    simpa using z
  have kp : ¬ p ∣ k := fun h => kd (hdp.trans h)
  have kp' : ¬ p ∣ k - p := by
    intro h
    apply kp
    have z := dvd_add h (dvd_refl p)
    rwa [Nat.sub_add_cancel (by omega : p ≤ k)] at z
  refine ⟨k, pk, ?_, qoff, jp, kp, jp', kp', ?_⟩ <;> dsimp [k, S] <;> omega

/-- The true `d`-grid row at any supplied pair of fitted private placements, not just the
first two arithmetic representatives. -/
theorem final_terminal_actual_grid_row {X Y : ℕ → ℕ → HField}
    {N p n d q j k : ℕ} (F₀ : ℕ → HField)
    (skX : ∀ a b, X a b = -X b a) (skY : ∀ a b, Y a b = -Y b a)
    (pol : ∀ a ≤ N, ∀ b ≤ N, ∀ c ≤ N,
      SkewExistenceAyb.polTerm X Y a b c + SkewExistenceAyb.polTerm X Y b c a +
        SkewExistenceAyb.polTerm X Y c a b = 0)
    (vY : ∀ a b, a + b < N → Y a b = 0)
    (fitPeriod : ∀ z b, 0 < z → z ≤ n → z + (b + p) ≤ N →
      oppositeList Y N z (b + p) = oppositeList Y N z b)
    (strict : ∀ a b, a + b < N → X a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (hp : 0 < p) (pN : p ∣ N)
    (hs : q + j + k + n = N) (pk : p ≤ k)
    (qd : d ∣ q) (qoff : ¬ p ∣ q) (joff : ¬ p ∣ j) (koff : ¬ p ∣ k)
    (jPoff : ¬ p ∣ j + p) (kPoff : ¬ p ∣ k - p)
    (periodD : listPeriod (fittedCompletion Y N p F₀ 0) = d)
    (refl : Reflect (fittedCompletion Y N p F₀) N)
    (x0 : carrierList X N n 0 = 0) (hzero : F₀ 0 = 0)
    (base : ∀ b < p, ¬ p ∣ b → F₀ b = oppositeList Y N 0 b)
    (step : ∀ b, b + p ≤ N → ¬ p ∣ b →
      oppositeList Y N 0 (b + p) = oppositeList Y N 0 b)
    (positive : ∀ t < n, PositiveBox X (fittedCompletion Y N p F₀) N p n t) :
    (carrierList X N n (j + p) - carrierList X N n j) * fittedCompletion Y N p F₀ 0 k =
      (carrierList X N n (q + j + p) - carrierList X N n (q + j)) *
        fittedCompletion Y N p F₀ 0 j := by
  let W := fittedCompletion Y N p F₀
  have hs' : q + (j + p) + (k - p) + n = N := by omega
  have Aq : Admissible X N q := admissible_of_strict strict pN (by omega) (Or.inr qoff)
  have Aj : Admissible X N j := admissible_of_strict strict pN (by omega) (Or.inr joff)
  have Ak : Admissible X N k := admissible_of_strict strict pN (by omega) (Or.inr koff)
  have Aj' : Admissible X N (j + p) := admissible_of_strict strict pN (by omega) (Or.inr jPoff)
  have Ak' : Admissible X N (k - p) := admissible_of_strict strict pN (by omega) (Or.inr kPoff)
  have e₁ := final_grade_zero_triple F₀ skX skY pol vY fitPeriod pN hp hs Aq Aj Ak
    (Or.inr qoff) (Or.inr joff) (Or.inr koff) x0 hzero base step positive
  have e₂ := final_grade_zero_triple F₀ skX skY pol vY fitPeriod pN hp hs' Aq Aj' Ak'
    (Or.inr qoff) (Or.inr jPoff) (Or.inr kPoff) x0 hzero base step positive
  have delta := final_physical_two_placement_grade (carrierList X N) W (n := n) (t := n)
    (q := q) (j := j) (k := k) pk (fittedCompletion_periodic Y N p F₀)
  rw [e₂, e₁, sub_self, Nat.sub_self] at delta
  have row := delta.symm
  have zero : W 0 0 = 0 := by simp [W, fittedCompletion, hzero]
  exact final_physical_terminal_row_on_grid skX refl periodD zero qd hs pk row

/-- A genuine nonzero leading level can be fitted on two real `p`-separated triples.  The
actual initial carriers vanish there by regular payment, and the physical weighted row then
forces the translated terminal carrier step. -/
theorem final_terminal_actual_translated_step {X Y : ℕ → ℕ → HField}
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
    (hd : 1 < d) (h2 : 2 * d ≤ p) (hdp : d ∣ p)
    (hu0 : 0 < u) (hu : u < n) (fit : r + u ≤ N) (far : N - u - r < r)
    (roff : ¬ p ∣ r) (soff : ¬ p ∣ r + u) (active : carrierList X N u r ≠ 0)
    (periodD : listPeriod (fittedCompletion Y N p F₀ 0) = d)
    (minimum : MinWeight (carrierList X N) (fittedCompletion Y N p F₀) n p)
    (small : ∀ a, 0 < a → a < d → ¬ d ∣ a + n → carrierList X N n a = 0)
    (B : ZMod d → HField) (odd : ∀ x, B (-x) = -B x)
    (least : ∀ s, (∀ x, B (x + s) = B x) → s = 0)
    (initial : ∀ a, 0 < a → a < d → fittedCompletion Y N p F₀ 0 a = B a)
    (refl : Reflect (fittedCompletion Y N p F₀) N)
    (x0 : carrierList X N n 0 = 0) (hzero : F₀ 0 = 0)
    (base : ∀ b < p, ¬ p ∣ b → F₀ b = oppositeList Y N 0 b)
    (step : ∀ b, b + p ≤ N → ¬ p ∣ b →
      oppositeList Y N 0 (b + p) = oppositeList Y N 0 b)
    (positive : ∀ t < n, PositiveBox X (fittedCompletion Y N p F₀) N p n t) :
    ∃ j k, 0 < j ∧ j < d ∧ ¬ d ∣ j + n ∧
      fittedCompletion Y N p F₀ 0 j ≠ 0 ∧ oppositeList Y N 0 j ≠ 0 ∧ p < k ∧
      (N - u - r) + j + k + n = N ∧ ¬ p ∣ N - u - r ∧
      oppositeList Y N 0 (N - u - r) = 0 ∧
      ¬ p ∣ j ∧ ¬ p ∣ k ∧ ¬ p ∣ j + p ∧ ¬ p ∣ k - p ∧
      carrierList X N n j = 0 ∧ carrierList X N n (j + p) = 0 ∧
      carrierList X N n ((N - u - r) + j) = 0 ∧
      carrierList X N n ((N - u - r) + j + p) = 0 ∧
      carrierList X N n ((N - u - r) + j + p) =
        carrierList X N n ((N - u - r) + j) := by
  let W := fittedCompletion Y N p F₀
  have hp : 0 < p := by omega
  have dpos : 0 < d := by omega
  have per := fittedCompletion_periodic Y N p F₀
  have Lp : periodLCM (fun z => listPeriod (W z)) (n - u) ∣ p :=
    actual_periodLCM_dvd W (n - u) p (fun z _ => per z)
  have axes := carrier_two_axes skX pN Lp minimum rfl hu.le fit roff soff active
  have dL : d ∣ periodLCM (fun z => listPeriod (W z)) (n - u) := by
    rw [← periodD]
    exact period_dvd_periodLCM _ (z := n - u) (v := 0) (by omega)
  have rd : d ∣ r := dL.trans axes.1
  have ud : d ∣ u := dL.trans axes.2
  have qd := final_physical_small_endpoint_on_d skX pN hdp per periodD minimum hu fit roff soff active
  obtain ⟨j, j0, jd, jshift, bj⟩ := final_terminal_exists_nonzero_private_level hd B odd least
  obtain ⟨k, pk, hs, qoff, jp, kp, jp', kp', _⟩ :=
    final_terminal_private_level_placements pN dpos h2 hdp wide hn hu0 hu fit far soff rd ud j0 jd
      jshift
  have row := final_terminal_actual_grid_row F₀ skX skY pol vY fitPeriod strict hp pN hs
    (by omega) qd qoff jp kp jp' kp' periodD refl x0 hzero base step positive
  have regular := final_regular_fitted_no_moving F₀ skX skY pol vY fitPeriod strict pN dpos h2 hdp
    periodD small B odd least initial refl x0 hzero base step positive
  have zero : W 0 0 = 0 := by simp [W, fittedCompletion, hzero]
  have initialZeros := final_terminal_initial_p_step dpos h2 hdp periodD zero B odd least initial
    regular j0 jd jshift (by omega)
  have level : W 0 j ≠ 0 := by
    change fittedCompletion Y N p F₀ 0 j ≠ 0
    rw [initial j j0 jd]
    exact bj
  have actualJ := fittedCompletion_private F₀ hp base step j (by omega) jp
  have rawLevel : oppositeList Y N 0 j ≠ 0 := by rw [← actualJ]; exact level
  have rawQ := final_physical_true_private_grid_zero F₀ hp periodD hzero qd (by omega) qoff base step
  have step' := final_physical_terminal_step_of_initial row
    (by rw [initialZeros.1, initialZeros.2]) level
  have joff : ¬ d ∣ j := Nat.not_dvd_of_pos_of_lt j0 jd
  have qjoff : ¬ d ∣ (N - u - r) + j := by
    intro h
    apply joff
    have z := Nat.dvd_sub h qd
    simpa using z
  have qjp : ¬ p ∣ (N - u - r) + j := fun h => qjoff (hdp.trans h)
  have qjshift : ¬ d ∣ ((N - u - r) + j) + n := by
    intro h
    apply jshift
    have z := Nat.dvd_sub h qd
    rwa [show (N - u - r) + j + n - (N - u - r) = j + n by omega] at z
  have qjzero := final_terminal_regular_carrier_zero dpos h2 periodD zero B odd least initial regular
    qjoff qjp qjshift (by omega)
  have qjpzero : carrierList X N n ((N - u - r) + j + p) = 0 := step'.trans qjzero
  exact ⟨j, k, j0, jd, jshift, level, rawLevel, pk, hs, qoff, rawQ, jp, kp, jp', kp',
    initialZeros.1, initialZeros.2, qjzero, qjpzero, step'⟩

end SkewExistenceAyb.CyclicPass
