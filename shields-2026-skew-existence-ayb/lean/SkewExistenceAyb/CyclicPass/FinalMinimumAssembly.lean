/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CyclicPass.FinalRegularPropagation

/-!
# Selecting a physical minimum witness

A global periodic minimum witness first has to be localized to the true coefficient box.
The unfitted and literal-axis alternatives below are retained explicitly.
-/

namespace SkewExistenceAyb.CyclicPass

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.Coefficient SkewExistenceAyb.Layers SkewExistenceAyb.Shifted

/-- Reducing a periodic list's argument modulo the measured period preserves both readings,
including the shifted reading. -/
theorem final_minimum_reduce_witness {W : ℕ → ℕ → HField} {p z b s : ℕ}
    (hp : 0 < p) (per : ∀ a, W z (a + p) = W z a)
    (move : W z (b + s) ≠ W z b) :
    b % p < p ∧ W z (b % p + s) ≠ W z (b % p) := by
  have split : b % p + b / p * p = b := by
    simpa [Nat.mul_comm] using Nat.mod_add_div b p
  have e1 := periodic_mul per (b / p) (b % p)
  rw [split] at e1
  have e2 := periodic_mul per (b / p) (b % p + s)
  have he : b % p + s + b / p * p = b + s := by omega
  rw [he] at e2
  exact ⟨Nat.mod_lt b hp, fun h => move (e2.trans (h.trans e1.symm))⟩

/-- A minimum witness has either a genuinely unfitted `p`-window representative or a
fitted grade-zero witness.  At a positive grade, `PositiveBox` excludes the actual product;
literal zero is admitted as a position but is not assigned any omitted joint value. -/
theorem final_minimum_fitted_or_overrun {X W : ℕ → ℕ → HField} {N p n : ℕ}
    (hp : 0 < p) (pN : p ∣ N)
    (strict : ∀ a b, a + b < N → X a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (period : ∀ z b, W z (b + p) = W z b)
    (witness : WeightWitness (carrierList X N) W p n)
    (positive : ∀ u < n, PositiveBox X W N p n u) :
    ∃ u r v, u ≤ n ∧ v < p ∧ carrierList X N u r ≠ 0 ∧
      ¬ p ∣ r ∧ ¬ p ∣ r + u ∧ W (n - u) (v + (r + u)) ≠ W (n - u) v ∧
      (N < r + v + n ∨ u = n) := by
  obtain ⟨u, r, z, b, active, roff, soff, move, hn⟩ := witness
  have hz : z = n - u := by omega
  subst z
  obtain ⟨vb, vm⟩ := final_minimum_reduce_witness hp (period (n - u)) move
  refine ⟨u, r, b % p, by omega, vb, active, roff, soff, vm, ?_⟩
  by_cases fit : r + b % p + n ≤ N
  swap
  · exact Or.inl (by omega)
  right
  by_contra hne
  have hu : u < n := by omega
  have voff : b % p = 0 ∨ ¬ p ∣ b % p := by
    by_cases h0 : b % p = 0
    · exact Or.inl h0
    · exact Or.inr (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero h0) vb)
  have Ar : Admissible X N r := admissible_of_strict strict pN (by omega) (Or.inr roff)
  have Av : Admissible X N (b % p) := admissible_of_strict strict pN (by omega) voff
  have prod := positive u hu r (b % p) Ar Av (Or.inr roff) voff fit
  unfold mv at prod
  have nz : W (n - u) (b % p) - W (n - u) (b % p + r + u) ≠ 0 := by
    apply sub_ne_zero.mpr
    intro he
    apply vm
    simpa [Nat.add_assoc] using he.symm
  exact (mul_ne_zero active nz) prod

/-- Once a fitted grade-zero witness has a genuine private second argument, the global
regular payment forces its carrier onto the `d`-grid and the moved shift off that grid. -/
theorem final_minimum_private_mixed {X W : ℕ → ℕ → HField} {N p n d r v : ℕ}
    (periodD : ∀ b, W 0 (b + d) = W 0 b)
    (regular : ∀ c b, ¬ d ∣ c → ¬ p ∣ c → ¬ p ∣ b → c + b + n ≤ N →
      carrierList X N n c ≠ 0 → W 0 b = W 0 (b + c + n))
    (roff : ¬ p ∣ r) (voff : ¬ p ∣ v) (fit : r + v + n ≤ N)
    (active : carrierList X N n r ≠ 0) (move : W 0 (v + (r + n)) ≠ W 0 v) :
    0 < r ∧ d ∣ r ∧ ¬ d ∣ r + n ∧ r + n < N := by
  have r0 : 0 < r := by
    by_contra h
    have : r = 0 := by omega
    subst r
    exact roff (dvd_zero _)
  have v0 : 0 < v := by
    by_contra h
    have : v = 0 := by omega
    subst v
    exact voff (dvd_zero _)
  have rd : d ∣ r := by
    by_contra h
    have eq := regular r v h roff voff fit active
    apply move
    simpa [Nat.add_assoc] using eq.symm
  have sd : ¬ d ∣ r + n := by
    intro h
    have eq := periodic_of_dvd periodD h v
    apply move
    exact eq
  exact ⟨r0, rd, sd, by omega⟩

/-- The zero-completed leading list and an odd primitive cycle agree also on the completed
`d`-axis.  This is an equality of completed lists, not of raw joint entries. -/
theorem final_minimum_completed_cycle {W : ℕ → ℕ → HField} {d : ℕ}
    (hd : 0 < d) (period : ∀ b, W 0 (b + d) = W 0 b) (zero : W 0 0 = 0)
    (B : ZMod d → HField) (odd : ∀ x, B (-x) = -B x)
    (initial : ∀ a, 0 < a → a < d → W 0 a = B a) :
    ∀ a, W 0 a = B a := by
  have profile := final_regular_profile_of_initial hd period B initial
  have Bzero : B 0 = 0 := by
    have h := odd 0
    simp only [neg_zero] at h
    exact CharZero.eq_neg_self_iff.mp h
  intro a
  by_cases axis : d ∣ a
  · have e := periodic_of_dvd period axis 0
    simp only [zero_add] at e
    rw [e, zero, (ZMod.natCast_eq_zero_iff a d).mpr axis, Bzero]
  · exact profile a axis

/-- A grade-zero minimum movement with a full `d`-window before the true end has a positive
private moving representative in that window.  The construction uses the actual cycle and
never reads a raw shared-zero entry. -/
theorem final_minimum_private_representative {W : ℕ → ℕ → HField} {N p d r n b : ℕ}
    (hd : 0 < d) (h2 : 2 * d ≤ p)
    (period : ∀ a, W 0 (a + d) = W 0 a) (zero : W 0 0 = 0)
    (B : ZMod d → HField) (odd : ∀ x, B (-x) = -B x)
    (least : ∀ s, (∀ x, B (x + s) = B x) → s = 0)
    (initial : ∀ a, 0 < a → a < d → W 0 a = B a)
    (fit : r + n + d ≤ N) (move : W 0 (b + (r + n)) ≠ W 0 b) :
    ∃ v, 0 < v ∧ v < d ∧ ¬ p ∣ v ∧ r + v + n ≤ N ∧
      W 0 (v + (r + n)) ≠ W 0 v := by
  have off : ¬ d ∣ r + n := by
    intro h
    exact move (periodic_of_dvd period h b)
  have s0 : 0 < (r + n) % d := by
    have nz : (r + n) % d ≠ 0 := fun h => off (Nat.dvd_of_mod_eq_zero h)
    omega
  have sd : (r + n) % d < d := Nat.mod_lt _ hd
  obtain ⟨v, v0, vd, _, vm⟩ :=
    small_opening_private_move hd s0 sd B odd least
  have all := final_minimum_completed_cycle hd period zero B odd initial
  refine ⟨v, v0, vd, Nat.not_dvd_of_pos_of_lt v0 (by omega), by omega, ?_⟩
  rw [all (v + (r + n)), all v]
  simpa [Nat.cast_add] using vm

/-- The private representative gives an actual mixed minimum carrier whenever a full
`d`-window fits.  The extra width beyond `d` is a separate lag-placement question. -/
theorem final_minimum_grade_zero_mixed {X W : ℕ → ℕ → HField} {N p d r n b : ℕ}
    (hd : 0 < d) (h2 : 2 * d ≤ p)
    (period : ∀ a, W 0 (a + d) = W 0 a) (zero : W 0 0 = 0)
    (B : ZMod d → HField) (odd : ∀ x, B (-x) = -B x)
    (least : ∀ s, (∀ x, B (x + s) = B x) → s = 0)
    (initial : ∀ a, 0 < a → a < d → W 0 a = B a)
    (regular : ∀ c v, ¬ d ∣ c → ¬ p ∣ c → ¬ p ∣ v → c + v + n ≤ N →
      carrierList X N n c ≠ 0 → W 0 v = W 0 (v + c + n))
    (roff : ¬ p ∣ r) (active : carrierList X N n r ≠ 0)
    (fit : r + n + d ≤ N) (move : W 0 (b + (r + n)) ≠ W 0 b) :
    0 < r ∧ d ∣ r ∧ ¬ d ∣ r + n ∧ r + n < N := by
  obtain ⟨v, _, _, voff, vf, vm⟩ :=
    final_minimum_private_representative hd h2 period zero B odd least initial fit move
  exact final_minimum_private_mixed period regular roff voff vf active vm

/-- Exact selection alternatives at the least weight: an unfitted positive-grade witness;
a grade-zero witness without a full private window; a mixed site with a `D`-width gap; or
a mixed site with the width required by the final mixed contradiction. -/
theorem final_minimum_mixed_or_boundary {X W : ℕ → ℕ → HField} {N p n d D : ℕ}
    (hp : 0 < p) (pN : p ∣ N) (hd : 0 < d) (h2 : 2 * d ≤ p)
    (strict : ∀ a b, a + b < N → X a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (periodP : ∀ z b, W z (b + p) = W z b)
    (periodD : ∀ b, W 0 (b + d) = W 0 b) (zero : W 0 0 = 0)
    (B : ZMod d → HField) (odd : ∀ x, B (-x) = -B x)
    (least : ∀ s, (∀ x, B (x + s) = B x) → s = 0)
    (initial : ∀ a, 0 < a → a < d → W 0 a = B a)
    (witness : WeightWitness (carrierList X N) W p n)
    (positive : ∀ u < n, PositiveBox X W N p n u)
    (regular : ∀ c v, ¬ d ∣ c → ¬ p ∣ c → ¬ p ∣ v → c + v + n ≤ N →
      carrierList X N n c ≠ 0 → W 0 v = W 0 (v + c + n)) :
    (∃ u r v, u < n ∧ v < p ∧ carrierList X N u r ≠ 0 ∧
      ¬ p ∣ r ∧ ¬ p ∣ r + u ∧
      W (n - u) (v + (r + u)) ≠ W (n - u) v ∧ N < r + v + n) ∨
    (∃ r v, carrierList X N n r ≠ 0 ∧ ¬ p ∣ r ∧
      W 0 (v + (r + n)) ≠ W 0 v ∧ N < r + n + d) ∨
    (∃ r, 0 < r ∧ d ∣ r ∧ ¬ p ∣ r ∧ ¬ d ∣ r + n ∧
      carrierList X N n r ≠ 0 ∧ r + n + d ≤ N ∧ N < r + n + D) ∨
    (∃ r, 0 < r ∧ d ∣ r ∧ ¬ p ∣ r ∧ ¬ d ∣ r + n ∧
      carrierList X N n r ≠ 0 ∧ r + n + D ≤ N) := by
  obtain ⟨u, r, v, hu, vp, active, roff, soff, move, alt⟩ :=
    final_minimum_fitted_or_overrun hp pN strict periodP witness positive
  by_cases uz : u = n
  swap
  · left
    exact ⟨u, r, v, by omega, vp, active, roff, soff, move, alt.resolve_right uz⟩
  subst u
  simp only [Nat.sub_self] at move
  by_cases hfit : r + n + d ≤ N
  swap
  · exact Or.inr (Or.inl ⟨r, v, active, roff, move, by omega⟩)
  obtain ⟨r0, rd, sd, _⟩ :=
    final_minimum_grade_zero_mixed hd h2 periodD zero B odd least initial regular roff active hfit move
  by_cases width : r + n + D ≤ N
  · exact Or.inr (Or.inr (Or.inr ⟨r, r0, rd, roff, sd, active, width⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨r, r0, rd, roff, sd, active, hfit, by omega⟩))

/-- The four possible locations of the minimum witness after the fitted descents. -/
def FinalMinimumAlternatives (X W : ℕ → ℕ → HField) (N p n d D : ℕ) : Prop :=
  (∃ u r v, u < n ∧ v < p ∧ carrierList X N u r ≠ 0 ∧
    ¬ p ∣ r ∧ ¬ p ∣ r + u ∧ W (n - u) (v + (r + u)) ≠ W (n - u) v ∧
      N < r + v + n) ∨
  (∃ r v, carrierList X N n r ≠ 0 ∧ ¬ p ∣ r ∧
    W 0 (v + (r + n)) ≠ W 0 v ∧ N < r + n + d) ∨
  (∃ r, 0 < r ∧ d ∣ r ∧ ¬ p ∣ r ∧ ¬ d ∣ r + n ∧
    carrierList X N n r ≠ 0 ∧ r + n + d ≤ N ∧ N < r + n + D) ∨
  (∃ r, 0 < r ∧ d ∣ r ∧ ¬ p ∣ r ∧ ¬ d ∣ r + n ∧
    carrierList X N n r ≠ 0 ∧ r + n + D ≤ N)

/-- An actual age-zero off-`p` witness produces a real minimum, then the four physical
selection alternatives.  The descents are supplied at the selected minimum, not folded
into the existence of the witness. -/
theorem final_age_zero_minimum_alternatives {X W : ℕ → ℕ → HField}
    {N p d D T c : ℕ}
    (hp : 0 < p) (pN : p ∣ N) (hd : 0 < d) (h2 : 2 * d ≤ p)
    (strict : ∀ a b, a + b < N → X a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (periodP : ∀ z b, W z (b + p) = W z b)
    (periodD : ∀ b, W 0 (b + d) = W 0 b) (zero : W 0 0 = 0)
    (B : ZMod d → HField) (odd : ∀ x, B (-x) = -B x)
    (least : ∀ s, (∀ x, B (x + s) = B x) → s = 0)
    (initial : ∀ a, 0 < a → a < d → W 0 a = B a)
    (age : carrierList X N 0 c ≠ 0) (coff : ¬ p ∣ c) (hT : T ≤ p)
    (stable : periodLCM (fun z => listPeriod (W z)) T = p)
    (ageBase : ∀ a, carrierList X N 0 a ≠ 0 → ∀ b, W 0 (b + a) = W 0 b)
    (growth : ∀ n, 0 < n → n < p → n < periodLCM (fun z => listPeriod (W z)) n)
    (positive : ∀ n, WeightWitness (carrierList X N) W p n →
      MinWeight (carrierList X N) W n p → ∀ u < n, PositiveBox X W N p n u)
    (regular : ∀ n, WeightWitness (carrierList X N) W p n →
      MinWeight (carrierList X N) W n p →
      ∀ a v, ¬ d ∣ a → ¬ p ∣ a → ¬ p ∣ v → a + v + n ≤ N →
        carrierList X N n a ≠ 0 → W 0 v = W 0 (v + a + n)) :
    ∃ n, WeightWitness (carrierList X N) W p n ∧ MinWeight (carrierList X N) W n p ∧
      0 < n ∧ n < periodLCM (fun z => listPeriod (W z)) n ∧
      2 * periodLCM (fun z => listPeriod (W z)) n ≤ p ∧
      FinalMinimumAlternatives X W N p n d D := by
  obtain ⟨n, wit, hm, n0, nL, Lp, _⟩ :=
    age_zero_produces_short_minimum age coff hT stable ageBase growth periodP
  refine ⟨n, wit, hm, n0, nL, Lp, ?_⟩
  exact final_minimum_mixed_or_boundary hp pN hd h2 strict periodP periodD zero B odd least
    initial wit (positive n wit hm) (regular n wit hm)

/-- The fitted regular and mixed descents close the wide mixed-site alternative.  The three
remaining physical boundary alternatives are retained rather than silently declared absent. -/
theorem final_minimum_fitted_boundary_only {X Y : ℕ → ℕ → HField} {N p n d D : ℕ}
    (F₀ : ℕ → HField)
    (skX : ∀ a b, X a b = -X b a) (skY : ∀ a b, Y a b = -Y b a)
    (pol : ∀ a ≤ N, ∀ b ≤ N, ∀ c ≤ N,
      SkewExistenceAyb.polTerm X Y a b c + SkewExistenceAyb.polTerm X Y b c a +
        SkewExistenceAyb.polTerm X Y c a b = 0)
    (vY : ∀ a b, a + b < N → Y a b = 0)
    (fitPeriod : ∀ z b, 0 < z → z ≤ n → z + (b + p) ≤ N →
      oppositeList Y N z (b + p) = oppositeList Y N z b)
    (strict : ∀ a b, a + b < N → X a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (pN : p ∣ N) (hd : 0 < d) (h2 : 2 * d ≤ p) (hdp : d ∣ p) (dD : d ≤ D)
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
    (witness : WeightWitness (carrierList X N) (fittedCompletion Y N p F₀) p n) :
    (∃ u r v, u < n ∧ v < p ∧ carrierList X N u r ≠ 0 ∧
      ¬ p ∣ r ∧ ¬ p ∣ r + u ∧
      fittedCompletion Y N p F₀ (n - u) (v + (r + u)) ≠
        fittedCompletion Y N p F₀ (n - u) v ∧ N < r + v + n) ∨
    (∃ r v, carrierList X N n r ≠ 0 ∧ ¬ p ∣ r ∧
      fittedCompletion Y N p F₀ 0 (v + (r + n)) ≠ fittedCompletion Y N p F₀ 0 v ∧
      N < r + n + d) ∨
    (∃ r, 0 < r ∧ d ∣ r ∧ ¬ p ∣ r ∧ ¬ d ∣ r + n ∧
      carrierList X N n r ≠ 0 ∧ r + n + d ≤ N ∧ N < r + n + D) := by
  let W := fittedCompletion Y N p F₀
  have hp : 0 < p := by omega
  have pD : ∀ b, W 0 (b + d) = W 0 b := fun b => by
    simpa [W, periodD] using listPeriod_periodic (fittedCompletion Y N p F₀ 0) b
  have zero : W 0 0 = 0 := by simp [W, fittedCompletion, hzero]
  have regular := final_regular_fitted_no_moving F₀ skX skY pol vY fitPeriod strict pN hd h2 hdp
    periodD small B odd least initial refl x0 hzero base step positive
  have cases := final_minimum_mixed_or_boundary (D := D) hp pN hd h2 strict
    (fittedCompletion_periodic Y N p F₀) pD zero B odd least initial witness positive regular
  rcases cases with overflow | short | gap | ⟨r, r0, rd, rp, sd, active, width⟩
  · exact Or.inl overflow
  · exact Or.inr (Or.inl short)
  · exact Or.inr (Or.inr gap)
  · exact (final_mixed_fitted_of_regular F₀ skX skY pol vY fitPeriod strict pN hd h2 hdp
      periodD small r0 rd rp (by omega) (by omega) dD sd active B odd least initial refl
      x0 hzero base step positive).elim

/-- A true raw lag remains a row floor after any common substitution. -/
theorem final_minimum_substituted_lag_rows {F G : Diagram} {N D : ℕ}
    (h : Coequal F G N) (φ : PowerSeries HField) (hD : 0 < D) (hDN : D ≤ N)
    (low : ∀ i < D, uA h.left i = uA h.right i) :
    ∀ i < D, ∀ a, substXY φ (ent h.xM) i a = 0 := by
  intro i hi a
  unfold substXY
  apply Finset.sum_eq_zero
  intro q hq
  have hq' := Finset.mem_range.mp hq
  apply Finset.sum_eq_zero
  intro b hb
  have row : ent h.xM q b = 0 := by
    by_cases bb : b ≤ N
    · exact rows_below_lag h hD low (by omega) (by omega) b bb
    · unfold ent
      rw [dite_eq_right (fun c => bb (by omega))]
  rw [row, mul_zero]

/-- Nonvanishing at a true lag forces both actual raw exponents to be at least `D`.
For a grade-zero carrier this proves only `D ≤ N-r` and `D ≤ r+n`; it does not by itself
prove `D ≤ N-n-r`. -/
theorem final_minimum_lag_carrier_bounds {F G : Diagram} {N D n r : ℕ}
    (h : Coequal F G N) (φ : PowerSeries HField) (hD : 0 < D) (hDN : D ≤ N)
    (low : ∀ i < D, uA h.left i = uA h.right i)
    (active : carrierList (substXY φ (ent h.xM)) N n r ≠ 0) :
    D ≤ N - r ∧ D ≤ r + n := by
  have rows := final_minimum_substituted_lag_rows h φ hD hDN low
  have first : D ≤ N - r := by
    by_contra hn
    exact active (rows (N - r) (by omega) (r + n))
  have second : D ≤ r + n := by
    by_contra hn
    apply active
    unfold carrierList
    rw [substXY_skew φ (ent h.xM) h.ent_skew, rows (r + n) (by omega), neg_zero]
  exact ⟨first, second⟩

/-- If a mixed site has a short remaining width, its actual skew mate is a short regular
carrier whose shift lies on `d`.  That mate is stationary for the leading list, so exclusion
of moving regular products alone cannot make its carrier vanish. -/
theorem final_minimum_stationary_short_mate {X : ℕ → ℕ → HField} {N p n d D r : ℕ}
    (skX : ∀ a b, X a b = -X b a) (pN : p ∣ N) (hdp : d ∣ p)
    (rd : d ∣ r) (offShift : ¬ d ∣ r + n) (fit : r + n ≤ N)
    (short : N - n - r < D) (active : carrierList X N n r ≠ 0) :
    let q := N - n - r
    q < D ∧ ¬ d ∣ q ∧ ¬ p ∣ q ∧ d ∣ q + n ∧ carrierList X N n q ≠ 0 := by
  dsimp only
  have hdN : d ∣ N := hdp.trans pN
  have hn : ¬ d ∣ n := fun h => offShift (dvd_add rd h)
  have shift : d ∣ (N - n - r) + n := by
    have z := Nat.dvd_sub hdN rd
    rwa [show (N - n - r) + n = N - r by omega]
  have qoff : ¬ d ∣ N - n - r := by
    intro h
    apply hn
    have z := Nat.dvd_sub shift h
    simpa using z
  have qoffp : ¬ p ∣ N - n - r := fun h => qoff (hdp.trans h)
  have mate := carrier_skew_retime skX (B := N) (n := n) (u := n) (c := r) le_rfl fit
  have nz : carrierList X N n (N - n - r) ≠ 0 := by
    rw [mate]
    simpa using active
  exact ⟨short, qoff, qoffp, shift, nz⟩

/-- The lag floor alone leaves a genuine width gap even under the usual numeric bounds.
This is an arithmetic configuration, not an asserted pair of coequal diagrams. -/
theorem final_minimum_lag_width_geometry :
    ∃ N p d D n r : ℕ, p ∣ N ∧ d ∣ p ∧ 0 < d ∧ 2 * d ≤ p ∧ 2 * n ≤ p ∧
      d ≤ D ∧ D < p ∧ 0 < r ∧ d ∣ r ∧ ¬ p ∣ r ∧ ¬ d ∣ r + n ∧
      r + n ≤ N ∧ D ≤ N - r ∧ D ≤ r + n ∧ N - n - r < D := by
  refine ⟨48, 12, 3, 6, 5, 39, ?_⟩
  norm_num

end SkewExistenceAyb.CyclicPass
