/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CyclicPass.FinalMateShortDirect
import SkewExistenceAyb.History.PitchMotion

/-!
# The first stabilized source and the true crossing rows

Later growth forces a grade below the lag that moves the lag shift. Its
physical polarized equation requires a compensating positive-cost history.
At the short current crossing, the earlier measured periods instead make all
lower compensation terms agree, isolating a single true log derivative.
-/

namespace SkewExistenceAyb.CyclicPass

open Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Coefficient
  SkewExistenceAyb.Layers SkewExistenceAyb.Shifted
open PowerSeries (coeff)

/-- The first source supplied by later stabilization is at least the original
minimum weight and strictly below the true lag. Its earlier lists have lag
period, and the next lcm is a genuinely larger divisor of `p`. -/
theorem final_stabilized_first_source {W : ℕ → ℕ → HField} {n D p : ℕ}
    (p0 : 0 < p) (nD : n < D) (Dn : D = periodLCM (fun v => listPeriod (W v)) n)
    (growth : D < periodLCM (fun v => listPeriod (W v)) D)
    (periodP : ∀ v b, W v (b + p) = W v b) :
    ∃ t, n ≤ t ∧ t < D ∧ (∀ v < t, ∀ b, W v (b + D) = W v b) ∧
      (∃ b, W t (b + D) ≠ W t b) ∧
      periodLCM (fun v => listPeriod (W v)) t = D ∧
      D < periodLCM (fun v => listPeriod (W v)) (t + 1) ∧
      periodLCM (fun v => listPeriod (W v)) (t + 1) ∣ p := by
  classical
  have ex : ∃ t : ℕ, t < D ∧ ∃ b, W t (b + D) ≠ W t b := by
    by_contra none
    have d := actual_periodLCM_dvd W D D fun v hv b => by
      by_contra ne
      exact none ⟨v, hv, b, ne⟩
    exact (Nat.not_dvd_of_pos_of_lt (by omega) growth) d
  let t := Nat.find ex
  obtain ⟨tD, b, moved⟩ := Nat.find_spec ex
  have earlier : ∀ v < t, ∀ j, W v (j + D) = W v j := by
    intro v vt j
    by_contra ne
    exact Nat.find_min ex vt ⟨by omega, j, ne⟩
  have nt : n ≤ t := by
    by_contra lt
    have h : listPeriod (W t) ∣ D := by
      rw [Dn]
      exact period_dvd_periodLCM _ (by omega)
    exact moved (periodic_of_dvd (listPeriod_periodic (W t)) h b)
  have eq : periodLCM (fun v => listPeriod (W v)) t = D := by
    apply Nat.dvd_antisymm (actual_periodLCM_dvd W t D earlier)
    rw [Dn]
    exact periodLCM_mono _ nt
  have next : D < periodLCM (fun v => listPeriod (W v)) (t + 1) := by
    have d : D ∣ periodLCM (fun v => listPeriod (W v)) (t + 1) := by
      rw [← eq]
      exact periodLCM_mono _ (by omega)
    have pos := periodLCM_pos (fun v => listPeriod (W v))
      (fun v => listPeriod_pos _ p0 (periodP v)) (t + 1)
    have le := Nat.le_of_dvd pos d
    by_contra k
    have tp : listPeriod (W t) ∣ D := by
      rw [show D = periodLCM (fun v => listPeriod (W v)) (t + 1) by omega]
      exact period_dvd_periodLCM _ (by omega)
    exact moved (periodic_of_dvd (listPeriod_periodic (W t)) tp b)
  exact ⟨t, nt, tD, earlier, ⟨b, moved⟩, eq, next,
    actual_periodLCM_dvd W (t + 1) p (fun v _ => periodP v)⟩

/-- The row relation at the first later source determines the lag-step on the
entire current `p`-cycle. The singular incoming class reflects to the lag-grid
class. On that grid one works backwards from the true `p` endpoint; no division
by a variable diagonal carrier value is used. -/
theorem final_stabilized_row_relation {A B : ℕ → HField} {N p D t : ℕ}
    (Dp : D ∣ p) (pN : p ∣ N) (D0 : 0 < D) (small : D < p)
    (t0 : 0 < t) (tD : t < D) (wide : 4 * p ≤ N)
    (pivot : A D ≠ 0) (a0 : A 0 = 0) (support : ∀ j, ¬ D ∣ j → A j = 0)
    (period : ∀ b, B (b + p) = B b)
    (odd : ∀ b, b + t ≤ N → B b = -B (N - b - t))
    (pay : ∀ j < p, ¬ D ∣ j + t →
      A D * (B j - B (j + D)) + A j * (B D - B (j + D)) = 0) :
    ∀ j, B (j + D) = B j := by
  have bD : B D = B 0 := by
    have h := pay 0 (by omega) (by
      simpa using (Nat.not_dvd_of_pos_of_lt t0 tD : ¬ D ∣ t))
    simp only [zero_add, a0, zero_mul, add_zero] at h
    exact (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left pivot)).symm
  have grid : ∀ j ≤ p, D ∣ j → B j = B 0 := by
    suffices run : ∀ k j, p - j = k → j ≤ p → D ∣ j → B j = B 0 from
      fun j hj d => run _ j rfl hj d
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro j eq jP dj
      by_cases ep : j = p
      · rw [ep, ← zero_add p, period]
      · have jt : ¬ D ∣ j + t := fun h =>
          (Nat.not_dvd_of_pos_of_lt t0 tD) ((Nat.dvd_add_right dj).mp h)
        have dif := Nat.le_of_dvd (by omega : 0 < p - j) (Nat.dvd_sub Dp dj)
        have jD := ih (p - (j + D)) (by omega) (j + D) rfl (by omega) (dvd_add dj (dvd_refl D))
        have h := pay j (by omega) jt
        rw [jD, bD, sub_self, mul_zero, add_zero] at h
        exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left pivot)
  have extend (j : ℕ) (dj : D ∣ j) : B j = B 0 := by
    have e := periodic_mul period (j / p) (j % p)
    rw [Nat.mul_comm (j / p) p, Nat.mod_add_div] at e
    have r : D ∣ j % p := by
      have h := Nat.dvd_sub dj (dvd_mul_of_dvd_left Dp (j / p))
      rwa [← Nat.mod_eq_sub_mul_div] at h
    exact e.trans (grid _ (Nat.mod_lt _ (by omega)).le r)
  have front (j : ℕ) (jp : j < p) : B (j + D) = B j := by
    by_cases dj : D ∣ j
    · rw [extend j dj, extend (j + D) (dvd_add dj (dvd_refl D))]
    · by_cases jt : D ∣ j + t
      · let k := N - t - D - j
        have dk : D ∣ k := by
          have d := Nat.dvd_sub (Nat.dvd_sub (Dp.trans pN) (dvd_refl D)) jt
          rwa [show N - D - (j + t) = k by dsimp [k]; omega] at d
        have l := odd (j + D) (by omega)
        have r := odd j (by omega)
        rw [show N - (j + D) - t = k by dsimp [k]; omega] at l
        rw [show N - j - t = k + D by dsimp [k]; omega] at r
        rw [l, r, extend k dk, extend (k + D) (dvd_add dk (dvd_refl D))]
      · have e := pay j jp jt
        rw [support j dj, zero_mul, add_zero] at e
        exact (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left pivot)).symm
  intro j
  have l := periodic_mul period (j / p) (j % p + D)
  have r := periodic_mul period (j / p) (j % p)
  rw [show j % p + D + j / p * p = j % p + p * (j / p) + D by ac_rfl, Nat.mod_add_div] at l
  rw [Nat.mul_comm (j / p) p, Nat.mod_add_div] at r
  exact l.trans ((front _ (Nat.mod_lt _ (by omega))).trans r.symm)

/-- The first later moving grade must have a nonzero **net** positive-cost
history on a true triple through the small lag carrier. The terminal-cubic
fixture cannot be extended just by replacing the later opposite lists while
every such history is zero. -/
theorem final_stabilized_physical_history {X Y : ℕ → ℕ → HField} {N p D t : ℕ}
    (F₀ : ℕ → HField)
    (skX : ∀ a b, X a b = -X b a) (skY : ∀ a b, Y a b = -Y b a)
    (pol : ∀ a ≤ N, ∀ b ≤ N, ∀ c ≤ N,
      SkewExistenceAyb.polTerm X Y a b c + SkewExistenceAyb.polTerm X Y b c a +
        SkewExistenceAyb.polTerm X Y c a b = 0)
    (vY : ∀ a b, a + b < N → Y a b = 0)
    (fitPeriod : ∀ z b, 0 < z → z ≤ t → z + (b + p) ≤ N →
      oppositeList Y N z (b + p) = oppositeList Y N z b)
    (strict : ∀ a b, a + b < N → X a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (pN : p ∣ N) (Dp : D ∣ p) (D0 : 0 < D) (small : D < p)
    (t0 : 0 < t) (tD : t < D) (wide : 4 * p ≤ N)
    (lag : ∀ a < D, ∀ b, X a b = 0)
    (pivot : carrierList X N 0 D ≠ 0)
    (support : ∀ a, ¬ D ∣ a → carrierList X N 0 a = 0)
    (hzero : F₀ 0 = 0)
    (base : ∀ b < p, ¬ p ∣ b → F₀ b = oppositeList Y N 0 b)
    (step : ∀ b, b + p ≤ N → ¬ p ∣ b →
      oppositeList Y N 0 (b + p) = oppositeList Y N 0 b)
    (refl : Reflect (fittedCompletion Y N p F₀) N)
    (move : ∃ b, fittedCompletion Y N p F₀ t (b + D) ≠ fittedCompletion Y N p F₀ t b) :
    ∃ j < p, ¬ D ∣ j + t ∧
      (∑ a ∈ range t, triple (carrierList X N) (fittedCompletion Y N p F₀) t (a + 1)
        D j (N - t - D - j)) ≠ 0 := by
  classical
  let W := fittedCompletion Y N p F₀
  let A := carrierList X N 0
  have hp : 0 < p := by omega
  have x0 : carrierList X N t 0 = 0 := by
    simp only [carrierList, Nat.sub_zero, Nat.zero_add]
    rw [skX N t, lag t tD N, neg_zero]
  have a0 : A 0 = 0 := by
    simp only [A, carrierList, Nat.sub_zero, Nat.zero_add]
    rw [skX N 0, lag 0 D0 N, neg_zero]
  obtain ⟨b, moved⟩ := move
  by_contra none
  apply moved
  apply final_stabilized_row_relation Dp pN D0 small t0 tD wide pivot a0 support
    (fittedCompletion_periodic Y N p F₀ t) (refl t)
  intro j jp jt
  let k := N - t - D - j
  have hs : D + j + k + t = N := by dsimp [k]; omega
  have kD : ¬ D ∣ k := by
    intro kD
    have a := Nat.dvd_sub (Dp.trans pN) (dvd_add (dvd_refl D) kD)
    rw [show N - (D + k) = j + t by omega] at a
    exact jt a
  have hpD : ¬ p ∣ D := Nat.not_dvd_of_pos_of_lt D0 small
  have jp0 : j = 0 ∨ ¬ p ∣ j := by
    by_cases jz : j = 0
    · exact Or.inl jz
    · exact Or.inr (Nat.not_dvd_of_pos_of_lt (by omega) jp)
  have kp : ¬ p ∣ k := fun d => kD (Dp.trans d)
  have hist : (∑ a ∈ range t, triple (carrierList X N) W t (a + 1) D j k) = 0 := by
    by_contra nonzero
    exact none ⟨j, jp, jt, nonzero⟩
  have paid := paired_zero_from_private skX skY pN hs x0 (Or.inr hpD) jp0 (Or.inr kp)
    (fittedCompletion_private F₀ hp base step) (fittedCompletion_caps (Y := Y) F₀ pN hzero)
  have e := fitted_box_equation skX pol vY hs
    (admissible_of_strict strict pN (by omega) (Or.inr hpD))
    (admissible_of_strict strict pN (by omega) jp0)
    (admissible_of_strict strict pN (by omega) (Or.inr kp))
    (fittedCompletion_agrees F₀ fitPeriod) paid
  unfold cycSum at e
  rw [sum_range_succ', hist, zero_add] at e
  unfold triple mv at e
  simp only [Nat.sub_zero, support k kD, zero_mul, add_zero] at e
  have r1 := refl t k (by omega)
  have r2 := refl t (k + j) (by omega)
  rw [show N - k - t = j + D by omega] at r1
  rw [show N - (k + j) - t = D by omega] at r2
  rw [r1, r2] at e
  simpa only [A, neg_sub_neg, Nat.add_comm D j] using e

/-- At the first later source, any nonzero history contains an actual
positive-cost carrier with a shift off the old lag grid. It cannot be the
original far carrier `N-D`; none of the three placements reaches that far. -/
theorem final_stabilized_history_support {x W : ℕ → ℕ → HField} {N p D t j : ℕ}
    (small : D < p) (wide : 4 * p ≤ N) (t0 : 0 < t) (jp : j < p)
    (earlier : ∀ v < t, ∀ b, W v (b + D) = W v b)
    (hist : (∑ a ∈ range t, triple x W t (a + 1) D j (N - t - D - j)) ≠ 0) :
    ∃ a c, 0 < a ∧ a ≤ t ∧
      (c = D ∨ c = j ∨ c = N - t - D - j) ∧ c < N - D ∧ x a c ≠ 0 ∧ ¬ D ∣ c + a := by
  classical
  have ex : ∃ a ∈ range t, triple x W t (a + 1) D j (N - t - D - j) ≠ 0 := by
    by_contra none
    apply hist
    exact sum_eq_zero fun a ha => by
      by_contra h
      exact none ⟨a, ha, h⟩
  obtain ⟨a, ar, h⟩ := ex
  have al : a < t := mem_range.mp ar
  let k := N - t - D - j
  have hc : ∃ c b, (c = D ∨ c = j ∨ c = k) ∧ mv x W t (a + 1) c b ≠ 0 := by
    by_cases d : mv x W t (a + 1) D j = 0
    · by_cases e : mv x W t (a + 1) j k = 0
      · refine ⟨k, D, Or.inr (Or.inr rfl), ?_⟩
        intro f
        apply h
        change mv x W t (a + 1) D j + mv x W t (a + 1) j k + mv x W t (a + 1) k D = 0
        rw [d, e, f, zero_add, zero_add]
      · exact ⟨j, k, Or.inr (Or.inl rfl), e⟩
    · exact ⟨D, j, Or.inl rfl, d⟩
  obtain ⟨c, b, ch, nz⟩ := hc
  refine ⟨a + 1, c, by omega, by omega, ch, ?_, ?_, ?_⟩
  · rcases ch with rfl | rfl | rfl <;> (try dsimp only [k]) <;> omega
  · intro z
    exact nz (mv_eq_zero_of_x z b)
  · intro dv
    apply nz
    unfold mv
    rw [show t - (a + 1) = t - a - 1 by omega,
      show b + c + (a + 1) = b + (c + (a + 1)) by omega,
      periodic_of_dvd (earlier _ (by omega)) dv, sub_self, mul_zero]

/-- Real later stabilization forces a new carrier not present in the sparse
polarized fixture: it is not the far lag carrier, and its shift is not on
the old lag grid. The measured later rows on this same pair supply its
fitted equation. -/
theorem final_stabilized_new_carrier {X Y : ℕ → ℕ → HField} {N p n D : ℕ}
    (F₀ : ℕ → HField)
    (skX : ∀ a b, X a b = -X b a) (skY : ∀ a b, Y a b = -Y b a)
    (pol : ∀ a ≤ N, ∀ b ≤ N, ∀ c ≤ N,
      SkewExistenceAyb.polTerm X Y a b c + SkewExistenceAyb.polTerm X Y b c a +
        SkewExistenceAyb.polTerm X Y c a b = 0)
    (vY : ∀ a b, a + b < N → Y a b = 0)
    (fitPeriod : ∀ z b, 0 < z → z < D → z + (b + p) ≤ N →
      oppositeList Y N z (b + p) = oppositeList Y N z b)
    (strict : ∀ a b, a + b < N → X a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (pN : p ∣ N) (Dp : D ∣ p) (D0 : 0 < D) (small : D < p) (wide : 4 * p ≤ N)
    (n0 : 0 < n) (nD : n < D)
    (lag : ∀ a < D, ∀ b, X a b = 0)
    (pivot : carrierList X N 0 D ≠ 0)
    (support : ∀ a, ¬ D ∣ a → carrierList X N 0 a = 0)
    (hzero : F₀ 0 = 0)
    (base : ∀ b < p, ¬ p ∣ b → F₀ b = oppositeList Y N 0 b)
    (step : ∀ b, b + p ≤ N → ¬ p ∣ b →
      oppositeList Y N 0 (b + p) = oppositeList Y N 0 b)
    (refl : Reflect (fittedCompletion Y N p F₀) N)
    (hD : D = periodLCM (fun v => listPeriod (fittedCompletion Y N p F₀ v)) n)
    (growth : D < periodLCM (fun v => listPeriod (fittedCompletion Y N p F₀ v)) D) :
    ∃ t, n ≤ t ∧ t < D ∧ ∃ j < p, ¬ D ∣ j + t ∧
      ∃ a c, 0 < a ∧ a ≤ t ∧
        (c = D ∨ c = j ∨ c = N - t - D - j) ∧ c < N - D ∧
        carrierList X N a c ≠ 0 ∧ ¬ D ∣ c + a := by
  have per := fittedCompletion_periodic Y N p F₀
  obtain ⟨t, nt, tD, earlier, moved, _, _, _⟩ :=
    final_stabilized_first_source (by omega) nD hD growth per
  obtain ⟨j, jp, off, history⟩ := final_stabilized_physical_history F₀ skX skY pol vY
    (fun w b w0 wt => fitPeriod w b w0 (by omega)) strict pN Dp D0 small (by omega) tD
    wide lag pivot support hzero base step refl moved
  exact ⟨t, nt, tD, j, jp, off, final_stabilized_history_support small wide
    (by omega) jp earlier history⟩

/-- On a genuine row, the `z`-th entry of a lower comparison is its raw
log derivative at input `I-z`, minus the lower paired-unit convolution. -/
theorem final_stabilized_log_coefficient {F G : Diagram} {N I z : ℕ}
    (h : Coequal F G N) (zI : z < I) (IN : I ≤ N)
    (below : ∀ a b, a + b < N → ent h.xM a b = 0) :
    dh (I - z).toPNat' (logRow h.left h.right I) =
      ∑ v ∈ range (z + 1), ent h.xM I (N - I + v) * coeff (z - v) (wS h.left) := by
  have jv : ((I - z).toPNat' : ℕ) = I - z := by
    rw [Nat.toPNat'_coe, ite_eq_left (by omega)]
  have logc : coeff I (zlog h.right) - coeff I (zlog h.left) =
      I * logRow h.left h.right I := by
    unfold logRow
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega : I ≠ 0))]
  rw [dh_row h (I - z).toPNat' (by rw [jv]; omega) IN (by omega) logc, jv,
    show N - (I - z) + 1 = (N - I) + (z + 1) by omega, sum_range_add]
  have e : (∑ a ∈ range (N - I), ent h.xM I a * coeff (N - (I - z) - a) (wS h.left)) = 0 := by
    apply sum_eq_zero
    intro j hj
    rw [below _ _ (by have := mem_range.mp hj; omega), zero_mul]
  rw [e, zero_add]
  apply sum_congr rfl
  intro k hk
  rw [show N - (I - z) - (N - I + k) = z - k by omega]

/-- If the older physical profiles agree, the single crossing coefficient
is equivalent to a single genuine logarithmic derivative comparison. No
claim of equality of the later derivative is made from stabilization. -/
theorem final_stabilized_crossing_iff_log {F G : Diagram} {N I J z : ℕ}
    (h : Coequal F G N) (zI : z < I) (zJ : z < J) (IN : I ≤ N) (JN : J ≤ N)
    (below : ∀ a b, a + b < N → ent h.xM a b = 0)
    (history : ∀ v < z, ent h.xM I (N - I + v) = ent h.xM J (N - J + v)) :
    ent h.xM I (N - I + z) = ent h.xM J (N - J + z) ↔
      dh (I - z).toPNat' (logRow h.left h.right I) =
        dh (J - z).toPNat' (logRow h.left h.right J) := by
  rw [final_stabilized_log_coefficient h zI IN below,
    final_stabilized_log_coefficient h zJ JN below, sum_range_succ, sum_range_succ,
    Nat.sub_self]
  have low : (∑ v ∈ range z, ent h.xM I (N - I + v) * coeff (z - v) (wS h.left)) =
      ∑ v ∈ range z, ent h.xM J (N - J + v) * coeff (z - v) (wS h.left) := by
    apply sum_congr rfl
    intro v hv
    rw [history v (mem_range.mp hv)]
  have one : coeff 0 (wS h.left) = 1 := by
    rw [coeff_wS]
    simp [pairedW, uA_zero]
  rw [low, one, mul_one, mul_one, add_right_inj]

/-- Read the actual earlier opposite profiles in the physical letters.
No substitution of a cap endpoint into an ambient row is involved. -/
theorem final_stabilized_crossing_raw_read {F G : Diagram} {N p z v b : ℕ}
    (h : Coequal F G N) {φ : PowerSeries HField} (F₀ : ℕ → HField)
    (p0 : 0 < p) (b0 : 0 < b) (bp : b < p) (vz : v ≤ z) (fit : b + v ≤ N)
    (φ0 : PowerSeries.constantCoeff φ = 0) (φ1 : coeff 1 φ = 1)
    (flat : ∀ t, 2 ≤ t → t ≤ z + 1 → coeff t φ = 0)
    (below : ∀ a c, a + c < N → ent h.xM a c = 0)
    (fitPeriod : ∀ w a, 0 < w → w ≤ z → w + (a + p) ≤ N →
      oppositeList (substXY φ (ent h.xM)) N w (a + p) =
        oppositeList (substXY φ (ent h.xM)) N w a)
    (base : ∀ a < p, ¬ p ∣ a → F₀ a = oppositeList (substXY φ (ent h.xM)) N 0 a)
    (step : ∀ a, a + p ≤ N → ¬ p ∣ a →
      oppositeList (substXY φ (ent h.xM)) N 0 (a + p) =
        oppositeList (substXY φ (ent h.xM)) N 0 a) :
    ent h.xM (b + v) (N - b) =
      -fittedCompletion (substXY φ (ent h.xM)) N p F₀ v b := by
  have same := History.substXY_eq_of_flat φ0 φ1 flat below (i := b + v) (b := N - b) (by omega)
  rw [← same, substXY_skew φ (ent h.xM) h.ent_skew]
  congr 1
  by_cases v0 : v = 0
  · subst v
    exact (fittedCompletion_private F₀ p0 base step b (by omega)
      (Nat.not_dvd_of_pos_of_lt b0 bp)).symm
  · exact (fittedCompletion_agrees F₀ fitPeriod v b (by omega) vz (by omega)).symm

/-- The whole paid lower history cancels in the actual crossing comparison.
The missing physical statement is exactly one positive input derivative on
each of the two genuine logarithmic rows. -/
theorem final_stabilized_crossing_one_derivative {F G : Diagram} {N D f z i : ℕ}
    (h : Coequal F G N) (zf : z < f) (fD : f ≤ D) (fit : D + i ≤ N)
    {W : ℕ → ℕ → HField}
    (below : ∀ a b, a + b < N → ent h.xM a b = 0)
    (read : ∀ v ≤ z, ∀ b, 0 < b → b + v ≤ N → b ≤ D + i →
      ent h.xM (b + v) (N - b) = -W v b)
    (earlyD : ∀ v < z, ∀ b, W v (b + D) = W v b)
    (earlyF : ∀ v < z, ∀ b, W v (b + f) = W v b) :
    ent h.xM (D + i) (N - (D - z + i)) = ent h.xM (f + i) (N - (f - z + i)) ↔
      dh (D - z + i).toPNat' (logRow h.left h.right (D + i)) =
        dh (f - z + i).toPNat' (logRow h.left h.right (f + i)) := by
  have older (v : ℕ) (vz : v < z) :
      ent h.xM (D + i) (N - (D + i) + v) = ent h.xM (f + i) (N - (f + i) + v) := by
    let b := f + i - v
    let c := D + i - v
    have r := read v vz.le b (by dsimp [b]; omega) (by dsimp [b]; omega) (by dsimp [b]; omega)
    have t := read v vz.le c (by dsimp [c]; omega) (by dsimp [c]; omega) (by dsimp [c]; omega)
    rw [show c + v = D + i by dsimp [c]; omega,
      show N - c = N - (D + i) + v by dsimp [c]; omega] at t
    rw [show b + v = f + i by dsimp [b]; omega,
      show N - b = N - (f + i) + v by dsimp [b]; omega] at r
    have eq : W v c = W v b := by
      rw [← earlyF v vz c, ← earlyD v vz b, show c + f = b + D by dsimp [c, b]; omega]
    rw [t, r, eq]
  have e := final_stabilized_crossing_iff_log h (I := D + i) (J := f + i) (z := z)
    (by omega) (by omega) fit (by omega) below older
  simpa only [show N - (D + i) + z = N - (D - z + i) by omega,
    show N - (f + i) + z = N - (f - z + i) by omega,
    show D + i - z = D - z + i by omega, show f + i - z = f - z + i by omega] using e

/-- A later source at grade `t` can see the earlier crossing at offset `i`
through a concrete fitted placement. Its only grade-`z` landing in the
unmeasured collar is carried by `x_D^(t-z)`. The other small leg is below
the true lag, and the far leg reads a genuine interior value. -/
theorem final_stabilized_crossing_trace {X W : ℕ → ℕ → HField} {N D t z i : ℕ}
    (DN : D ∣ N) (fit : 2 * D + i ≤ N)
    (tD : t < D) (iz : i < z) (zit : z + i ≤ t)
    (skX : ∀ a b, X a b = -X b a)
    (lag : ∀ a < D, ∀ b, X a b = 0)
    (period : ∀ b, W z (b + D) = W z b) :
    let j := D - t + i
    let k := N - (2 * D + i)
    let a := t - z
    triple (carrierList X N) W t a D j k =
      carrierList X N a D * (W z j - W z (D - z + i)) +
        carrierList X N a k * (W z 0 - W z (a - i)) := by
  dsimp only
  have eq : t - (t - z) = z := by omega
  have quiet : carrierList X N (t - z) (D - t + i) = 0 := by
    unfold carrierList
    have lt : D - t + i + (t - z) < D := by omega
    rw [skX, lag _ lt _, neg_zero]
  have far : D + (N - (2 * D + i)) + (t - z) = (t - z - i) + (N - D) := by omega
  have mid : D - t + i + D + (t - z) = (D - z + i) + D := by omega
  have d := Nat.dvd_sub DN (dvd_refl D)
  unfold triple mv
  rw [eq, mid, period, quiet, zero_mul, add_zero, far, periodic_of_dvd period d,
    ← period 0, zero_add]

/-- Isolate that grade in the whole physical equation. The remaining sum
retains all other physical grades; they are not removed by the fact that
`t` is the first source moving `D`. -/
theorem final_stabilized_crossing_priced {X W : ℕ → ℕ → HField} {N D t z i : ℕ}
    (DN : D ∣ N) (fit : 2 * D + i ≤ N)
    (tD : t < D) (iz : i < z) (zit : z + i ≤ t)
    (skX : ∀ a b, X a b = -X b a)
    (lag : ∀ a < D, ∀ b, X a b = 0)
    (period : ∀ b, W z (b + D) = W z b)
    (balance : cycSum (carrierList X N) W t D (D - t + i) (N - (2 * D + i)) = 0) :
    let j := D - t + i
    let k := N - (2 * D + i)
    let a := t - z
    carrierList X N a D * W z (D - z + i) =
      carrierList X N a D * W z j +
        carrierList X N a k * (W z 0 - W z (a - i)) +
        ∑ v ∈ (range (t + 1)).erase a, triple (carrierList X N) W t v D j k := by
  dsimp only
  unfold cycSum at balance
  have mem : t - z ∈ range (t + 1) := mem_range.mpr (by omega)
  rw [← sum_erase_add _ _ mem, final_stabilized_crossing_trace DN fit tD iz zit skX lag period] at balance
  linear_combination -balance

/-- The crossing price is supplied by a genuine polarized placement at the
later source. All three complementary positions are positive and private. The
earlier grade-zero term is read only through the established paired identity. -/
theorem final_stabilized_physical_crossing_price {X Y : ℕ → ℕ → HField}
    {N p D t z i : ℕ} (F₀ : ℕ → HField)
    (skX : ∀ a b, X a b = -X b a) (skY : ∀ a b, Y a b = -Y b a)
    (pol : ∀ a ≤ N, ∀ b ≤ N, ∀ c ≤ N,
      SkewExistenceAyb.polTerm X Y a b c + SkewExistenceAyb.polTerm X Y b c a +
        SkewExistenceAyb.polTerm X Y c a b = 0)
    (vY : ∀ a b, a + b < N → Y a b = 0)
    (fitPeriod : ∀ w b, 0 < w → w ≤ t → w + (b + p) ≤ N →
      oppositeList Y N w (b + p) = oppositeList Y N w b)
    (strict : ∀ a b, a + b < N → X a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (pN : p ∣ N) (Dp : D ∣ p) (small : D < p) (wide : 4 * p ≤ N)
    (tD : t < D) (i0 : 0 < i) (iz : i < z) (zit : z + i ≤ t)
    (lag : ∀ a < D, ∀ b, X a b = 0)
    (hzero : F₀ 0 = 0)
    (base : ∀ b < p, ¬ p ∣ b → F₀ b = oppositeList Y N 0 b)
    (step : ∀ b, b + p ≤ N → ¬ p ∣ b →
      oppositeList Y N 0 (b + p) = oppositeList Y N 0 b)
    (period : ∀ b, fittedCompletion Y N p F₀ z (b + D) = fittedCompletion Y N p F₀ z b) :
    let W := fittedCompletion Y N p F₀
    let j := D - t + i
    let k := N - (2 * D + i)
    let a := t - z
    carrierList X N a D * W z (D - z + i) =
      carrierList X N a D * W z j +
        carrierList X N a k * (W z 0 - W z (a - i)) +
        ∑ v ∈ (range (t + 1)).erase a, triple (carrierList X N) W t v D j k := by
  dsimp only
  let W := fittedCompletion Y N p F₀
  let j := D - t + i
  let k := N - (2 * D + i)
  have hp : 0 < p := by omega
  have hs : D + j + k + t = N := by dsimp [j, k]; omega
  have offD : ¬ p ∣ D := Nat.not_dvd_of_pos_of_lt (by omega) small
  have offj : ¬ p ∣ j := Nat.not_dvd_of_pos_of_lt (by dsimp [j]; omega) (by dsimp [j]; omega)
  have offk : ¬ p ∣ k := by
    intro h
    have dv := Nat.dvd_sub (Dp.trans pN) (Dp.trans h)
    have di := Nat.dvd_sub dv (dvd_mul_left D 2)
    rw [show N - k - 2 * D = i by dsimp [k]; omega] at di
    exact (Nat.not_dvd_of_pos_of_lt i0 (by omega)) di
  have x0 : carrierList X N t 0 = 0 := by
    simp only [carrierList, Nat.sub_zero, Nat.zero_add]
    rw [skX N t, lag t tD N, neg_zero]
  have read0 := paired_zero_from_private skX skY pN hs x0 (Or.inr offD) (Or.inr offj) (Or.inr offk)
    (fittedCompletion_private F₀ hp base step) (fittedCompletion_caps (Y := Y) F₀ pN hzero)
  have balance : cycSum (carrierList X N) W t D j k = 0 :=
    fitted_box_equation skX pol vY hs
      (admissible_of_strict strict pN (by omega) (Or.inr offD))
      (admissible_of_strict strict pN (by omega) (Or.inr offj))
      (admissible_of_strict strict pN (by omega) (Or.inr offk))
      (fittedCompletion_agrees F₀ fitPeriod) read0
  exact final_stabilized_crossing_priced (Dp.trans pN) (by omega) tD iz zit skX lag period balance

/-- The displayed later-source price is blind to the collar whenever its
actual vertical cost is forbidden by the original minimum. This uses the
earlier lcm at `n-(t-z)`, not a claim about the current period. -/
theorem final_stabilized_crossing_slope_zero {X W : ℕ → ℕ → HField} {N p n D t z : ℕ}
    (skX : ∀ a b, X a b = -X b a) (pN : p ∣ N) (D0 : 0 < D) (two : 2 * D ≤ p)
    (tD : t < D) (fit : D + (t - z) ≤ N) (late : t < n + z)
    (periodP : ∀ v b, W v (b + p) = W v b)
    (minimum : MinWeight (carrierList X N) W n p)
    (off : ¬ periodLCM (fun v => listPeriod (W v)) (n - (t - z)) ∣ t - z) :
    carrierList X N (t - z) D = 0 := by
  have offD : ¬ p ∣ D := Nat.not_dvd_of_pos_of_lt D0 (by omega)
  have offShift : ¬ p ∣ D + (t - z) := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  exact final_direct_lag_forbidden_cost skX pN periodP minimum (by omega) fit offD offShift off

end SkewExistenceAyb.CyclicPass
