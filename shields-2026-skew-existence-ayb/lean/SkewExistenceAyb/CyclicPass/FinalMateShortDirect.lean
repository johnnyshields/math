/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CyclicPass.FinalMateLargeLagCap

/-!
# The aligned short direct cap

When the direct chart has no remainder and the current period is the cap span,
the fitted neutral equations and the literal-zero probe already pay every
pitch-step through the last proper grade window. Reflection reduces the
physical crossing collar to one comparison per nonfixed reflected pair.
-/

namespace SkewExistenceAyb.CyclicPass

open Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Shifted
  SkewExistenceAyb.Induction

variable {R : Type*} [Field R]

/-- Reflection restores the omitted pitch-grid output in the strict fitted
window. The genuinely fitted `u`-step at zero then pays its two endpoints. -/
theorem final_short_direct_interior {B : ℕ → R} {D f z u : ℕ}
    (fD : f ∣ D) (fu : f ∣ u) (z0 : 0 < z) (zf : z < f) (u0 : 0 < u) (un : u + z < D)
    (odd : ∀ b, b + z ≤ D → B b = -B (D - z - b))
    (neutral : ∀ b, 0 < b → b + f + z < D → ¬ f ∣ b + z → B (b + f) = B b)
    (zeroProbe : B u = B 0) :
    ∀ b, b + f + z ≤ D → B (b + f) = B b := by
  have uf := Nat.le_of_dvd u0 fu
  have zoff := Nat.not_dvd_of_pos_of_lt z0 zf
  have middle (b : ℕ) (b0 : 0 < b) (bf : b + f + z < D) : B (b + f) = B b := by
    by_cases off : ¬ f ∣ b + z
    · exact neutral b b0 bf off
    · let c := D - z - f - b
      have c0 : 0 < c := by dsimp [c]; omega
      have cf : c + f + z < D := by dsimp [c]; omega
      have cOff : ¬ f ∣ c + z := by
        intro div
        have fb := Nat.dvd_sub (Nat.dvd_sub fD (dvd_refl f)) div
        rw [show D - f - (c + z) = b by dsimp [c]; omega] at fb
        exact zoff ((Nat.dvd_add_right fb).mp (not_not.mp off))
      have l := odd (b + f) (by omega)
      have r := odd b (by omega)
      rw [show D - z - (b + f) = c by dsimp [c]; omega] at l
      rw [show D - z - b = c + f by dsimp [c]; omega] at r
      rw [l, r, neutral c c0 cf cOff]
  have start : B f = B 0 := by
    obtain ⟨k, uk⟩ := fu
    have k0 : 0 < k := by by_contra hn; simp [show k = 0 by omega] at uk; omega
    have run : ∀ j < k, B ((j + 1) * f) = B f := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        intro jk
        have fit : (j + 1) * f + f + z < D := by
          have m := Nat.mul_le_mul_right f (show j + 2 ≤ k by omega)
          rw [Nat.mul_comm f k] at uk
          rw [show (j + 2) * f = (j + 1) * f + f by ring] at m
          omega
        rw [show (j + 1 + 1) * f = (j + 1) * f + f by rw [Nat.add_mul, Nat.one_mul]]
        exact (middle _ (Nat.mul_pos (by omega) (by omega)) fit).trans (ih (by omega))
    have e := run (k - 1) (by omega)
    rw [show k - 1 + 1 = k by omega, Nat.mul_comm, ← uk, zeroProbe] at e
    exact e.symm
  intro b bf
  by_cases b0 : b = 0
  · simpa [b0] using start
  · rcases bf.lt_or_eq with lt | edge
    · exact middle b (by omega) lt
    · have l := odd (b + f) (by omega)
      have r := odd b (by omega)
      rw [show D - z - (b + f) = 0 by omega] at l
      rw [show D - z - b = f by omega] at r
      rw [l, r, start]

omit [Field R] in
private theorem final_short_direct_reduce {B : ℕ → R} {f L : ℕ} (f0 : 0 < f)
    (step : ∀ b, b + f ≤ L → B (b + f) = B b) :
    ∀ b ≤ L, B b = B (b % f) := by
  intro b hb
  have run : ∀ k, b % f + f * k ≤ L → B (b % f + f * k) = B (b % f) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro fit
      rw [Nat.mul_succ, ← Nat.add_assoc] at fit ⊢
      exact (step _ fit).trans (ih (by omega))
  have e := run (b / f) (by rwa [Nat.mod_add_div])
  rwa [Nat.mod_add_div] at e

/-- Once all fitted pitch steps are paid, the only remaining boundary values
are the strict crossing collar. Its two halves are paired by oddness, and its
midpoint is forced. Comparing one member of each pair to the genuine initial
collar suffices to restore the full pitch period. -/
theorem final_short_direct_half_collar [CharZero R] {B : ℕ → R} {D f z : ℕ}
    (D0 : 0 < D) (fD : f ∣ D) (zf : z < f) (gap : 2 * f ≤ D)
    (period : ∀ b, B (b + D) = B b)
    (odd : ∀ b, b + z ≤ D → B b = -B (D - z - b))
    (tailOdd : ∀ i, 0 < i → i < z → B (D - z + i) = -B (D - i))
    (paid : ∀ b, b + f + z ≤ D → B (b + f) = B b)
    (half : ∀ i, 0 < i → 2 * i < z → B (D - z + i) = B (f - z + i)) :
    ∀ b, B (b + f) = B b := by
  have reduce := final_short_direct_reduce (B := B) (L := D - z) (by omega : 0 < f)
    (fun j h => paid j (by omega))
  -- Each collar comparison is restored on reflection from its partner.
  have collar : ∀ i, 0 < i → i < z → B (D - z + i) = B (f - z + i) := by
    intro i i0 iz
    by_cases h : 2 * i < z
    · exact half i i0 h
    · have frontParity : B (f - z + i) = -B (f - i) := by
        rw [odd (f - z + i) (by omega), show D - z - (f - z + i) = D - f - i by omega]
        congr 1
        rw [reduce (D - f - i) (by omega), reduce (f - i) (by omega),
          show D - f - i = f - i + (D - 2 * f) by omega]
        have eq : (f - i + (D - 2 * f)) % f = (f - i) % f := by
          rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (Nat.dvd_sub fD (dvd_mul_left f 2)),
            add_zero, Nat.mod_mod]
        rw [eq]
      have seamParity : B (D - z + i) = -B (D - z + (z - i)) := by
        simpa [show D - z + (z - i) = D - i by omega] using tailOdd i i0 iz
      by_cases eq : 2 * i = z
      · rw [show z - i = i by omega] at seamParity
        rw [show f - i = f - z + i by omega] at frontParity
        linear_combination (seamParity - frontParity) / 2
      · have e := half (z - i) (by omega) (by omega)
        rw [seamParity, e, show f - z + (z - i) = f - i by omega, ← frontParity]
  have fullReduce : ∀ b < D, B b = B (b % f) := by
    intro b bD
    by_cases fit : b ≤ D - z
    · exact reduce _ fit
    · let i := b - (D - z)
      rw [show b = D - z + i by dsimp [i]; omega, collar i (by dsimp [i]; omega)
        (by dsimp [i]; omega), reduce _ (by dsimp [i]; omega),
        show D - z + i = (f - z + i) + (D - f) by omega]
      have eq : (f - z + i + (D - f)) % f = (f - z + i) % f := by
        rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (Nat.dvd_sub fD (dvd_refl f)), add_zero, Nat.mod_mod]
      rw [eq]
  have periodReduce (b : ℕ) : B b = B (b % D) := by
    have e := periodic_mul period (b / D) (b % D)
    rwa [Nat.mul_comm (b / D) D, Nat.mod_add_div] at e
  intro b
  rw [periodReduce (b + f), periodReduce b, fullReduce _ (Nat.mod_lt _ D0),
    fullReduce _ (Nat.mod_lt _ D0), Nat.mod_mod_of_dvd _ fD, Nat.mod_mod_of_dvd _ fD,
    Nat.add_mod_right]

/-- At grades one and two there are no nonfixed pairs in the strict crossing
collar; the aligned fitted interval and oddness already give the whole period. -/
theorem final_short_direct_grade_at_most_two [CharZero R] {B : ℕ → R} {D f z : ℕ}
    (D0 : 0 < D) (fD : f ∣ D) (gap : 2 * f ≤ D) (zf : z < f) (z2 : z ≤ 2)
    (period : ∀ b, B (b + D) = B b)
    (odd : ∀ b, b + z ≤ D → B b = -B (D - z - b))
    (tailOdd : ∀ i, 0 < i → i < z → B (D - z + i) = -B (D - i))
    (paid : ∀ b, b + f + z ≤ D → B (b + f) = B b) :
    ∀ b, B (b + f) = B b :=
  final_short_direct_half_collar D0 fD zf gap period odd tailOdd paid
    (fun i i0 hi => by omega)

/-- The two local reflection laws are genuine consequences of the ambient
reflection and the measured current period. No value is assigned at an axis. -/
theorem final_short_direct_cap_reflection {B : ℕ → R} {N D z : ℕ}
    (DN : D ∣ N) (two : 2 * D ≤ N) (zD : z < D)
    (period : ∀ b, B (b + D) = B b)
    (odd : ∀ b, b + z ≤ N → B b = -B (N - b - z)) :
    (∀ b, b + z ≤ D → B b = -B (D - z - b)) ∧
      ∀ i, 0 < i → i < z → B (D - z + i) = -B (D - i) := by
  constructor
  · intro b hb
    rw [odd b (by omega), show N - b - z = (D - z - b) + (N - D) by omega,
      periodic_of_dvd period (Nat.dvd_sub DN (dvd_refl D))]
  · intro i i0 iz
    rw [odd (D - z + i) (by omega),
      show N - (D - z + i) - z = (D - i) + (N - 2 * D) by omega,
      periodic_of_dvd period (Nat.dvd_sub DN (dvd_mul_left D 2))]

/-- On an aligned chart the remaining physical input is one raw comparison
per strict reflected pair of crossing rows. The fitted equations, including
the actual zero probe, need no extra cycle room. -/
theorem final_short_direct_physical_collar_exit {F G P Zs : Diagram} {N D f z s u : ℕ}
    (C : Layers.CapData F G P Zs N D 0)
    (pitch : PitchStatement) {χ χ' : Chart} (hχ : χ.IsProperLegal) (hχ' : χ'.IsProperLegal)
    (hω : χ'.ω = χ.ω) (chP : χ.IsChartOf P) (chZ : χ'.IsChartOf (rotate Zs))
    (hf : χ.period = f) (outer : span χ'.D = span χ.D) (aligned : span χ.D * f = D)
    (DN : D ∣ N) (two : 2 * D ≤ N) (gap : 2 * f ≤ D)
    (fu : f ∣ u) (z0 : 0 < z) (zf : z < f) (zs : z < s) (u0 : 0 < u) (un : u + z < D)
    (below : ∀ a c, a + c < N → ent C.pair.turn.xM a c = 0)
    (units : ∀ k < s, PowerSeries.coeff k (wS C.left) = PowerSeries.coeff k (wS C.pair.left))
    {B : ℕ → HField} (current : listPeriod B = D)
    (raw : ∀ b, 0 < b → b + z ≤ N → ent C.pair.turn.xM (b + z) (N - b) = -B b)
    (odd : ∀ b, b + z ≤ N → B b = -B (N - b - z)) (zeroProbe : B u = B 0)
    (cross : ∀ i, 0 < i → 2 * i < z →
      ent C.pair.turn.xM (D + i) (N - (D - z + i)) =
        ent C.pair.turn.xM (f + i) (N - (f - z + i))) : False := by
  have period : ∀ b, B (b + D) = B b := by
    rw [← current]
    exact listPeriod_periodic B
  obtain ⟨frontOdd, tailOdd⟩ := final_short_direct_cap_reflection DN two (by omega) period odd
  have neutral (b : ℕ) (b0 : 0 < b) (bfit : b + f + z < D) (off : ¬ f ∣ b + z) :
      B (b + f) = B b := by
    have e := final_large_lag_neutral_contact C pitch hχ hχ' hω chP chZ hf outer b0 zs
      bfit (by rw [aligned]; omega) off below units
    rwa [raw (b + f) (by omega) (by omega), raw b b0 (by omega), neg_inj] at e
  have fD : f ∣ D := by rw [← aligned]; exact dvd_mul_left f _
  have inside := final_short_direct_interior fD fu z0 zf u0 un frontOdd neutral zeroProbe
  have half (i : ℕ) (i0 : 0 < i) (iz : 2 * i < z) : B (D - z + i) = B (f - z + i) := by
    have e := cross i i0 iz
    rw [show D + i = (D - z + i) + z by omega,
      show f + i = (f - z + i) + z by omega,
      raw (D - z + i) (by omega) (by omega), raw (f - z + i) (by omega) (by omega), neg_inj] at e
    exact e
  have e := listPeriod_dvd B (final_short_direct_half_collar (by omega) fD
    zf gap period frontOdd tailOdd inside half)
  rw [current] at e
  exact (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)) e

/-! A synthetic short-cap obstruction. The entries below are test arrays,
not inverse kernels of named diagrams. -/

private def shortPulse {R : Type*} [Zero R] [One R] [Neg R] (p a b j : ℕ) : R :=
  if j % p = a then 1 else if j % p = b then -1 else 0

private def shortFixtureList {R : Type*} [Zero R] [One R] [Neg R] (v j : ℕ) : R :=
  if v = 0 then shortPulse 4 1 3 j else if v = 1 then shortPulse 8 0 7 j
  else if v = 5 then shortPulse 40 39 36 j else 0

private noncomputable def shortWedge (a b i j : ℕ) : HField :=
  (if i = a ∧ j = b then 1 else 0) - (if i = b ∧ j = a then 1 else 0)

private noncomputable def shortFixtureX (i j : ℕ) : HField :=
  shortWedge 80 160 i j + shortWedge 40 280 i j + shortWedge 40 296 i j

private noncomputable def shortFixtureY (i j : ℕ) : HField :=
  if i ≤ 320 ∧ j ≤ 320 ∧ 320 ≤ i + j
  then shortFixtureList (i + j - 320) (320 - i) else 0

private theorem shortFixtureX_skew (a b : ℕ) : shortFixtureX a b = -shortFixtureX b a := by
  simp only [shortFixtureX, shortWedge]
  simp only [and_comm, eq_comm (a := b)]
  ring

private theorem shortFixtureX_pairs {a t : ℕ} (nz : shortFixtureX a t ≠ 0) :
    (a = 80 ∧ t = 160) ∨ (a = 160 ∧ t = 80) ∨ (a = 40 ∧ t = 280) ∨
      (a = 280 ∧ t = 40) ∨ (a = 40 ∧ t = 296) ∨ (a = 296 ∧ t = 40) := by
  by_contra h
  simp only [not_or] at h
  simp [shortFixtureX, shortWedge, ite_eq_right h.1, ite_eq_right h.2.1,
    ite_eq_right h.2.2.1, ite_eq_right h.2.2.2.1, ite_eq_right h.2.2.2.2.1,
    ite_eq_right h.2.2.2.2.2] at nz

private theorem shortFixtureX_support {a t : ℕ} (nz : shortFixtureX a t ≠ 0) :
    t = 40 ∨ t = 80 ∨ t = 160 ∨ t = 280 ∨ t = 296 := by
  rcases shortFixtureX_pairs nz with h | h | h | h | h | h <;> omega

private theorem shortFixtureY_low {a b : ℕ} (h : a + b < 320) : shortFixtureY a b = 0 := by
  rw [shortFixtureY, ite_eq_right (fun h' => by omega)]

private theorem shortFixtureList_reflect {R : Type*} [Field R] (a b : ℕ)
    (aa : a ≤ 320) (bb : b ≤ 320) (lo : 320 ≤ a + b) :
    (shortFixtureList (a + b - 320) (320 - a) : R) =
      -shortFixtureList (a + b - 320) (320 - b) := by
  unfold shortFixtureList shortPulse
  split_ifs <;> first | omega | simp

private theorem shortFixtureY_skew (a b : ℕ) : shortFixtureY a b = -shortFixtureY b a := by
  by_cases h : a ≤ 320 ∧ b ≤ 320 ∧ 320 ≤ a + b
  · rw [shortFixtureY, shortFixtureY, ite_eq_left h,
      ite_eq_left (show b ≤ 320 ∧ a ≤ 320 ∧ 320 ≤ b + a by omega),
      Nat.add_comm b a]
    exact shortFixtureList_reflect a b h.1 h.2.1 h.2.2
  · rw [shortFixtureY, shortFixtureY, ite_eq_right h,
      ite_eq_right (show ¬ (b ≤ 320 ∧ a ≤ 320 ∧ 320 ≤ b + a) by omega), neg_zero]

/-- Every fixed carrier leg has equal opposite coefficients at the two actual
landings. This includes the large nonperiodic shift `296`: there the grade-five
tail simply lies outside the fitted coefficient box. -/
private theorem shortFixture_leg {a b c t : ℕ} (bb : b ≤ 320) (cc : c ≤ 320)
    (nz : shortFixtureX a t ≠ 0) :
    (if t ≤ b then shortFixtureY (b - t) c else 0) =
      if t ≤ c then shortFixtureY b (c - t) else 0 := by
  by_cases hb : t ≤ b <;> by_cases hc : t ≤ c <;> simp only [hb, hc, ite_true, ite_false]
  · by_cases low : b + c - t < 320
    · rw [shortFixtureY_low (by omega), shortFixtureY_low (by omega)]
    have hbc : b - t + c = b + c - t := by omega
    have hcb : b + (c - t) = b + c - t := by omega
    rw [shortFixtureY, shortFixtureY, ite_eq_left (by omega), ite_eq_left (by omega), hbc, hcb]
    rcases shortFixtureX_support nz with rfl | rfl | rfl | rfl | rfl <;>
      unfold shortFixtureList shortPulse <;> split_ifs <;> first | omega | rfl
  · exact shortFixtureY_low (by omega)
  · exact (shortFixtureY_low (by omega)).symm

/-- The synthetic skew arrays satisfy the entire polarized cubic on the box,
not just the equations of the distinguished minimum. -/
private theorem shortFixture_polarized (a b c : ℕ) (aa : a ≤ 320) (bb : b ≤ 320)
    (cc : c ≤ 320) :
    polTerm shortFixtureX shortFixtureY a b c + polTerm shortFixtureX shortFixtureY b c a +
      polTerm shortFixtureX shortFixtureY c a b = 0 := by
  let T (x y z : ℕ) := ∑ t ∈ range (y + 1), shortFixtureX x t * shortFixtureY (y - t) z
  have leg (x y z : ℕ) (yy : y ≤ 320) (zz : z ≤ 320) : T x y z + T x z y = 0 := by
    rw [← eq_neg_iff_add_eq_zero]
    have extend (y : ℕ) (hy : y ≤ 320) (F : ℕ → HField) :
        (∑ t ∈ range (y + 1), F t) =
          ∑ t ∈ range (321 : ℕ), if t ≤ y then F t else 0 := by
      rw [← sum_subset (range_mono (by omega : y + 1 ≤ 321))]
      · exact sum_congr rfl fun t ht => by
          rw [ite_eq_left (by have := mem_range.mp ht; omega)]
      · intro t _ ht
        exact ite_eq_right (by intro e; exact ht (mem_range.mpr (by omega)))
    dsimp [T]
    rw [extend y yy, extend z zz, ← sum_neg_distrib]
    apply sum_congr rfl
    intro t _
    by_cases nz : shortFixtureX x t ≠ 0
    · have e := shortFixture_leg yy zz nz
      by_cases ht : t ≤ y <;> by_cases ht' : t ≤ z <;>
        simp only [ht, ht', ite_true, ite_false] at e ⊢
      · rw [e, shortFixtureY_skew (z - t) y, mul_neg, neg_neg]
      · rw [e, mul_zero, neg_zero]
      · rw [shortFixtureY_skew (z - t) y, ← e, neg_zero, mul_zero, neg_zero]
      · rw [neg_zero]
    · push Not at nz
      simp [nz]
  have term (x y z : ℕ) :
      polTerm shortFixtureX shortFixtureY x y z = T x y z + T y x z := by
    unfold polTerm T
    congr 1
    apply sum_congr rfl
    intro t _
    rw [shortFixtureX_skew t y, shortFixtureY_skew z (x - t), neg_mul, mul_neg, neg_neg]
  rw [term, term, term]
  linear_combination leg a b c bb cc + leg b c a cc aa + leg c a b aa bb

private theorem shortPulse_period (p a b : ℕ) :
    ∀ j, (shortPulse p a b (j + p) : HField) = shortPulse p a b j := by
  intro j
  simp [shortPulse]

private theorem shortPulse_least {p a b : ℕ} (ap : a < p) :
    listPeriod (shortPulse p a b : ℕ → HField) = p := by
  let B : ℕ → HField := shortPulse p a b
  let k := listPeriod B
  have k0 : 0 < k := listPeriod_pos B (by omega) (shortPulse_period p a b)
  have kp : k ≤ p := Nat.le_of_dvd (by omega) (listPeriod_dvd B (shortPulse_period p a b))
  by_contra eq
  have res : (a + k) % p ≠ a := by
    by_cases lt : a + k < p
    · rw [Nat.mod_eq_of_lt lt]
      omega
    · rw [Nat.mod_eq_sub_mod (by omega : p ≤ a + k), Nat.mod_eq_of_lt (by omega : a + k - p < p)]
      have ne : k ≠ p := eq
      omega
  have step := listPeriod_periodic B a
  have one : B a = 1 := by simp [B, shortPulse, Nat.mod_eq_of_lt ap]
  rw [one] at step
  have off := show (shortPulse p a b (a + k) : HField) ≠ 1 by
    unfold shortPulse
    rw [ite_eq_right res]
    split_ifs <;> norm_num
  exact off step

private theorem shortFixture_early_period (v : ℕ) (h : v < 5) :
    ∀ j, (shortFixtureList v (j + 8) : HField) = shortFixtureList v j := by
  by_cases z : v = 0
  · simpa [shortFixtureList, z] using periodic_of_dvd (shortPulse_period 4 1 3) (show 4 ∣ 8 by decide)
  · by_cases one : v = 1
    · simpa [shortFixtureList, one] using shortPulse_period 8 0 7
    · simp [shortFixtureList, z, one, show v ≠ 5 by omega]

private theorem shortFixture_period (v : ℕ) :
    ∀ j, (shortFixtureList v (j + 40) : HField) = shortFixtureList v j := by
  by_cases h : v < 5
  · exact periodic_of_dvd (shortFixture_early_period v h) (show 8 ∣ 40 by decide)
  · by_cases five : v = 5
    · simpa [shortFixtureList, five] using shortPulse_period 40 39 36
    · simp [shortFixtureList, five, show v ≠ 0 by omega, show v ≠ 1 by omega]

private theorem shortFixture_period_current :
    listPeriod (shortFixtureList 5 : ℕ → HField) = 40 := by
  have eq : (shortFixtureList 5 : ℕ → HField) = shortPulse 40 39 36 := by
    funext j
    rfl
  rw [eq]
  exact shortPulse_least (by decide)

private theorem shortFixture_lcm_early :
    periodLCM (fun v => listPeriod (shortFixtureList v : ℕ → HField)) 5 = 8 := by
  apply Nat.dvd_antisymm
  · exact actual_periodLCM_dvd shortFixtureList 5 8 shortFixture_early_period
  · have d := period_dvd_periodLCM (fun v => listPeriod (shortFixtureList v : ℕ → HField))
      (z := 5) (v := 1) (by decide)
    have e : listPeriod (shortFixtureList 1 : ℕ → HField) = 8 := by
      have eq : (shortFixtureList 1 : ℕ → HField) = shortPulse 8 0 7 := by
        funext j
        rfl
      rw [eq]
      exact shortPulse_least (by decide)
    rwa [e] at d

private theorem shortFixture_lcm_full :
    periodLCM (fun v => listPeriod (shortFixtureList v : ℕ → HField)) 21 = 40 := by
  apply Nat.dvd_antisymm
  · exact actual_periodLCM_dvd shortFixtureList 21 40 (fun v _ => shortFixture_period v)
  · have d := period_dvd_periodLCM (fun v => listPeriod (shortFixtureList v : ℕ → HField))
      (z := 21) (v := 5) (by decide)
    rwa [shortFixture_period_current] at d

private theorem shortFixture_growth (t : ℕ) (ht : 0 < t) (tn : t ≤ 21) :
    t < periodLCM (fun v => listPeriod (shortFixtureList v : ℕ → HField)) t := by
  let P := fun v => listPeriod (shortFixtureList v : ℕ → HField)
  change t < periodLCM P t
  have pos : 0 < periodLCM P t := periodLCM_pos P
    (fun v => listPeriod_pos _ (by decide : 0 < 40) (shortFixture_period v)) t
  by_cases low : t < 2
  · have e : P 0 = 4 := by
      have eq : (shortFixtureList 0 : ℕ → HField) = shortPulse 4 1 3 := by
        funext j
        rfl
      dsimp [P]
      rw [eq]
      exact shortPulse_least (by decide)
    have d := period_dvd_periodLCM P (z := t) (v := 0) ht
    rw [e] at d
    have le := Nat.le_of_dvd pos d
    omega
  by_cases middle : t ≤ 5
  · have d : 8 ∣ periodLCM P t := by
      have h := period_dvd_periodLCM P (z := t) (v := 1) (by omega)
      have e : P 1 = 8 := by
        have eq : (shortFixtureList 1 : ℕ → HField) = shortPulse 8 0 7 := by
          funext j
          rfl
        dsimp [P]
        rw [eq]
        exact shortPulse_least (by decide)
      rwa [e] at h
    have le := Nat.le_of_dvd pos d
    omega
  · have d := period_dvd_periodLCM P (z := t) (v := 5) (by omega)
    have e : P 5 = 40 := shortFixture_period_current
    rw [e] at d
    have le := Nat.le_of_dvd pos d
    omega

private theorem shortFixture_minimum :
    MinWeight (carrierList shortFixtureX 320) (shortFixtureList : ℕ → ℕ → HField) 21 80 := by
  intro j i hj act _ _ v hv b
  have hi : i ≤ 320 := by
    by_contra hh
    simp [carrierList, shortFixtureX, shortWedge, show 320 - i = 0 by omega] at act
  have pairs := shortFixtureX_pairs (show shortFixtureX (320 - i) (i + j) ≠ 0 from act)
  have case : (j = 0 ∧ (i = 40 ∨ i = 280)) ∨ (j = 16 ∧ (i = 24 ∨ i = 280)) := by
    rcases pairs with p | p | p | p | p | p <;> omega
  rcases case with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
  · exact periodic_of_dvd (shortFixture_period v) (by decide) b
  · exact periodic_of_dvd (shortFixture_period v) (by decide) b
  · exact periodic_of_dvd (shortFixture_early_period v (by omega)) (by decide) b
  · exact periodic_of_dvd (shortFixture_early_period v (by omega)) (by decide) b

private theorem shortFixture_reads (v b : ℕ) (fit : v + b ≤ 320) :
    shortFixtureList v b = oppositeList shortFixtureY 320 v b := by
  unfold oppositeList shortFixtureY
  rw [ite_eq_left (by omega), show 320 - b + (b + v) - 320 = v by omega,
    Nat.sub_sub_self (by omega : b ≤ 320)]

private theorem shortFixture_paid {u : ℕ} (hu : u < 21) :
    PositiveBox shortFixtureX shortFixtureList 320 80 21 u := by
  intro a b _ _ _ _ fit
  by_cases h : carrierList shortFixtureX 320 u a = 0
  · exact mv_eq_zero_of_x h b
  have e := shortFixture_leg (a := 320 - a) (t := a + u) (b := 320 - b) (c := a + b + 21)
    (by omega) fit h
  rw [ite_eq_left (by omega), ite_eq_left (by omega),
    show 320 - b - (a + u) = 320 - (b + a + u) by omega,
    show a + b + 21 = b + a + u + (21 - u) by omega,
    show b + a + u + (21 - u) - (a + u) = b + (21 - u) by omega] at e
  unfold mv
  rw [shortFixture_reads (21 - u) b (by omega), shortFixture_reads (21 - u) (b + a + u) (by omega)]
  change carrierList shortFixtureX 320 u a *
    (shortFixtureY (320 - b) (b + (21 - u)) -
      shortFixtureY (320 - (b + a + u)) (b + a + u + (21 - u))) = 0
  rw [e, sub_self, mul_zero]

/-- The whole polarized coefficient identity, a true two-axis minimum, compatible
earlier periods, oddness, and all fitted neutral tests do not force the missing
collar. This is a finite skew-array fixture, not a counterexample among diagrams. -/
theorem final_short_direct_polarized_obstruction :
    ∃ (X Y W : ℕ → ℕ → HField),
      (∀ a b, X a b = -X b a) ∧ (∀ a b, Y a b = -Y b a) ∧
      (∀ a ≤ 320, ∀ b ≤ 320, ∀ c ≤ 320,
        polTerm X Y a b c + polTerm X Y b c a + polTerm X Y c a b = 0) ∧
      (∀ a b, a + b < 320 → X a b ≠ 0 → 80 ∣ a ∧ 80 ∣ b) ∧
      (∀ a b, a + b ≤ 320 → X a b ≠ 0 → 40 ∣ a ∧ 40 ∣ b) ∧
      (∀ a < 40, ∀ b, X a b = 0) ∧
      (∀ a b, a + b < 320 → Y a b = 0) ∧
      (∀ v b, v + b ≤ 320 → W v b = oppositeList Y 320 v b) ∧
      MinWeight (carrierList X 320) W 21 80 ∧ WeightWitness (carrierList X 320) W 80 21 ∧
      (∀ u < 21, PositiveBox X W 320 80 21 u) ∧
      Reflect W 320 ∧ periodLCM (fun v => listPeriod (W v)) 5 = 8 ∧
      periodLCM (fun v => listPeriod (W v)) 21 = 40 ∧ listPeriod (W 5) = 40 ∧
      (∀ t, 0 < t → t ≤ 21 → t < periodLCM (fun v => listPeriod (W v)) t) ∧
      (∀ v b, W v (b + 80) = W v b) ∧
      (∀ v b, b + 8 + v ≤ 40 → W v (b + 8) = W v b) ∧
      (∀ b ≤ 19, W 5 (b + 16) = W 5 b) ∧
      (∀ b, W 5 (b + 40) = W 5 b) ∧ W 5 36 ≠ W 5 4 ∧
      (∀ j < 40, X 40 (280 + j) = if j = 0 ∨ j = 16 then 1 else 0) ∧
      (∀ a, X 56 a = 0) ∧ (8 : ℕ) ∣ 16 ∧ 2 * 16 + 8 = 40 := by
  refine ⟨shortFixtureX, shortFixtureY, shortFixtureList, shortFixtureX_skew,
    shortFixtureY_skew, (fun a aa b bb c cc => shortFixture_polarized a b c aa bb cc),
    ?_, ?_, ?_, (fun _ _ => shortFixtureY_low), shortFixture_reads, shortFixture_minimum, ?_,
    (fun _ => shortFixture_paid), ?_,
    shortFixture_lcm_early, shortFixture_lcm_full, shortFixture_period_current, shortFixture_growth,
    (fun v => periodic_of_dvd (shortFixture_period v) (by decide)), ?_,
    ?_, shortFixture_period 5, ?_, ?_, ?_, by decide, by decide⟩
  · intro a b small nz
    rcases shortFixtureX_pairs nz with h | h | h | h | h | h <;> rcases h with ⟨rfl, rfl⟩
    all_goals first | decide | omega
  · intro a b fit nz
    rcases shortFixtureX_pairs nz with h | h | h | h | h | h <;> rcases h with ⟨rfl, rfl⟩
    all_goals first | decide | omega
  · intro a ha b
    by_contra h
    rcases shortFixtureX_pairs h with q | q | q | q | q | q <;> omega
  · refine ⟨16, 280, 5, 20, ?_, by decide, by decide, ?_, by decide⟩
    · norm_num [carrierList, shortFixtureX, shortWedge]
    · norm_num [shortFixtureList, shortPulse]
  · intro v b fit
    have e := shortFixtureList_reflect (R := HField) (320 - b) (b + v)
      (by omega) (by omega) (by omega)
    rwa [Nat.sub_sub_self (by omega : b ≤ 320),
      show 320 - b + (b + v) - 320 = v by omega,
      show 320 - (b + v) = 320 - b - v by omega] at e
  · intro v b fit
    by_cases h : v < 5
    · exact shortFixture_early_period v h b
    · by_cases eq : v = 5
      · subst v
        unfold shortFixtureList shortPulse
        split_ifs <;> first | omega | rfl
      · simp [shortFixtureList, eq, show v ≠ 0 by omega, show v ≠ 1 by omega]
  · intro b fit
    unfold shortFixtureList shortPulse
    split_ifs <;> first | omega | rfl
  · norm_num [shortFixtureList, shortPulse]
  · intro j jD
    by_cases j0 : j = 0
    · subst j
      norm_num [shortFixtureX, shortWedge]
    by_cases ju : j = 16
    · subst j
      norm_num [shortFixtureX, shortWedge]
    simp [shortFixtureX, shortWedge, j0, ju, show 280 + j ≠ 296 by omega]
  · intro a
    by_contra h
    rcases shortFixtureX_pairs h with q | q | q | q | q | q <;> omega

end SkewExistenceAyb.CyclicPass
