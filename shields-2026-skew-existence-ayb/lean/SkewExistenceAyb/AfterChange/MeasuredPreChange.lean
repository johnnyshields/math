/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.AfterChange.ReverseFitted
import SkewExistenceAyb.AfterChange.MeasuredDivisor
import Batteries.Tactic.OpenPrivate

/-!
# The pre-change fields of the measurement on the new component

`subsec:pre-change` and `subsec:after-change` of `shields-2026-skew-existence-ayb.tex`.  With
`P` the divisor of the direct prefix below `H - δ`, `H = N - m`, this produces the old-grid input,
the fitted `P`-steps of the grades `0 < v < a`, and the leading grade off `P` at pairs of positive
entries.  The leading grade is not continued to the literal axis.
-/

namespace SkewExistenceAyb.AfterChange

open Finset SkewGluing SkewExistenceAyb.History SkewExistenceAyb.Boxes SkewExistenceAyb.Induction

open private counted_pair_of_second_off_grid from SkewExistenceAyb.AfterChange.ReverseFitted

variable {F G : Diagram} {N m Q t D q₀ p l δ P a g : ℕ} {h : Coequal F G N}
  {X Y : ℕ → ℕ → HField} {A : ℤ → HField}

/-- **The last old cost and the gap.**  For each grade `v < a` there is a fitted band ending at the
last active cost `U` below `H - δ`, whose counted divisor is still `P`. -/
theorem exists_pre_change_band (data : Entry h m N Q t D q₀) (LD : LeadingData h m N p l A)
    (mN : m ≤ N) (pre : Prepared h m Q p X Y)
    (divisor : directPrefixDivisor X m p (N - m - δ) = P)
    (δH : δ < N - m) (gP : g ∣ P) (gH : g ∣ N - m) (ag : a ∣ g) (g0 : 0 < g) (gap : a + δ ≤ g)
    {v : ℕ} (va : v < a) :
    ∃ W C : ℕ, v < P ∧ m / P + W ≤ N / P ∧ W * P + v < C ∧ C ≤ (W + 1) * P ∧
      directPrefixDivisor X m p C = P := by
  have H := arrayFacts data pre
  have Pp : P ∣ p := divisor ▸ Nat.gcd_dvd_left _ _
  have Pm : P ∣ m := Pp.trans LD.p_dvd
  have P0 : 0 < P := Nat.pos_of_dvd_of_pos Pp LD.p_pos
  have vP : v < P := va.trans_le ((Nat.le_of_dvd g0 ag).trans (Nat.le_of_dvd P0 gP))
  have grid : ∀ i j, i + j < m + (N - m - δ) → X i j ≠ 0 → P ∣ i ∧ P ∣ j := fun i j fit ne =>
    directPrefixDivisor_grid H.X_skew divisor fit ne
  classical
  set S := (range (N - δ) ×ˢ range (N - δ)).filter
    fun q => q.1 + q.2 < N - δ ∧ X q.1 q.2 ≠ 0 with hS
  have active : X Q (m - Q) ≠ 0 := by
    have Qm : Q ≤ m := by
      by_contra c
      exact data.activeX (by
        rw [Nat.sub_eq_zero_of_le (by omega), h.ent_skew, neg_eq_zero]
        unfold ent
        split_ifs
        · exact h.xM_zero_row _
        · rfl)
    rw [H.diag Q (m - Q) (by omega)]
    exact data.activeX
  have Qm : Q ≤ m := by
    by_contra c
    rw [Nat.sub_eq_zero_of_le (by omega), H.X_skew, H.X_row, neg_zero] at active
    exact active rfl
  have mem : (Q, m - Q) ∈ S := by
    rw [hS, mem_filter, mem_product, mem_range, mem_range]
    exact ⟨⟨by omega, by omega⟩, by dsimp only; omega, active⟩
  obtain ⟨q, qS, top⟩ := exists_mem_eq_sup S ⟨_, mem⟩ fun q => q.1 + q.2
  rw [hS, mem_filter] at qS
  obtain ⟨-, qfit, qne⟩ := qS
  have mq : m ≤ q.1 + q.2 := le_of_not_gt fun c => qne (H.X_below _ _ c)
  obtain ⟨d1, d2⟩ := grid q.1 q.2 (by omega) qne
  set U := q.1 + q.2 - m with hU
  have PU : P ∣ U := Nat.dvd_sub (dvd_add d1 d2) Pm
  have gU : g ≤ N - m - U :=
    Nat.le_of_dvd (by omega) (Nat.dvd_sub gH (gP.trans PU))
  have fit : U + v < N - m - δ := by omega
  have UP : U / P * P = U := Nat.div_mul_cancel PU
  refine ⟨U / P, U + v + 1, vP, ?_, by omega, by rw [Nat.add_mul, one_mul]; omega, ?_⟩
  · refine (Nat.le_div_iff_mul_le P0).2 ?_
    rw [Nat.add_mul, Nat.div_mul_cancel Pm, UP]
    omega
  have same : directPrefixExponents X m (U + v + 1) = directPrefixExponents X m (N - m - δ) := by
    ext i
    simp only [directPrefixExponents, mem_filter, mem_range]
    constructor
    · rintro ⟨-, j, c, ne⟩
      exact ⟨by omega, j, by omega, ne⟩
    · rintro ⟨-, j, c, ne⟩
      have below : (i, j) ∈ S := by
        rw [hS, mem_filter, mem_product, mem_range, mem_range]
        exact ⟨⟨by omega, by omega⟩, by dsimp only; omega, ne⟩
      have := le_sup (f := fun q : ℕ × ℕ => q.1 + q.2) below
      rw [top] at this
      dsimp only at this
      exact ⟨by omega, j, by omega, ne⟩
  rw [directPrefixDivisor, same]
  exact divisor

/-- A list with a `P`-step at every fitting position agrees on positions of one class, by steps
inside `[0, M]` only. -/
private theorem eq_of_fitted_steps {f : ℤ → HField} {P M : ℤ} (P0 : 0 < P)
    (step : ∀ x, 0 ≤ x → x + P ≤ M → f (x + P) = f x) {x y : ℤ} (x0 : 0 ≤ x) (xM : x ≤ M)
    (y0 : 0 ≤ y) (yM : y ≤ M) (d : P ∣ y - x) : f x = f y := by
  wlog xy : x ≤ y generalizing x y
  · exact (this y0 yM x0 xM (dvd_sub_comm.1 d) (le_of_not_ge xy)).symm
  obtain ⟨k, hk⟩ := d
  have k0 : 0 ≤ k := Int.nonneg_of_mul_nonneg_right (by omega) P0
  have iter : ∀ n : ℕ, x + P * n ≤ M → f (x + P * n) = f x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro fit
      have e : x + P * (n + 1 : ℕ) = x + P * n + P := by push_cast; ring
      have pos : 0 ≤ P * (n : ℤ) := by positivity
      rw [e] at fit ⊢
      rw [step _ (by omega) fit, ih (by omega)]
  have e : y = x + P * k.toNat := by rw [Int.toNat_of_nonneg k0]; omega
  rw [e, iter _ (by omega)]

/-- **The fitted `P`-periods of the positive grades** `0 < v < a` on their actual intervals, with no
omitted class. -/
theorem pre_change_period (data : Entry h m N Q t D q₀) (LD : LeadingData h m N p l A)
    (pQ : p ∣ Q) (low : 2 * Q + p ≤ m) (mN : m ≤ N) (pre : Prepared h m Q p X Y)
    (divisor : directPrefixDivisor X m p (N - m - δ) = P)
    (δH : δ < N - m) (gP : g ∣ P) (gH : g ∣ N - m) (ag : a ∣ g) (g0 : 0 < g) (gap : a + δ ≤ g)
    (v : ℕ) (v0 : 0 < v) (va : v < a) (x y : ℤ) (x0 : 0 ≤ x) (xN : x + v ≤ N) (y0 : 0 ≤ y)
    (yN : y + v ≤ N) (d : (P : ℤ) ∣ y - x) : tabC Y N v x = tabC Y N v y := by
  obtain ⟨W, C, vP, room, last, cut, div⟩ :=
    exists_pre_change_band data LD mN pre divisor δH gP gH ag g0 gap va
  have P0 : 0 < P := by omega
  refine eq_of_fitted_steps (P := (P : ℤ)) (M := (N : ℤ) - v) (by exact_mod_cast P0)
    (fun z z0 zM => ?_) x0 (by omega) y0 (by omega) d
  refine reverse_fitted_period_before_pulse data LD pQ low mN pre v0 vP room last cut div z0 zM
    fun c _ => ?_
  rw [← Nat.cast_sub mN] at c
  have gv : g ∣ v := (Nat.dvd_add_right gH).1 (gP.trans (by exact_mod_cast c))
  have := Nat.le_of_dvd v0 gv
  have := Nat.le_of_dvd g0 ag
  omega

/-- **Grade zero** off `P`, at pairs of positive entries `Y_{N-x,x}`.  Neither literal axis is
reached. -/
theorem pre_change_period_zero (data : Entry h m N Q t D q₀) (LD : LeadingData h m N p l A)
    (pQ : p ∣ Q) (low : 2 * Q + p ≤ m) (mN : m ≤ N) (pre : Prepared h m Q p X Y)
    (divisor : directPrefixDivisor X m p (N - m - δ) = P)
    (δH : δ < N - m) (gP : g ∣ P) (gH : g ∣ N - m) (ag : a ∣ g) (g0 : 0 < g) (gap : a + δ ≤ g)
    (a0 : 0 < a) (x y : ℤ) (x0 : 0 < x) (xN : x < N) (y0 : 0 < y) (yN : y < N)
    (d : (P : ℤ) ∣ y - x) (off : ¬(P : ℤ) ∣ x) : tabC Y N 0 x = tabC Y N 0 y := by
  obtain ⟨W, C, vP, room, last, cut, div⟩ :=
    exists_pre_change_band data LD mN pre divisor δH gP gH ag g0 gap a0
  set f : ℤ → HField := fun z => if (P : ℤ) ∣ z then 0 else tabC Y N 0 z with hf
  have step : ∀ z : ℤ, 0 ≤ z → z + P ≤ (N : ℤ) - 2 → f (z + 1 + P) = f (z + 1) := by
    intro z z0 zM
    have e : ((P : ℤ) ∣ z + 1 + P) ↔ (P : ℤ) ∣ z + 1 := dvd_add_self_right
    simp only [hf, e]
    split_ifs with on
    · rfl
    set c := (z + 1).toNat with hc
    set b := ((N : ℤ) - (z + 1) - P).toNat with hb
    have cz : (c : ℤ) = z + 1 := Int.toNat_of_nonneg (by omega)
    have bz : (b : ℤ) = (N : ℤ) - (z + 1) - P := Int.toNat_of_nonneg (by omega)
    have cP : ¬P ∣ c := fun k => on (by rw [← cz]; exact_mod_cast k)
    have pair := counted_pair_of_second_off_grid data LD pQ low mN pre vP room last cut div
      (b := b) (c := c) (by omega) (by omega) (by omega) (by omega) cP
    unfold tabC zent
    rw [show (N : ℤ) - (z + 1 + P) = b by omega, show z + 1 + P + (0 : ℕ) = (c + P : ℕ) by omega,
      show (N : ℤ) - (z + 1) = (b + P : ℕ) by omega, show z + 1 + (0 : ℕ) = c by omega]
    simpa only [Int.natCast_nonneg, and_self, ite_true, Int.toNat_natCast] using pair.symm
  have P0 : 0 < P := by omega
  have eq := eq_of_fitted_steps (f := fun z => f (z + 1)) (P := (P : ℤ)) (M := (N : ℤ) - 2)
    (by exact_mod_cast P0)
    (fun z z0 zM => by
      rw [show z + (P : ℤ) + 1 = z + 1 + P by ring]
      exact step z z0 zM)
    (x := x - 1) (y := y - 1) (by omega) (by omega) (by omega) (by omega)
    (by rwa [show y - 1 - (x - 1) = y - x by ring])
  have offy : ¬(P : ℤ) ∣ y := fun c => off (by
    have := c.sub d
    rwa [sub_sub_cancel] at this)
  simpa only [sub_add_cancel, hf, ite_eq_right off, ite_eq_right offy] using eq

/-- **The measured period on the new component** at positive reach, from the actual pre-change
arrays.  The leading grade is compared only at proper positions `0 < x, y < N`. -/
theorem measured_of_pre_change (data : Entry h m N Q t D q₀) (LD : LeadingData h m N p l A)
    (pQ : p ∣ Q) (low : 2 * Q + p ≤ m) (mN : m ≤ N) (pre : Prepared h m Q p X Y)
    (divisor : directPrefixDivisor X m p (N - m - δ) = P)
    (δH : δ < N - m) (gP : g ∣ P) (gH : g ∣ N - m) (gap : a + δ ≤ g) {f : ℤ → HField}
    (C : LeadingComponent δ P g a f (tabX X N δ 0))
    (carrier : ∀ i, tabX X N δ 0 i ≠ 0 → ¬Excluded P (N - m : ℕ) i →
      ¬Excluded P (N - m : ℕ) (N + δ - i) → (a : ℤ) ∣ i) :
    ∃ k : ℕ, 0 < k ∧ (k : ℤ) ∣ (a : ℤ) ∧
      AddSubgroup.closure (insert (a : ℤ) (retainedExponents N (N - m : ℕ) δ P a (tabX X N δ)))
        = AddSubgroup.zmultiples (k : ℤ) ∧
      SmallSquareData N (N - m : ℕ) δ P k a (tabC Y N) (tabX X N δ) ∧ PositivePeriod N k (tabC Y N) ∧
      ∀ P' : ℤ, P' ∣ (a : ℤ) →
        (∀ (u : ℕ) (i : ℤ), 0 < u → u < a → tabX X N δ u i ≠ 0 → ¬Excluded P (N - m : ℕ) i →
          ¬Excluded P (N - m : ℕ) (N + δ - u - i) → P' ∣ N - i ∧ P' ∣ i - δ + u) →
        P' ∣ (k : ℤ) := by
  have H := arrayFacts data pre
  have Pp : P ∣ p := divisor ▸ Nat.gcd_dvd_left _ _
  have Pm : P ∣ m := Pp.trans LD.p_dvd
  have P0 : 0 < P := Nat.pos_of_dvd_of_pos Pp LD.p_pos
  have g0 : 0 < g := by exact_mod_cast C.h_pos
  have ag : a ∣ g := by exact_mod_cast C.a_dvd_h
  have a0 := C.a_pos
  have aP : a ∣ P := ag.trans gP
  have Q0 : 0 < Q := Nat.pos_of_ne_zero fun c => data.activeX (by
    rw [c]
    unfold ent
    split_ifs
    · exact h.xM_zero_row _
    · rfl)
  have PQ : P ≤ Q := Nat.le_of_dvd Q0 (Pp.trans pQ)
  have pP : P ≤ p := Nat.le_of_dvd LD.p_pos Pp
  have aN : a ∣ N := by
    have := dvd_add (ag.trans gH) (aP.trans Pm)
    rwa [Nat.sub_add_cancel mN] at this
  have HN : N - m ≤ N := Nat.sub_le _ _
  have axis : ∀ i, X i 0 = 0 := fun i => by rw [H.X_skew, H.X_row, neg_zero]
  have old : ∀ i j, i + j < N - δ → X i j ≠ 0 → P ∣ i ∧ P ∣ j := fun i j fit ne =>
    directPrefixDivisor_grid H.X_skew divisor (by omega) ne
  have D1 : SmallSquareData (N : ℤ) (N - m : ℕ) δ P 1 a (tabC Y N) (tabX X N δ) :=
    { l_pos := one_pos
      P_pos := by exact_mod_cast P0
      l_dvd_P := one_dvd _
      l_dvd_N := one_dvd _
      l_dvd_δ := one_dvd _
      P_dvd := by
        rw [← Nat.cast_sub HN, Nat.sub_sub_self mN]
        exact_mod_cast Pm
      a_le := by exact_mod_cast Nat.le_of_dvd P0 aP
      room := by exact_mod_cast (show 3 * P ≤ N by omega)
      δ_nonneg := Int.natCast_nonneg _
      skewW := fun s i => by
        unfold tabC
        rw [zent_skew H.Y_skew ((N : ℤ) - (N - s - i))]
        rw [show (N : ℤ) - s - i + s = N - i by ring,
          show (N : ℤ) - (N - s - i) = i + s by ring, add_neg_cancel]
      skewZ := fun u i => by
        unfold tabX
        rw [zent_skew H.X_skew ((N : ℤ) - (N + δ - u - i))]
        rw [show (N : ℤ) + δ - u - i + u - δ = N - i by ring,
          show (N : ℤ) - (N + δ - u - i) = i + u - δ by ring, add_neg_cancel]
      shift_pos := fun u i ne => by
        unfold tabX zent at ne
        split_ifs at ne with fit
        · by_contra! c
          exact ne (by rw [show i + (u : ℤ) - δ = 0 by omega, Int.toNat_zero, axis])
        · exact (ne rfl).elim
      period := fun s s0 sa x y x0 xN y0 yN d =>
        pre_change_period data LD pQ low mN pre divisor δH gP gH ag g0 gap s s0 sa x y x0 xN y0 yN d
      period_zero := fun x y x0 xN y0 yN d off =>
        pre_change_period_zero data LD pQ low mN pre divisor δH gP gH ag g0 gap a0 x y x0 xN y0 yN
          d off
      grid := fun _ _ _ _ _ _ => ⟨one_dvd _, one_dvd _⟩
      identity := fun r _ i j k sum i0 iN j0 jN k0 kN hi hj hk =>
        post_term_unexcluded (N := N) (H := N - m) (δ := δ) (P := P)
          (by rwa [Nat.sub_sub_self mN]) HN δH.le H.X_skew H.Y_skew
          (by rw [Nat.sub_sub_self mN]; exact H.X_below) H.Y_below H.polarized old axis sum i0 iN
          j0 jN k0 kN hi hj hk }
  exact D1.positive_period_measured C (by exact_mod_cast aN) (by exact_mod_cast gP) carrier

end SkewExistenceAyb.AfterChange
