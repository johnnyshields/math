/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# The genuine simultaneous list: the grouped grid triple

The combinatorial core of `prop:short-history` at the high protected choice with the joint term
present.  With `a i = A_{R-i}`, `b i = J_{R-i}` and the identity `eq:short-group` from the grid
triples at total `2 R s`, the first nonzero `b w`, `w < L`, forces an odd cycle of least period
`r`, with `r ∣ w, L, R`, off which `b` vanishes and on which `a` follows the cycle.
-/

namespace SkewExistenceAyb.History

open Finset

variable {K : Type*} [Field K] [CharZero K]

/-- **Two missing increments.**  An odd `r`-periodic cycle which the step `z`, `r ∤ z`, preserves
off the two classes `0` and `z` is preserved by `z` everywhere. -/
theorem odd_cycle_step (u : ℤ → K) (r : ℕ) (r0 : 0 < r) (per : Function.Periodic u (r : ℤ))
    (odd : ∀ x, u (-x) = -u x) (z : ℤ) (hz : ¬(r : ℤ) ∣ z)
    (step : ∀ j : ℤ, 0 < j → j < r → j ≠ z % r → u (j - z) = u j) :
    Function.Periodic u z := by
  have r0' : (0 : ℤ) < r := by exact_mod_cast r0
  have u0 : u 0 = 0 := by
    have h := odd 0
    rw [neg_zero] at h
    exact CharZero.eq_neg_self_iff.1 h
  set j₀ := z % r with hj₀
  have j0pos : 0 < j₀ := lt_of_le_of_ne (Int.emod_nonneg _ r0'.ne')
    fun h => hz (Int.dvd_of_emod_eq_zero h.symm)
  have j0lt : j₀ < r := Int.emod_lt_of_pos _ r0'
  have mod : ∀ x, u (x % r) = u x := fun x => by
    have := per.sub_int_mul_eq (x := x) (x / r)
    rwa [Int.cast_id, show x - x / r * r = x % r by rw [Int.emod_def, mul_comm]] at this
  set D : ℤ → K := fun x => u x - u (x - z) with hD
  have Dper : Function.Periodic D (r : ℤ) := fun x => by
    simp only [hD]
    rw [per x, show x + r - z = x - z + r by ring, per]
  have Dz : D 0 = u z := by
    simp only [hD]
    rw [u0, zero_sub, zero_sub, odd, neg_neg]
  have Dj : D j₀ = u z := by
    simp only [hD]
    rw [hj₀, mod z, ← mod (z % r - z), Int.sub_emod, Int.emod_emod_of_dvd _ dvd_rfl, sub_self,
      Int.zero_emod, u0, sub_zero]
  -- the sum of `D` over one period vanishes
  have : NeZero r := ⟨r0.ne'⟩
  have shift : ∑ x : ZMod r, u ((x.val : ℤ) - z) = ∑ x : ZMod r, u (x.val : ℤ) := by
    have cast : ∀ y : ℤ, u (((y : ZMod r)).val : ℤ) = u y := fun y => by
      rw [ZMod.val_intCast, mod]
    refine Fintype.sum_equiv (Equiv.subRight (z : ZMod r)) _ _ fun x => ?_
    rw [Equiv.subRight_apply, show x - (z : ZMod r) = (((x.val : ℤ) - z : ℤ) : ZMod r) by
      push_cast
      rw [ZMod.natCast_zmod_val], cast]
  have total : ∑ x : ZMod r, D (x.val : ℤ) = 0 := by
    simp only [hD]
    rw [sum_sub_distrib, shift, sub_self]
  obtain ⟨t, ht⟩ : ∃ t : ℕ, (t : ℤ) = j₀ := ⟨j₀.toNat, Int.toNat_of_nonneg j0pos.le⟩
  have tr : t < r := by omega
  have tval : (((t : ZMod r)).val : ℤ) = j₀ := by
    rw [ZMod.val_natCast_of_lt tr, ht]
  have t0 : (t : ZMod r) ≠ 0 := fun h => by
    rw [h, ZMod.val_zero] at tval
    omega
  have two : ∑ x : ZMod r, D (x.val : ℤ) = u z + u z := by
    rw [Fintype.sum_eq_add (0 : ZMod r) (t : ZMod r) t0.symm, ZMod.val_zero, Nat.cast_zero,
      tval, Dz, Dj]
    rintro x ⟨x0, xt⟩
    have xpos : 0 < (x.val : ℤ) := by
      have := (ZMod.val_ne_zero x).2 x0
      omega
    have xlt : (x.val : ℤ) < r := by exact_mod_cast ZMod.val_lt x
    have xj : (x.val : ℤ) ≠ j₀ := fun h => xt (by
      apply ZMod.val_injective r
      have := tval.trans h.symm
      exact_mod_cast this.symm)
    simp only [hD]
    rw [step _ xpos xlt xj, sub_self]
  have uz : u z = 0 := by
    rw [total] at two
    exact add_self_eq_zero.1 two.symm
  have zero : ∀ x : ℤ, 0 ≤ x → x < r → D x = 0 := by
    intro x x0 xr
    rcases eq_or_lt_of_le x0 with rfl | x0
    · rw [Dz, uz]
    by_cases hx : x = j₀
    · rw [hx, Dj, uz]
    simp only [hD]
    rw [step x x0 xr hx, sub_self]
  intro x
  have h : D (x + z) = 0 := by
    have e := Dper.sub_int_mul_eq (x := x + z) ((x + z) / r)
    rw [Int.cast_id, show x + z - (x + z) / r * r = (x + z) % r by
      rw [Int.emod_def, mul_comm]] at e
    rw [← e]
    exact zero _ (Int.emod_nonneg _ r0'.ne') (Int.emod_lt_of_pos _ r0')
  simp only [hD] at h
  rwa [add_sub_cancel_right, sub_eq_zero] at h

/-- The hypotheses of the high protected choice on `a i = A_{R-i}` and `b i = J_{R-i}`. -/
structure ShortGroup (L R w : ℕ) (a b : ℕ → K) : Prop where
  large : 3 * L + 1 ≤ R
  /-- `w` is the first distance below `L` with `b w ≠ 0`. -/
  w_pos : 0 < w
  w_lt : w < L
  b_w : b w ≠ 0
  first : ∀ i, 0 < i → i < w → b i = 0
  /-- The pivot on the first grid row. -/
  a_one : a 1 ≠ 0
  /-- `eq:short-group`, at protected arguments. -/
  group : ∀ i j, 0 < i → 0 < j → i + j < R → (¬L ∣ R - i ∨ i < L) → (¬L ∣ R - j ∨ j < L) →
    (¬L ∣ i + j ∨ R - L < i + j) →
    (a i + a j) * b (i + j) + (b i + b j) * a (i + j) = a i * b j + a j * b i
  /-- The two lists are disjoint where both ends are protected. -/
  disjoint : ∀ i, 0 < i → i < R → (¬L ∣ R - i ∨ i < L) → (¬L ∣ i ∨ R - L < i) → a i * b i = 0
  /-- `J` is skew. -/
  skew : ∀ i, 0 < i → i < R → b (R - i) = -b i
  /-- The earlier repetition of `J`, except for the multiples of `L` when `L ∣ R`. -/
  rep : ∀ i, 0 < i → i + L < R → (L ∣ R → ¬L ∣ i) → b (i + L) = b i

/-- **The genuine simultaneous list.**  There is `r > 1` dividing `w`, `L` and `R`, and an odd
`r`-periodic cycle `u`, such that off `r ℤ` the list `b` vanishes and `a` is `u`, on `0 < i < R`. -/
theorem short_group_cycle {L R w : ℕ} {a b : ℕ → K} (H : ShortGroup L R w a b) :
    3 ≤ w ∧ ∃ (r : ℕ) (u : ℤ → K), 1 < r ∧ r ∣ w ∧ r ∣ L ∧ r ∣ R ∧
      Function.Periodic u (r : ℤ) ∧ (∀ x, u (-x) = -u x) ∧
      ∀ z, 0 < z → z < R → ¬r ∣ z → b z = 0 ∧ a z = u z := by
  have hR := H.large
  have w0 := H.w_pos
  have wL := H.w_lt
  have small : ∀ i, i < L → (¬L ∣ R - i ∨ i < L) := fun i h => Or.inr h
  have offL : ∀ i, 0 < i → i < L → ¬L ∣ i := fun i i0 iL h => by
    have := Nat.le_of_dvd i0 h
    omega
  have dis : ∀ i, 0 < i → i < L → a i * b i = 0 := fun i i0 iL =>
    H.disjoint i i0 (by omega) (small i iL) (Or.inl (offL i i0 iL))
  have aw : a w = 0 := (mul_eq_zero.1 (dis w w0 wL)).resolve_right H.b_w
  have grp : ∀ i j, 0 < i → 0 < j → i + j < L →
      (a i + a j) * b (i + j) + (b i + b j) * a (i + j) = a i * b j + a j * b i :=
    fun i j i0 j0 h => H.group i j i0 j0 (by omega) (small i (by omega)) (small j (by omega))
      (Or.inl (offL _ (by omega) h))
  have odd_a : ∀ i, 0 < i → i < w → a (w - i) = -a i := by
    intro i i0 iw
    have h := H.group i (w - i) i0 (by omega) (by omega) (small i (by omega))
      (small _ (by omega)) (Or.inl (offL _ (by omega) (by omega)))
    rw [show i + (w - i) = w by omega, aw, H.first i i0 iw, H.first (w - i) (by omega)
      (by omega), mul_zero, mul_zero, mul_zero, add_zero, add_zero] at h
    have := (mul_eq_zero.1 h).resolve_right H.b_w
    linear_combination this
  have w3 : 3 ≤ w := by
    by_contra hw
    have b1 : b 1 = 0 := (mul_eq_zero.1 (dis 1 one_pos (by omega))).resolve_left H.a_one
    rcases (show w = 1 ∨ w = 2 by omega) with h | h
    · exact H.b_w (h ▸ b1)
    · have := odd_a 1 one_pos (by omega)
      rw [h] at this
      exact H.a_one (CharZero.eq_neg_self_iff.1 this)
  refine ⟨w3, ?_⟩
  -- the odd cycle of the first `w` values
  obtain ⟨u, hu⟩ : ∃ u : ℤ → K, u = fun x : ℤ =>
      if x % (w : ℤ) = 0 then 0 else a (x % (w : ℤ)).toNat := ⟨_, rfl⟩
  have wz : (0 : ℤ) < w := by exact_mod_cast w0
  have uw : Function.Periodic u (w : ℤ) := fun x => by
    simp only [hu, Int.add_emod_right]
  have ua : ∀ i : ℕ, 0 < i → i < w → u i = a i := by
    intro i i0 iw
    have e : (i : ℤ) % w = i := Int.emod_eq_of_lt (by omega) (by exact_mod_cast iw)
    simp only [hu, e, Int.toNat_natCast]
    rw [ite_eq_right (by omega)]
  have uodd : ∀ x, u (-x) = -u x := by
    intro x
    simp only [hu]
    by_cases h : x % w = 0
    · rw [ite_eq_left h, ite_eq_left (Int.emod_eq_zero_of_dvd
        (Int.dvd_neg.2 (Int.dvd_of_emod_eq_zero h))), neg_zero]
    have x0 : 0 ≤ x % w := Int.emod_nonneg _ wz.ne'
    have x1 : x % w < w := Int.emod_lt_of_pos _ wz
    have neg : (-x) % w = w - x % w := by
      rw [Int.neg_emod, ite_eq_right fun c => h (Int.emod_eq_zero_of_dvd c)]
      simp
    rw [ite_eq_right h, ite_eq_right (by omega), neg]
    have := odd_a (x % w).toNat (by omega) (by omega)
    rwa [show w - (x % w).toNat = (w - x % w).toNat by omega] at this
  -- its least period
  classical
  have ex : ∃ r : ℕ, 0 < r ∧ Function.Periodic u (r : ℤ) := ⟨w, w0, uw⟩
  set r := Nat.find ex with hr
  have r0 : 0 < r := (Nat.find_spec ex).1
  have ur : Function.Periodic u (r : ℤ) := (Nat.find_spec ex).2
  have least : ∀ p : ℤ, Function.Periodic u p → (r : ℤ) ∣ p := by
    intro p hp
    have r0' : (0 : ℤ) < r := by exact_mod_cast r0
    have rem : Function.Periodic u (p % r) := by
      rw [show p % (r : ℤ) = p - p / r * r by rw [Int.emod_def, mul_comm]]
      exact hp.sub_period (ur.int_mul _)
    refine Int.dvd_of_emod_eq_zero (by_contra fun h => ?_)
    have m0 := Int.emod_nonneg p r0'.ne'
    have m1 := Int.emod_lt_of_pos p r0'
    have := Nat.find_min ex (show (p % r).toNat < r by omega)
    exact this ⟨by omega, by rwa [Int.toNat_of_nonneg m0]⟩
  have rw' : r ∣ w := by exact_mod_cast least w uw
  have rlew : r ≤ w := Nat.le_of_dvd w0 rw'
  have r1 : 1 < r := by
    by_contra h
    have one : r = 1 := by omega
    have h1 : u 1 = 0 := by
      have p1 : Function.Periodic u 1 := by
        have := ur
        rwa [one, Nat.cast_one] at this
      have e := p1 0
      rw [zero_add] at e
      rw [e]
      have := uodd 0
      rw [neg_zero] at this
      exact CharZero.eq_neg_self_iff.1 this
    have := ua 1 one_pos (by omega)
    rw [Nat.cast_one, h1] at this
    exact H.a_one this.symm
  have cast_dvd : ∀ n : ℕ, (r : ℤ) ∣ n ↔ r ∣ n := fun n => Int.natCast_dvd_natCast
  -- below `L`: off `r` the lists are `u` and zero
  have low : ∀ z, 0 < z → z < L → ¬r ∣ z → b z = 0 ∧ a z = u z := by
    intro z
    induction z using Nat.strong_induction_on with
    | _ z ih =>
      intro z0 zL zr
      rcases lt_trichotomy z w with h | h | h
      · exact ⟨H.first z z0 h, (ua z z0 h).symm⟩
      · exact absurd (h ▸ rw') zr
      have zw : ¬r ∣ z - w := fun c => zr (by
        have := Nat.dvd_add c rw'
        rwa [Nat.sub_add_cancel h.le] at this)
      have prev := ih (z - w) (by omega) (by omega) (by omega) zw
      by_cases bz : b z = 0
      · refine ⟨bz, ?_⟩
        have e := grp w (z - w) w0 (by omega) (by omega)
        rw [show w + (z - w) = z by omega, aw, bz, prev.1, mul_zero, zero_add, add_zero,
          mul_zero, zero_add] at e
        have az : a z = a (z - w) := mul_left_cancel₀ H.b_w (by rw [e, mul_comm])
        rw [az, prev.2, Nat.cast_sub h.le]
        exact uw.sub_eq _
      · exfalso
        refine zr ((cast_dvd z).1 (least z (odd_cycle_step u r r0 ur uodd z
          (fun c => zr ((cast_dvd z).1 c)) fun j j0 jr jz => ?_)))
        obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = n := ⟨j.toNat, (Int.toNat_of_nonneg j0.le).symm⟩
        have n0 : 0 < n := by omega
        have nr : n < r := by omega
        have nz : n < z := by omega
        have off : ¬r ∣ z - n := fun c => jz (by
          have h' : (r : ℤ) ∣ (z : ℤ) - n := by
            rw [← Nat.cast_sub nz.le]
            exact (cast_dvd _).2 c
          have e := Int.emod_emod_of_dvd (z : ℤ) (dvd_refl (r : ℤ))
          have m : (n : ℤ) % r = (z : ℤ) % r := Int.ModEq.eq (Int.modEq_iff_dvd.2 h')
          rwa [Int.emod_eq_of_lt (by omega) jr] at m)
        have q := ih (z - n) (by omega) (by omega) (by omega) off
        have e := grp n (z - n) n0 (by omega) (by omega)
        rw [show n + (z - n) = z by omega, H.first n n0 (by omega), q.1, add_zero, zero_mul,
          add_zero, mul_zero, mul_zero, add_zero] at e
        have s := (mul_eq_zero.1 e).resolve_right bz
        rw [← ua n n0 (by omega), q.2, Nat.cast_sub nz.le] at s
        rw [show (n : ℤ) - z = -((z : ℤ) - n) by ring, uodd]
        linear_combination -s
  have bsmall : ∀ z, 0 < z → z < L → b z ≠ 0 → r ∣ z := fun z z0 zL h => by
    by_contra c
    exact h (low z z0 zL c).1
  -- the reflection of `b w`
  have refl : ∃ w' q : ℕ, w' < L ∧ r ∣ w' ∧ q < L ∧ R % L = q ∧
      (w + w' = q ∨ w + w' = L + q) := by
    have L0 : 0 < L := by omega
    have hq : R % L < L := Nat.mod_lt _ L0
    have dm := Nat.mod_add_div R L
    have D3 : 3 ≤ R / L := (Nat.le_div_iff_mul_le L0).2 (by omega)
    set w' := if w ≤ R % L then R % L - w else L + R % L - w with hw'
    have w'L : w' < L := by
      rw [hw']
      split_ifs <;> omega
    have sum : w + w' = R % L ∨ w + w' = L + R % L := by
      rw [hw']
      split_ifs <;> omega
    refine ⟨w', R % L, w'L, ?_, hq, rfl, sum⟩
    rcases Nat.eq_zero_or_pos w' with h | w'0
    · exact h ▸ dvd_zero r
    -- reduce `R - w` to `w'` by the repetition
    have down : ∀ k, w' + k * L < R → b (w' + k * L) = b w' := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        intro h
        rw [show w' + (k + 1) * L = w' + k * L + L by ring] at h ⊢
        rw [H.rep _ (by omega) h fun _ c => offL w' w'0 w'L
          ((Nat.dvd_add_left (dvd_mul_left L k)).1 c), ih (by omega)]
    have e : ∃ k, R - w = w' + k * L := by
      rcases sum with h | h
      · refine ⟨R / L, ?_⟩
        rw [mul_comm]
        omega
      · refine ⟨R / L - 1, ?_⟩
        rw [Nat.sub_mul, one_mul, mul_comm]
        have := Nat.mul_le_mul_left L D3
        omega
    obtain ⟨k, hk⟩ := e
    refine bsmall w' w'0 w'L ?_
    rw [← down k (by omega), ← hk, H.skew w w0 (by omega)]
    exact neg_ne_zero.2 H.b_w
  obtain ⟨w', q, w'L, rw'', qL, hq, sum⟩ := refl
  have L0 : 0 < L := by omega
  have rq : r ∣ q ∨ r ∣ L + q := by
    rcases sum with h | h
    · exact Or.inl (h ▸ Nat.dvd_add rw' rw'')
    · exact Or.inr (h ▸ Nat.dvd_add rw' rw'')
  -- `r ∣ L`
  have rL : r ∣ L := by
    by_contra nL
    have q0 : q ≠ 0 := fun h => by
      rcases rq with c | c
      · rcases sum with s | s
        · omega
        · have : w + w' = L := by omega
          exact nL (this ▸ Nat.dvd_add rw' rw'')
      · exact nL (by simpa [h] using c)
    refine nL ((cast_dvd L).1 (least L (odd_cycle_step u r r0 ur uodd L
      (fun c => nL ((cast_dvd L).1 c)) fun j j0 jr jL => ?_)))
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = n := ⟨j.toNat, (Int.toNat_of_nonneg j0.le).symm⟩
    have n0 : 0 < n := by omega
    have nr : n < r := by omega
    have nw : n < w := by omega
    have nL' : n < L := by omega
    have offr : ¬r ∣ L - n := fun c => jL (by
      have h' : (r : ℤ) ∣ (L : ℤ) - n := by
        rw [← Nat.cast_sub nL'.le]
        exact (cast_dvd _).2 c
      have m : (n : ℤ) % r = (L : ℤ) % r := Int.ModEq.eq (Int.modEq_iff_dvd.2 h')
      rwa [Int.emod_eq_of_lt (by omega) jr] at m)
    have lown := low (L - n) (by omega) (by omega) offr
    -- the value at `L + w - n`
    have bLw : b (L + w - n) = 0 := by
      have h := H.rep (w - n) (by omega) (by omega) fun _ => offL _ (by omega) (by omega)
      rw [show w - n + L = L + w - n by omega] at h
      rw [h, H.first _ (by omega) (by omega)]
    have bL : b (L + w) = b w := by
      rw [add_comm L w]
      exact H.rep w w0 (by omega) fun _ => offL w w0 wL
    have protw : ¬L ∣ L + w - n ∨ R - L < L + w - n := by
      refine Or.inl fun c => ?_
      rw [show L + w - n = L + (w - n) by omega] at c
      exact offL (w - n) (by omega) (by omega) ((Nat.dvd_add_right dvd_rfl).1 c)
    have e1 := H.group w (L - n) w0 (by omega) (by omega) (small w wL)
      (small _ (by omega)) (by rwa [show w + (L - n) = L + w - n by omega])
    rw [show w + (L - n) = L + w - n by omega, aw, bLw, lown.1, mul_zero, zero_add, add_zero,
      mul_zero, zero_add] at e1
    have a1 : a (L + w - n) = a (L - n) := mul_left_cancel₀ H.b_w (by rw [e1, mul_comm])
    have far : ¬L ∣ R - (L + w - n) := by
      intro c
      have le : L + w - n ≤ R := by omega
      have m : (L + w - n) % L = R % L := (Nat.modEq_iff_dvd' le).2 c
      rw [show L + w - n = L + (w - n) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega), hq] at m
      rcases rq with d | d
      · rw [← m] at d
        have := Nat.dvd_sub rw' d
        rw [Nat.sub_sub_self nw.le] at this
        exact absurd (Nat.le_of_dvd n0 this) (by omega)
      · rw [← m, show L + (w - n) = w + (L - n) by omega] at d
        exact offr ((Nat.dvd_add_right rw').1 d)
    have protS : ¬L ∣ L + w ∨ R - L < L + w :=
      Or.inl fun c => offL w w0 wL ((Nat.dvd_add_right dvd_rfl).1 c)
    have e2 := H.group n (L + w - n) n0 (by omega) (by omega) (small n nL') (Or.inl far)
      (by rwa [show n + (L + w - n) = L + w by omega])
    rw [show n + (L + w - n) = L + w by omega, bL, bLw, H.first n n0 nw, add_zero, zero_mul,
      add_zero, mul_zero, mul_zero, add_zero] at e2
    have s := (mul_eq_zero.1 e2).resolve_right H.b_w
    rw [a1, lown.2, ← ua n n0 nw, Nat.cast_sub nL'.le] at s
    rw [show (n : ℤ) - L = -((L : ℤ) - n) by ring, uodd]
    linear_combination -s
  have rR : r ∣ R := by
    have rq' : r ∣ q := by
      rcases rq with c | c
      · exact c
      · exact (Nat.dvd_add_right rL).1 c
    rw [← Nat.mod_add_div R L, hq]
    exact Nat.dvd_add rq' (rL.trans (dvd_mul_right _ _))
  -- all of `0 < z < R`
  have bz : ∀ z, 0 < z → z < R → ¬r ∣ z → b z = 0 := by
    intro z
    induction z using Nat.strong_induction_on with
    | _ z ih =>
      intro z0 zR zr
      by_cases zL : z < L
      · exact (low z z0 zL zr).1
      have zL' : z ≠ L := fun c => zr (c ▸ rL)
      have off : ¬r ∣ z - L := fun c => zr (by
        have := Nat.dvd_add c rL
        rwa [Nat.sub_add_cancel (by omega)] at this)
      have h := H.rep (z - L) (by omega) (by omega) fun _ c => off (rL.trans c)
      rw [Nat.sub_add_cancel (by omega)] at h
      rw [h]
      exact ih (z - L) (by omega) (by omega) (by omega) off
  refine ⟨r, u, r1, rw', rL, rR, ur, uodd, fun z => ?_⟩
  induction z using Nat.strong_induction_on with
  | _ z ih =>
    intro z0 zR zr
    refine ⟨bz z z0 zR zr, ?_⟩
    rcases lt_trichotomy z w with h | h | h
    · exact (ua z z0 h).symm
    · exact absurd (h ▸ rw') zr
    have zw : ¬r ∣ z - w := fun c => zr (by
      have := Nat.dvd_add c rw'
      rwa [Nat.sub_add_cancel h.le] at this)
    have prev := ih (z - w) (by omega) (by omega) (by omega) zw
    have protz : ¬L ∣ z ∨ R - L < z := Or.inl fun c => zr (rL.trans c)
    have protj : ¬L ∣ R - (z - w) ∨ z - w < L := by
      refine Or.inl fun c => zw ?_
      have := Nat.dvd_sub rR (rL.trans c)
      rwa [Nat.sub_sub_self (by omega)] at this
    have e := H.group w (z - w) w0 (by omega) (by omega) (small w wL) protj
      (by rwa [show w + (z - w) = z by omega])
    rw [show w + (z - w) = z by omega, aw, bz z z0 zR zr, prev.1, mul_zero, zero_add, add_zero,
      mul_zero, zero_add] at e
    have az : a z = a (z - w) := mul_left_cancel₀ H.b_w (by rw [e, mul_comm])
    rw [az, prev.2, Nat.cast_sub h.le]
    exact uw.sub_eq _

/-- The hypotheses are satisfiable with nonzero lists: `L = 6`, `R = 21`, `w = 3`. -/
example : ShortGroup (K := ℚ) 6 21 3 (fun i => ![0, 1, -1, 0, 1, -1] (Fin.ofNat 6 i))
    (fun i => ![-1, 0, 0, 1, 0, 0] (Fin.ofNat 6 i)) := by
  have red : ∀ n, Fin.ofNat 6 n = Fin.ofNat 6 (n % 6) := fun n =>
    Fin.ext (by simp [Fin.ofNat])
  have addm : ∀ i j, Fin.ofNat 6 (i + j) = Fin.ofNat 6 i + Fin.ofNat 6 j := fun i j =>
    Fin.ext (by simp [Fin.ofNat, Fin.val_add])
  have zero : ∀ x y : Fin 6,
      ((![0, 1, -1, 0, 1, -1] : Fin 6 → ℚ) x + ![0, 1, -1, 0, 1, -1] y)
          * (![-1, 0, 0, 1, 0, 0] : Fin 6 → ℚ) (x + y)
        + ((![-1, 0, 0, 1, 0, 0] : Fin 6 → ℚ) x + ![-1, 0, 0, 1, 0, 0] y)
          * (![0, 1, -1, 0, 1, -1] : Fin 6 → ℚ) (x + y)
      = (![0, 1, -1, 0, 1, -1] : Fin 6 → ℚ) x * ![-1, 0, 0, 1, 0, 0] y
        + (![0, 1, -1, 0, 1, -1] : Fin 6 → ℚ) y * ![-1, 0, 0, 1, 0, 0] x := by
    intro x y
    fin_cases x <;> fin_cases y <;> norm_num [Fin.reduceAdd]
  have dis : ∀ x : Fin 6, (![0, 1, -1, 0, 1, -1] : Fin 6 → ℚ) x * ![-1, 0, 0, 1, 0, 0] x = 0 := by
    intro x
    fin_cases x <;> norm_num
  have skew : ∀ x y : Fin 6, x + y = 3 →
      (![-1, 0, 0, 1, 0, 0] : Fin 6 → ℚ) x = -![-1, 0, 0, 1, 0, 0] y := by
    intro x y h
    fin_cases x <;> fin_cases y <;> simp_all (config := { decide := true })
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (1 : ℚ) ≠ 0
    norm_num
  · intro i i0 i3
    rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl <;> rfl
  · change (1 : ℚ) ≠ 0
    norm_num
  · intro i j _ _ _ _ _ _
    simp only [addm]
    exact zero _ _
  · intro i _ _ _ _
    exact dis _
  · intro i i0 iR
    refine skew _ _ ?_
    rw [← addm, red, show (21 - i + i) % 6 = 3 by omega]
    rfl
  · intro i _ _ _
    simp only [addm]
    rw [show Fin.ofNat 6 6 = 0 by rfl, add_zero]

end SkewExistenceAyb.History
