/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boxes.RegularLifts
import SkewExistenceAyb.Departures.NextPeriod

/-!
# The completed component of a first failure

The passage of `subsec:component-projection`, a part of the proof of `prop:two-boxes`, from the
constancy of the regular lifts to the next period: the regular values complete to a list `F` on the
cycle of length `L`, odd about `ρ + δ`, satisfying the cyclic identity with the leading list `B`.
A nonzero `F` has a proper least period, and `eq:next-period` follows.
-/

namespace SkewExistenceAyb

namespace RegularLifts

variable {K : Type*} [Field K] [CharZero K] {L ρ δ n : ℕ} [NeZero L] {B : ZMod L → K}
  {x : ℕ → K} (h : RegularLifts L ρ δ n B x)

include h

/-- All the lifts below `n` of a regular residue carry the same value. -/
theorem lift_value {i : ℕ} (hi : 0 < i) (hn : i < n) (r1 : (i : ZMod L) ≠ ρ)
    (r2 : (i : ZMod L) ≠ δ) : x i = x (rep (i : ZMod L)) := by
  have hL := NeZero.pos L
  have lifts : ∀ a m : ℕ, a + m * L < n → (a : ZMod L) ≠ ρ → (a : ZMod L) ≠ δ →
      x (a + m * L) = x a := by
    intro a m
    induction m with
    | zero => simp
    | succ m ih =>
      intro lt a1 a2
      have cm : ((a + m * L : ℕ) : ZMod L) = a := by simp
      have e : a + (m + 1) * L = a + m * L + L := by ring
      rw [e, h.lifts_constant (by omega) (cm.symm ▸ a1) (cm.symm ▸ a2),
        ih (by omega) a1 a2]
  have le : rep (i : ZMod L) ≤ i ∧ L ∣ i - rep (i : ZMod L) := by
    have j0 := rep_pos (i : ZMod L)
    have j1 := rep_le (i : ZMod L)
    have c := rep_cast (i : ZMod L)
    rw [ZMod.natCast_eq_natCast_iff] at c
    have le : rep (i : ZMod L) ≤ i := by
      by_contra lt
      have d := (Nat.modEq_iff_dvd' (by omega : i ≤ rep (i : ZMod L))).1 c.symm
      have := Nat.le_of_dvd (by omega) d
      omega
    exact ⟨le, (Nat.modEq_iff_dvd' le).1 c⟩
  obtain ⟨m, hm⟩ := le.2
  have e : rep (i : ZMod L) + m * L = i := by rw [mul_comm]; omega
  have := lifts (rep (i : ZMod L)) m (e.symm ▸ hn) (by rwa [rep_cast]) (by rwa [rep_cast])
  rwa [e] at this

omit [CharZero K] in
/-- A representative in `(δ, δ + L]` of a residue. -/
theorem exists_rep_above (r : ZMod L) :
    ∃ i : ℕ, δ < i ∧ i < n ∧ 0 < i ∧ (i : ZMod L) = r := by
  have l := h.long
  have j0 := rep_pos (r - (δ : ZMod L))
  have j1 := rep_le (r - (δ : ZMod L))
  refine ⟨δ + rep (r - (δ : ZMod L)), by omega, by omega, by omega, ?_⟩
  rw [Nat.cast_add, rep_cast]; ring

omit [CharZero K] [NeZero L] in
/-- Three lifts below `n` with a prescribed sum. -/
theorem split_three {S : ℕ} (hS : S = n + δ) (m a b c : ℕ) (a0 : 0 < a) (b0 : 0 < b)
    (c0 : 0 < c) (an : a < n) (bn : b < n) (cn : c < n) (e : a + b + c + m * L = S) :
    ∃ a' b' c' : ℕ, 0 < a' ∧ 0 < b' ∧ 0 < c' ∧ a' < n ∧ b' < n ∧ c' < n ∧ a' + b' + c' = S ∧
      (a' : ZMod L) = a ∧ (b' : ZMod L) = b ∧ (c' : ZMod L) = c := by
  have l := h.long
  induction m generalizing a b c with
  | zero => exact ⟨a, b, c, a0, b0, c0, an, bn, cn, by omega, rfl, rfl, rfl⟩
  | succ m ih =>
    have e1 : (m + 1) * L = m * L + L := by ring
    have cl : ∀ y : ℕ, ((y + L : ℕ) : ZMod L) = y := fun y => by simp
    by_cases ha : a + L < n
    · obtain ⟨a', b', c', p1, p2, p3, q1, q2, q3, s, ea, eb, ec⟩ :=
        ih (a + L) b c (by omega) b0 c0 ha bn cn (by omega)
      exact ⟨a', b', c', p1, p2, p3, q1, q2, q3, s, ea.trans (cl a), eb, ec⟩
    by_cases hb : b + L < n
    · obtain ⟨a', b', c', p1, p2, p3, q1, q2, q3, s, ea, eb, ec⟩ :=
        ih a (b + L) c a0 (by omega) c0 an hb cn (by omega)
      exact ⟨a', b', c', p1, p2, p3, q1, q2, q3, s, ea, eb.trans (cl b), ec⟩
    by_cases hc : c + L < n
    · obtain ⟨a', b', c', p1, p2, p3, q1, q2, q3, s, ea, eb, ec⟩ :=
        ih a b (c + L) a0 b0 (by omega) an bn hc (by omega)
      exact ⟨a', b', c', p1, p2, p3, q1, q2, q3, s, ea, eb, ec.trans (cl c)⟩
    omega

omit [CharZero K] [NeZero L] in
/-- Two lifts below `n` with a prescribed sum. -/
theorem split_two {S : ℕ} (hS : S ≤ n + δ) (m a b : ℕ) (a0 : 0 < a) (b0 : 0 < b)
    (an : a < n) (bn : b < n) (e : a + b + m * L = S) :
    ∃ a' b' : ℕ, 0 < a' ∧ 0 < b' ∧ a' < n ∧ b' < n ∧ a' + b' = S ∧
      (a' : ZMod L) = a ∧ (b' : ZMod L) = b := by
  have l := h.long
  induction m generalizing a b with
  | zero => exact ⟨a, b, a0, b0, an, bn, by omega, rfl, rfl⟩
  | succ m ih =>
    have e1 : (m + 1) * L = m * L + L := by ring
    have cl : ∀ y : ℕ, ((y + L : ℕ) : ZMod L) = y := fun y => by simp
    by_cases ha : a + L < n
    · obtain ⟨a', b', p1, p2, q1, q2, s, ea, eb⟩ :=
        ih (a + L) b (by omega) b0 ha bn (by omega)
      exact ⟨a', b', p1, p2, q1, q2, s, ea.trans (cl a), eb⟩
    by_cases hb : b + L < n
    · obtain ⟨a', b', p1, p2, q1, q2, s, ea, eb⟩ :=
        ih a (b + L) a0 (by omega) an hb (by omega)
      exact ⟨a', b', p1, p2, q1, q2, s, ea, eb.trans (cl b)⟩
    omega

/-- **The completed component.**  The regular values complete to a list on the cycle, odd about
`ρ + δ`, which satisfies the cyclic identity with `B` on the triples having at most one argument
at `ρ`, vanishes at `ρ` when `ρ ≡ δ`, and agrees with `x` at `ρ` otherwise. -/
theorem exists_completion :
    ∃ F : ZMod L → K,
      (∀ i : ℕ, 0 < i → i < n → (i : ZMod L) ≠ ρ → (i : ZMod L) ≠ δ → F i = x i) ∧
      (∀ r, F (ρ + δ - r) = -F r) ∧
      F ρ = (if (ρ : ZMod L) = δ then 0 else x ρ) ∧
      (∀ i j k, i + j + k = (ρ : ZMod L) + δ → ¬(i = ρ ∧ j = ρ) → ¬(j = ρ ∧ k = ρ) →
        ¬(i = ρ ∧ k = ρ) →
        F i * (B j + B k) + F j * (B k + B i) + F k * (B i + B j) = 0) := by
  classical
  have l := h.long
  have rl := h.rho_lt
  have hL := NeZero.pos L
  set t : ZMod L := (δ : ZMod L) with ht
  set F : ZMod L → K := fun r =>
    if r = (ρ : ZMod L) then (if (ρ : ZMod L) = t then 0 else x ρ)
    else if r = t then -x ρ else x (rep r) with hF
  have Freg : ∀ r : ZMod L, r ≠ ρ → r ≠ t → F r = x (rep r) := fun r r1 r2 => by
    simp only [hF, ite_eq_right r1, ite_eq_right r2]
  have val : ∀ i : ℕ, 0 < i → i < n → (i : ZMod L) ≠ ρ → (i : ZMod L) ≠ t → F i = x i :=
    fun i i0 il r1 r2 => by rw [Freg _ r1 r2, ← h.lift_value i0 il r1 r2]
  have Fρ : F ρ = (if (ρ : ZMod L) = t then 0 else x ρ) := by simp only [hF, ite_true]
  have Ft : (ρ : ZMod L) ≠ t → F t = -F ρ := fun ne => by
    simp only [hF, ite_eq_right (Ne.symm ne), ite_eq_right ne, ite_true]
  have odd : ∀ r, F (ρ + t - r) = -F r := by
    intro r
    by_cases r1 : r = ρ
    · rw [r1, add_sub_cancel_left]
      by_cases e : (ρ : ZMod L) = t
      · rw [← e, Fρ, ite_eq_left e, neg_zero]
      · exact Ft e
    by_cases r2 : r = t
    · rw [r2, add_sub_cancel_right]
      by_cases e : (ρ : ZMod L) = t
      · rw [← e, Fρ, ite_eq_left e, neg_zero]
      · rw [Ft e, neg_neg]
    obtain ⟨i, id, il, i0, ci⟩ := h.exists_rep_above r
    have cm : ((n + δ - i : ℕ) : ZMod L) = ρ + t - r := by
      rw [h.cast_compl (m := n + δ - i) (a := i) (by omega), ci]
    have m1 : (ρ : ZMod L) + t - r ≠ ρ := fun e => r2 (by linear_combination -e)
    have m2 : (ρ : ZMod L) + t - r ≠ t := fun e => r1 (by linear_combination -e)
    rw [← cm, val _ (by omega) (by omega) (cm.symm ▸ m1) (cm.symm ▸ m2), h.skew_all (by omega),
      ← ci, val i i0 il (ci.symm ▸ r1) (ci.symm ▸ r2)]
  refine ⟨F, val, odd, Fρ, ?_⟩
  -- a term of the identity may be read on a lift, also at the residue `δ`
  have term : ∀ (a : ℕ) (u v : ZMod L), 0 < a → a < n → (a : ZMod L) ≠ ρ →
      (a : ZMod L) + u + v = ρ + t → F a * (B u + B v) = x a * (B u + B v) := by
    intro a u v a0 al a1 s
    by_cases a2 : (a : ZMod L) = t
    · have : v = ρ - u := by linear_combination s - a2
      rw [this, h.odd, add_neg_cancel, mul_zero, mul_zero]
    · rw [val a a0 al a1 a2]
  have zero : ∀ j k : ZMod L, j + k = t → j ≠ ρ → k ≠ ρ →
      F ρ * (B j + B k) + F j * (B k + B ρ) + F k * (B ρ + B j) = 0 := by
    intro j k s j1 k1
    have hr : ∀ r : ZMod L, (rep r : ZMod L) = r ∧ 0 < rep r ∧ rep r < n := fun r =>
      ⟨rep_cast r, rep_pos r, by have := rep_le r; omega⟩
    obtain ⟨cj, j0, jl⟩ := hr j
    obtain ⟨ck, k0, kl⟩ := hr k
    have jL := rep_le j
    have kL := rep_le k
    have cong : ((n + δ - ρ : ℕ) : ZMod L) = ((rep j + rep k : ℕ) : ZMod L) := by
      rw [h.cast_compl (m := n + δ - ρ) (a := ρ) (by omega), add_sub_cancel_left, Nat.cast_add,
        cj, ck, s]
    rw [ZMod.natCast_eq_natCast_iff] at cong
    obtain ⟨m, hm⟩ := (Nat.modEq_iff_dvd' (by omega : rep j + rep k ≤ n + δ - ρ)).1 cong.symm
    have hm' : m * L = n + δ - ρ - (rep j + rep k) := by rw [mul_comm, hm]
    obtain ⟨a, b, a0, b0, al, bl, sum, ca, cb⟩ := h.split_two (S := n + δ - ρ) (by omega) m
      (rep j) (rep k) j0 k0 jl kl (by omega)
    rw [cj] at ca
    rw [ck] at cb
    have tri := h.triple ρ a b (by omega) (by omega) al.le bl.le (Or.inl rfl) (ca.symm ▸ j1)
      (cb.symm ▸ k1)
    have t1 := term a k ρ a0 al (ca.symm ▸ j1) (by rw [ca]; linear_combination s)
    have t2 := term b ρ j b0 bl (cb.symm ▸ k1) (by rw [cb]; linear_combination s)
    have t0 : F ρ * (B j + B k) = x ρ * (B j + B k) := by
      by_cases e : (ρ : ZMod L) = t
      · have : k = ρ - j := by linear_combination s - e
        rw [this, h.odd, add_neg_cancel, mul_zero, mul_zero]
      · rw [Fρ, ite_eq_right e]
    rw [ca] at t1
    rw [cb] at t2
    rw [ca, cb] at tri
    rw [t0, t1, t2]
    exact tri
  intro i j k s n1 n2 n3
  by_cases i1 : i = ρ
  · have j1 : j ≠ ρ := fun e => n1 ⟨i1, e⟩
    have k1 : k ≠ ρ := fun e => n3 ⟨i1, e⟩
    rw [i1]
    exact zero j k (by linear_combination s - i1) j1 k1
  by_cases j1 : j = ρ
  · have k1 : k ≠ ρ := fun e => n2 ⟨j1, e⟩
    have := zero k i (by linear_combination s - j1) k1 i1
    rw [j1]
    linear_combination this
  by_cases k1 : k = ρ
  · have := zero i j (by linear_combination s - k1) i1 j1
    rw [k1]
    linear_combination this
  have hr : ∀ r : ZMod L, (rep r : ZMod L) = r ∧ 0 < rep r ∧ rep r < n := fun r =>
    ⟨rep_cast r, rep_pos r, by have := rep_le r; omega⟩
  obtain ⟨ci, i0, il⟩ := hr i
  obtain ⟨cj, j0, jl⟩ := hr j
  obtain ⟨ck, k0, kl⟩ := hr k
  have iL := rep_le i
  have jL := rep_le j
  have kL := rep_le k
  have cong : ((n + δ : ℕ) : ZMod L) = ((rep i + rep j + rep k : ℕ) : ZMod L) := by
    rw [Nat.cast_add n, h.center, Nat.cast_add, Nat.cast_add, ci, cj, ck, s]
  rw [ZMod.natCast_eq_natCast_iff] at cong
  obtain ⟨m, hm⟩ := (Nat.modEq_iff_dvd' (by omega : rep i + rep j + rep k ≤ n + δ)).1 cong.symm
  have hm' : m * L = n + δ - (rep i + rep j + rep k) := by rw [mul_comm, hm]
  obtain ⟨a, b, c, a0, b0, c0, al, bl, cl, sum, ca, cb, cc⟩ := h.split_three (S := n + δ) rfl m
    (rep i) (rep j) (rep k) i0 j0 k0 il jl kl (by omega)
  rw [ci] at ca
  rw [cj] at cb
  rw [ck] at cc
  have tri := h.triple a b c sum al.le bl.le cl.le (Or.inr (ca.symm ▸ i1)) (cb.symm ▸ j1)
    (cc.symm ▸ k1)
  have t1 := term a j k a0 al (ca.symm ▸ i1) (by rw [ca]; linear_combination s)
  have t2 := term b k i b0 bl (cb.symm ▸ j1) (by rw [cb]; linear_combination s)
  have t3 := term c i j c0 cl (cc.symm ▸ k1) (by rw [cc]; linear_combination s)
  rw [ca] at t1
  rw [cb] at t2
  rw [cc] at t3
  rw [ca, cb, cc] at tri
  rw [t1, t2, t3]
  exact tri

/-- The value of the list at a lift of the zero residue vanishes: `x L = 0` when `ρ` and `δ` are
both nonzero on the cycle. -/
theorem x_period_zero (hρ : (ρ : ZMod L) ≠ 0) (ht : (δ : ZMod L) ≠ 0) : x L = 0 := by
  by_cases hb : B 0 = 0
  · exact h.xL_zero_zero hb hρ ht
  · exact (h.smul (B 0)⁻¹ (inv_ne_zero hb)).xL_zero_one (inv_mul_cancel₀ hb) ht

/-- **A first failure has a proper period** (`subsec:component-projection`).  The completion `F`
of the regular values satisfies the cyclic identity on all triples of sum `ρ + δ`.  If it is not
zero it has a least period `q`, a proper nonunit divisor of `L` and of `ρ`, off whose multiples
`B` equals its lift average; and `F` is blank on `[0, δ]`, so `δ < q`. -/
theorem first_failure :
    ∃ F : ZMod L → K,
      (∀ i : ℕ, 0 < i → i < n → (i : ZMod L) ≠ ρ → (i : ZMod L) ≠ δ → F i = x i) ∧
      (∀ r, F (ρ + δ - r) = -F r) ∧
      (∀ i j k, i + j + k = (ρ : ZMod L) + δ →
        F i * (B j + B k) + F j * (B k + B i) + F k * (B i + B j) = 0) ∧
      (F ≠ 0 → ∃ q : ℕ, 1 < q ∧ q < L ∧ q ∣ L ∧ (q : ZMod L) ∣ ρ ∧ δ < q ∧
        (∀ p, Function.Periodic F p ↔ (q : ZMod L) ∣ p) ∧
        (∀ a : ℕ, a ≤ δ → F a = 0) ∧
        ∀ y, ¬(q : ZMod L) ∣ y →
          ((L / q : ℕ) : K) * B y = ∑ j ∈ Finset.range (L / q), B (y - j * q)) := by
  have l := h.long
  have rl := h.rho_lt
  have hL := NeZero.pos L
  obtain ⟨F, val, odd, Fρ, part⟩ := h.exists_completion
  have oddσ : ∀ r, F ((ρ : ZMod L) - -(δ : ZMod L) - r) = -F r := fun r => by
    rw [sub_neg_eq_add]; exact odd r
  have full := cycle_completion B F (ρ : ZMod L) (-(δ : ZMod L)) h.odd oddσ
    (fun i j k s => part i j k (by rw [s, sub_neg_eq_add]))
  have full' : ∀ i j k, i + j + k = (ρ : ZMod L) + δ →
      F i * (B j + B k) + F j * (B k + B i) + F k * (B i + B j) = 0 :=
    fun i j k s => full i j k (by rw [s, sub_neg_eq_add])
  refine ⟨F, val, odd, full', fun F0 => ?_⟩
  obtain ⟨q, q1, qL, qd, qρ, per, avg⟩ := completion_separation B F (ρ : ZMod L)
    (-(δ : ZMod L)) h.odd oddσ F0 h.least (fun i j k s => part i j k (by rw [s, sub_neg_eq_add]))
  have pF : Function.Periodic F (q : ZMod L) := (per _).2 dvd_rfl
  have pρ : Function.Periodic F (ρ : ZMod L) := (per _).2 qρ
  -- the completion vanishes at zero
  have F00 : F 0 = 0 := by
    have Fρ0 : F 0 = F ρ := by
      have := pρ 0
      rw [zero_add] at this
      exact this.symm
    have two : ∀ b : K, b = -b → b = 0 := by
      intro b e
      have : (2 : K) * b = 0 := by linear_combination e
      exact (mul_eq_zero.1 this).resolve_left two_ne_zero
    by_cases e : (ρ : ZMod L) = δ
    · rw [Fρ0, Fρ, ite_eq_left e]
    by_cases hρ : (ρ : ZMod L) = 0
    · have ρ0 : ρ = 0 := by
        rw [ZMod.natCast_eq_zero_iff] at hρ
        exact Nat.eq_zero_of_dvd_of_lt hρ rl
      rw [Fρ0, Fρ, ite_eq_right e, ρ0]
      exact h.zero 0 (Or.inl (Nat.zero_le _))
    by_cases ht : (δ : ZMod L) = 0
    · have o := odd ρ
      rw [add_sub_cancel_left, ht, ← Fρ0] at o
      exact two _ o
    have := val L hL (by omega) (by rw [ZMod.natCast_self]; exact Ne.symm hρ)
      (by rw [ZMod.natCast_self]; exact Ne.symm ht)
    rw [ZMod.natCast_self] at this
    rw [this, h.x_period_zero hρ ht]
  have Fρ0 : F ρ = 0 := by
    have := pρ 0
    rw [zero_add] at this
    rw [this, F00]
  have Ft : F δ = 0 := by
    have := odd ρ
    rwa [add_sub_cancel_left, Fρ0, neg_zero] at this
  have blank : ∀ a : ℕ, a ≤ δ → F a = 0 := by
    intro a ad
    by_cases a0 : (a : ZMod L) = 0
    · rw [a0, F00]
    by_cases a1 : (a : ZMod L) = ρ
    · rw [a1, Fρ0]
    by_cases a2 : (a : ZMod L) = δ
    · rw [a2, Ft]
    have pos : 0 < a := Nat.pos_of_ne_zero fun e => a0 (by rw [e, Nat.cast_zero])
    rw [val a pos (by omega) a1 a2, h.zero a (Or.inl ad)]
  have δq : δ < q := by
    by_contra c
    refine F0 (funext fun r => ?_)
    have e : r = (r.val % q : ℕ) + (r.val / q : ℕ) * (q : ZMod L) := by
      rw [← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div', ZMod.natCast_zmod_val]
    have := Nat.mod_lt r.val (show 0 < q by omega)
    rw [e, pF.nat_mul (r.val / q), blank _ (by omega)]
    rfl
  exact ⟨q, q1, qL, qd, qρ, δq, per, blank, avg⟩

/-- **The next period from a first failure** (`eq:next-period`).  With `δ > 0`, a nonzero
completion `F` of period `q` and a nonzero lift average of `B` modulo `q`, the average has a least
period `P` with `3 ≤ P < q`, `P ∣ q, δ`, and `F` vanishes off the multiples of `P`; so two lifts of
a regular residue off `P` carry no value.  With `a₀ = gcd (q, supp F)`, `P ∣ a₀ ∣ δ` and
`δ + 3 a₀ ≤ q`. -/
theorem first_failure_next_period (δ0 : 0 < δ) {i : ℕ} (i0 : 0 < i) (il : i < n)
    (r1 : (i : ZMod L) ≠ ρ) (r2 : (i : ZMod L) ≠ δ) (xi : x i ≠ 0) :
    ∃ F : ZMod L → K,
      (∀ i : ℕ, 0 < i → i < n → (i : ZMod L) ≠ ρ → (i : ZMod L) ≠ δ → F i = x i) ∧
      F ≠ 0 ∧ ∃ q : ℕ, 1 < q ∧ q < L ∧ q ∣ L ∧ (q : ZMod L) ∣ ρ ∧ δ < q ∧
        (liftSum q B ≠ 0 → ∃ P : ℕ, 3 ≤ P ∧ P < q ∧ P ∣ q ∧ P ∣ δ ∧
          (∀ p : ℕ, (∀ y, liftSum q B (y + p) = liftSum q B y) ↔ P ∣ p) ∧
          (∀ a : ℕ, ¬P ∣ a → F a = 0) ∧
          ∀ a0 : ℕ, a0 ∣ q → (∀ a : ℕ, F a ≠ 0 → a0 ∣ a) →
            (∀ g : ℕ, g ∣ q → (∀ a : ℕ, F a ≠ 0 → g ∣ a) → g ∣ a0) →
            P ∣ a0 ∧ a0 ∣ δ ∧ δ + 3 * a0 ≤ q) := by
  obtain ⟨F, val, odd, full, fail⟩ := h.first_failure
  have F0 : F ≠ 0 := fun e => xi (by rw [← val i i0 il r1 r2, e]; rfl)
  obtain ⟨q, q1, qL, qd, qρ, δq, per, blank, -⟩ := fail F0
  have : NeZero q := ⟨by omega⟩
  exact ⟨F, val, F0, q, q1, qL, qd, qρ, δq, fun avg =>
    next_period qd B F (ρ : ZMod L) δ δ0 δq qρ h.odd odd F0 per blank full avg⟩

end RegularLifts

/-- An instance with a nonzero list: `L = 6`, `ρ = 3`, `δ = 0`, `n = 21`, so that the hypotheses
of `RegularLifts.first_failure` hold with a nonzero completion. -/
theorem regularLifts_nonzero :
    ∃ (B : ZMod 6 → ℚ) (x : ℕ → ℚ), RegularLifts 6 3 0 21 B x ∧ x 1 ≠ 0 := by
  set Bz : ZMod 6 → ℤ := fun r => if r = 0 then 1 else if r = 3 then -1 else 0 with hBz
  set Wz : ZMod 6 → ℤ := fun r =>
    if r = 1 ∨ r = 4 then 1 else if r = 2 ∨ r = 5 then -1 else 0 with hWz
  set Bv : ZMod 6 → ℚ := fun r => Bz r with hBv
  set W : ZMod 6 → ℚ := fun r => Wz r with hW
  set x : ℕ → ℚ := fun i => if i < 21 then W i else 0 with hx
  have c21 : ((21 : ℕ) : ZMod 6) = 3 := by decide
  have xW : ∀ i ≤ 21, x i = W i := by
    intro i hi
    rcases hi.lt_or_eq with c | c
    · simp only [hx, ite_eq_left c]
    · have : W ((21 : ℕ) : ZMod 6) = 0 := by
        have z : Wz 3 = 0 := by decide
        rw [c21]; simp only [hW, z, Int.cast_zero]
      rw [c, this]; simp [hx]
  have Wodd : ∀ r : ZMod 6, W (3 - r) = -W r := by
    have z : ∀ r : ZMod 6, Wz (3 - r) = -Wz r := by decide
    exact fun r => by simp only [hW, z, Int.cast_neg]
  have key : ∀ a b c : ZMod 6, a + b + c = 3 →
      W a * (Bv b + Bv c) + W b * (Bv c + Bv a) + W c * (Bv a + Bv b) = 0 := by
    have z : ∀ a b : ZMod 6, Wz a * (Bz b + Bz (3 - a - b)) + Wz b * (Bz (3 - a - b) + Bz a)
        + Wz (3 - a - b) * (Bz a + Bz b) = 0 := by decide
    intro a b c s
    obtain rfl : c = 3 - a - b := by linear_combination s
    simp only [hW, hBv]
    exact_mod_cast z a b
  refine ⟨Bv, x, ?_, ?_⟩
  swap
  · have : W ((1 : ℕ) : ZMod 6) = 1 := by
      have z : Wz 1 = 1 := by decide
      rw [Nat.cast_one]; simp only [hW, z, Int.cast_one]
    rw [xW 1 (by omega), this]; exact one_ne_zero
  refine
    { rho_lt := by omega
      least := fun p hp => ?_
      odd := fun i => ?_
      center := c21
      long := by omega
      zero := fun i hi => ?_
      skew := fun i h1 h2 => ?_
      triple := fun i j k s i1 j1 k1 _ _ _ => ?_ }
  · have z : ∀ p : ZMod 6, (∀ y, Bz (y + p) = Bz y) → p = 0 := by decide
    exact z p fun y => Int.cast_injective (α := ℚ) (hp y)
  · have z : ∀ i : ZMod 6, Bz (((3 : ℕ) : ZMod 6) - i) = -Bz i := by decide
    simp only [hBv, z, Int.cast_neg]
  · rcases hi with hi | hi
    · obtain rfl : i = 0 := by omega
      have z : Wz 0 = 0 := by decide
      rw [xW 0 (by omega), Nat.cast_zero]; simp only [hW, z, Int.cast_zero]
    · simp only [hx, ite_eq_right (show ¬i < 21 by omega)]
  · have c : ((21 + 0 - i : ℕ) : ZMod 6) = 3 - i := by
      rw [Nat.cast_sub (by omega), Nat.add_zero, c21]
    rw [xW i h2.le, xW _ (by omega), c, Wodd, add_neg_cancel]
  · rw [xW i i1, xW j j1, xW k k1]
    refine key _ _ _ ?_
    have := congrArg (fun m : ℕ => (m : ZMod 6)) s
    simpa only [Nat.cast_add, c21, Nat.cast_zero, add_zero] using this

end SkewExistenceAyb
