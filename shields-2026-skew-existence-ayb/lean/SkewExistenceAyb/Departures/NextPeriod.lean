/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Departures.CompletionSeparation

/-!
# The next period

The restart paragraph of `subsec:component-projection`, towards `prop:two-boxes`: after a first
failure with completed component `f` of least period `h`, the known list is averaged on the
lifts modulo `h`, and the separation lemma with the two roles exchanged gives the next period,
`eq:next-period`.
-/

namespace SkewExistenceAyb

open Finset

variable {K : Type*} [Field K] [CharZero K] {d h : ℕ} [NeZero d] [NeZero h]

/-- The sum of a list over the lifts modulo `h`. -/
def liftSum (h : ℕ) (B : ZMod d → K) (y : ZMod d) : K :=
  ∑ a ∈ range (d / h), B (y + a * h)

omit [CharZero K] [NeZero d] [NeZero h] in
theorem liftSum_periodic (hd : h ∣ d) (B : ZMod d → K) :
    Function.Periodic (liftSum h B) (h : ZMod d) := by
  intro y
  unfold liftSum
  have top : ((d / h : ℕ) : ZMod d) * h = 0 := by
    rw [← Nat.cast_mul, Nat.div_mul_cancel hd, ZMod.natCast_self]
  have e : ∀ a : ℕ, y + h + a * h = y + ((a + 1 : ℕ) : ZMod d) * h := fun a => by
    push_cast
    ring
  rw [sum_congr rfl fun a _ => by rw [e]]
  have s1 := sum_range_succ' (fun a => B (y + (a : ZMod d) * h)) (d / h)
  have s2 := sum_range_succ (fun a => B (y + (a : ZMod d) * h)) (d / h)
  rw [s2, top, Nat.cast_zero, zero_mul] at s1
  exact (add_right_cancel s1).symm

omit [CharZero K] [NeZero d] [NeZero h] in
theorem liftSum_periodic_nat (hd : h ∣ d) (B : ZMod d → K) (y : ZMod d) (a : ℕ) :
    liftSum h B (y + a * h) = liftSum h B y ∧ liftSum h B (y - a * h) = liftSum h B y := by
  have p := (liftSum_periodic hd B).nat_mul a
  exact ⟨p y, p.sub_eq y⟩

omit [NeZero h] in
/-- **The lifted identity.**  A list of period `h` and the lift sums of the other satisfy the
coefficient equation on the triples of the given sum. -/
theorem lift_identity (hd : h ∣ d) (B F : ZMod d → K) (s : ZMod d)
    (per : Function.Periodic F (h : ZMod d))
    (heq : ∀ i j k, i + j + k = s →
      F i * (B j + B k) + F j * (B k + B i) + F k * (B i + B j) = 0)
    (i j k : ZMod d) (hs : i + j + k = s) :
    F i * (liftSum h B j + liftSum h B k) + F j * (liftSum h B k + liftSum h B i)
      + F k * (liftSum h B i + liftSum h B j) = 0 := by
  have h0 : 0 < d / h := Nat.div_pos (Nat.le_of_dvd (NeZero.pos d) hd)
    (Nat.pos_of_dvd_of_pos hd (NeZero.pos d))
  have pF : ∀ (y : ZMod d) (a : ℕ), F (y + a * h) = F y ∧ F (y - a * h) = F y := fun y a =>
    ⟨per.nat_mul a y, (per.nat_mul a).sub_eq y⟩
  set m : K := ((d / h : ℕ) : K) with hm
  have m0 : m ≠ 0 := Nat.cast_ne_zero.2 h0.ne'
  -- sum over the lifts of the second argument
  have one : ∀ i j k, i + j + k = s →
      F i * (liftSum h B j + ∑ a ∈ range (d / h), B (k - a * h))
        + F j * ((∑ a ∈ range (d / h), B (k - a * h)) + m * B i)
        + F k * (m * B i + liftSum h B j) = 0 := by
    intro i j k hs
    have z : ∑ a ∈ range (d / h), (F i * (B (j + a * h) + B (k - a * h))
        + F j * (B (k - a * h) + B i) + F k * (B i + B (j + a * h))) = 0 := by
      refine sum_eq_zero fun a _ => ?_
      have := heq i (j + a * h) (k - a * h) (by rw [← hs]; ring)
      rwa [(pF j a).1, (pF k a).2] at this
    simp only [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul] at z
    exact z
  have back : ∀ y : ZMod d, ∑ a ∈ range (d / h), B (y - a * h) = liftSum h B y := by
    intro y
    unfold liftSum
    refine sum_nbij' (fun a => (d / h - a) % (d / h)) (fun a => (d / h - a) % (d / h))
      (fun a _ => mem_range.2 (Nat.mod_lt _ h0)) (fun a _ => mem_range.2 (Nat.mod_lt _ h0))
      (fun a ha => ?_) (fun a ha => ?_) fun a ha => ?_
    all_goals have la : a < d / h := by simpa using ha
    · rcases Nat.eq_zero_or_pos a with rfl | p
      · simp
      · rw [Nat.mod_eq_of_lt (show d / h - a < d / h by omega),
          Nat.mod_eq_of_lt (show d / h - (d / h - a) < d / h by omega)]
        omega
    · rcases Nat.eq_zero_or_pos a with rfl | p
      · simp
      · rw [Nat.mod_eq_of_lt (show d / h - a < d / h by omega),
          Nat.mod_eq_of_lt (show d / h - (d / h - a) < d / h by omega)]
        omega
    · have top : ((d / h : ℕ) : ZMod d) * h = 0 := by
        rw [← Nat.cast_mul, Nat.div_mul_cancel hd, ZMod.natCast_self]
      congr 1
      rcases Nat.eq_zero_or_pos a with rfl | p
      · simp
      · rw [Nat.mod_eq_of_lt (show d / h - a < d / h by omega), Nat.cast_sub la.le, sub_mul,
          top, zero_sub, sub_eq_add_neg]
  have two : ∑ b ∈ range (d / h), (F i * (liftSum h B j + liftSum h B (k - b * h))
      + F j * (liftSum h B (k - b * h) + m * B (i + b * h))
      + F k * (m * B (i + b * h) + liftSum h B j)) = 0 := by
    refine sum_eq_zero fun b _ => ?_
    have := one (i + b * h) j (k - b * h) (by rw [← hs]; ring)
    rwa [back, (pF i b).1, (pF k b).2] at this
  have c1 : ∑ b ∈ range (d / h), liftSum h B (k - b * h) = m * liftSum h B k := by
    rw [sum_congr rfl fun b _ => (liftSum_periodic_nat hd B k b).2, sum_const, card_range,
      nsmul_eq_mul]
  have c2 : ∑ b ∈ range (d / h), B (i + b * h) = liftSum h B i := rfl
  simp only [sum_add_distrib, mul_add, ← mul_sum, sum_const, card_range, nsmul_eq_mul, ← hm,
    c1, c2] at two
  refine (mul_eq_zero.1 (show m * _ = 0 from ?_)).resolve_left m0
  linear_combination two

/-- **The next period** (`eq:next-period`).  `B` is odd about `ρ`; the completed component `F`
is odd about `ρ + δ`, has least period `h ∣ d, ρ` and is blank on `[0, δ]` with `0 < δ < h`; the
coefficient equation holds on the triples of sum `ρ + δ`; and the lift average of `B` modulo `h`
is nonzero.  Then that average has a least period `P` with `3 ≤ P < h` and `P ∣ h, δ`, `F`
vanishes off the multiples of `P`, and with `a₀ = gcd (h, supp F)`,
`P ∣ a₀ ∣ δ` and `δ + 3 a₀ ≤ h`. -/
theorem next_period (hd : h ∣ d) (B F : ZMod d → K) (ρ : ZMod d) (δ : ℕ) (δ0 : 0 < δ)
    (δh : δ < h) (hρ : (h : ZMod d) ∣ ρ) (hB : ∀ i, B (ρ - i) = -B i)
    (hF : ∀ i, F (ρ + δ - i) = -F i) (hF0 : F ≠ 0)
    (per : ∀ p, Function.Periodic F p ↔ (h : ZMod d) ∣ p)
    (blank : ∀ a : ℕ, a ≤ δ → F a = 0)
    (heq : ∀ i j k, i + j + k = ρ + δ →
      F i * (B j + B k) + F j * (B k + B i) + F k * (B i + B j) = 0)
    (avg : liftSum h B ≠ 0) :
    ∃ P : ℕ, 3 ≤ P ∧ P < h ∧ P ∣ h ∧ P ∣ δ
      ∧ (∀ p : ℕ, (∀ y, liftSum h B (y + p) = liftSum h B y) ↔ P ∣ p)
      ∧ (∀ x : ℕ, ¬P ∣ x → F x = 0)
      ∧ ∀ a0 : ℕ, a0 ∣ h → (∀ x : ℕ, F x ≠ 0 → a0 ∣ x) →
        (∀ g : ℕ, g ∣ h → (∀ x : ℕ, F x ≠ 0 → g ∣ x) → g ∣ a0) →
        P ∣ a0 ∧ a0 ∣ δ ∧ δ + 3 * a0 ≤ h := by
  set c := ZMod.castHom hd (ZMod h) with hc
  have cn : ∀ a : ℕ, c (a : ZMod d) = a := fun a => map_natCast c a
  have ch : c (h : ZMod d) = 0 := by rw [cn, ZMod.natCast_self]
  have cρ : c ρ = 0 := by
    obtain ⟨q, e⟩ := hρ
    rw [e, map_mul, ch, zero_mul]
  -- lists of period `h` descend
  have descend : ∀ G : ZMod d → K, Function.Periodic G (h : ZMod d) →
      ∀ y : ZMod d, G ((c y).val : ZMod d) = G y := by
    intro G pG y
    have e : y = ((c y).val : ZMod d) + (y.val / h : ℕ) * h := by
      have v : (c y).val = y.val % h := by
        conv_lhs => rw [← ZMod.natCast_zmod_val y]
        rw [cn, ZMod.val_natCast]
      rw [v, ← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div', ZMod.natCast_zmod_val]
    conv_rhs => rw [e]
    exact ((pG.nat_mul (y.val / h)) _).symm
  have pF : Function.Periodic F (h : ZMod d) := (per _).2 dvd_rfl
  set Fs : ZMod h → K := fun x => F (x.val : ZMod d) with hFs
  set Bs : ZMod h → K := fun x => liftSum h B (x.val : ZMod d) with hBs
  have fc : ∀ y : ZMod d, Fs (c y) = F y := fun y => descend F pF y
  have bc : ∀ y : ZMod d, Bs (c y) = liftSum h B y := fun y =>
    descend _ (liftSum_periodic hd B) y
  have lift : ∀ x : ZMod h, c (x.val : ZMod d) = x := fun x => by
    rw [cn, ZMod.natCast_zmod_val]
  have Fodd : ∀ x : ZMod h, Fs (δ - x) = -Fs x := by
    intro x
    have e : (δ : ZMod h) - x = c (ρ + δ - (x.val : ZMod d)) := by
      rw [map_sub, map_add, cρ, cn, lift, zero_add]
    rw [e, fc, hF]
  have Bodd : ∀ x : ZMod h, Bs (-x) = -Bs x := by
    intro x
    have e : -x = c (ρ - (x.val : ZMod d)) := by rw [map_sub, cρ, lift, zero_sub]
    rw [e, bc]
    change liftSum h B (ρ - _) = -liftSum h B _
    unfold liftSum
    rw [← sum_neg_distrib]
    have refl : ∀ a : ℕ, B (ρ - (x.val : ZMod d) + a * h) = -B ((x.val : ZMod d) - a * h) := by
      intro a
      rw [← hB]
      congr 1
      ring
    rw [sum_congr rfl fun a _ => refl a, sum_neg_distrib, sum_neg_distrib, neg_inj]
    have top : ((d / h : ℕ) : ZMod d) * h = 0 := by
      rw [← Nat.cast_mul, Nat.div_mul_cancel hd, ZMod.natCast_self]
    have e2 : ∀ a ∈ range (d / h), B ((x.val : ZMod d) - a * h)
        = B (((x.val : ZMod d) + h) + ((d / h - 1 - a : ℕ) : ZMod d) * h) := by
      intro a ha
      have la := mem_range.1 ha
      congr 1
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), sub_mul, sub_mul, top, Nat.cast_one,
        one_mul]
      ring
    rw [sum_congr rfl e2]
    have s2 := sum_range_reflect (fun a : ℕ => B (((x.val : ZMod d) + h) + a * h)) (d / h)
    rw [s2]
    exact (liftSum_periodic hd B) (x.val : ZMod d)
  set Bb : ZMod h → K := fun x => Fs (-x) with hBb
  have Bbodd : ∀ x, Bb (-(δ : ZMod h) - x) = -Bb x := by
    intro x
    change Fs (-(-(δ : ZMod h) - x)) = -Fs (-x)
    rw [← Fodd]
    congr 1
    ring
  have cyc : ∀ i j k : ZMod h, i + j + k = 0 + -(δ : ZMod h) →
      Bs i * (Bb j + Bb k) + Bs j * (Bb k + Bb i) + Bs k * (Bb i + Bb j) = 0 := by
    intro i j k hs
    set i' : ZMod d := ((-i).val : ZMod d) with hi'
    set j' : ZMod d := ((-j).val : ZMod d) with hj'
    set k' : ZMod d := ρ + δ - i' - j' with hk'
    have ck : c k' = -k := by
      rw [hk', map_sub, map_sub, map_add, cρ, cn, hi', hj', lift, lift, zero_add]
      linear_combination hs
    have z := lift_identity hd B F (ρ + δ) pF heq i' j' k' (by rw [hk']; ring)
    rw [← fc i', ← fc j', ← fc k', ← bc i', ← bc j', ← bc k', hi', hj', lift, lift, ck] at z
    rw [Bodd, Bodd, Bodd] at z
    change Bs i * (Fs (-j) + Fs (-k)) + Bs j * (Fs (-k) + Fs (-i))
      + Bs k * (Fs (-i) + Fs (-j)) = 0
    linear_combination -z
  have Bs0 : Bs ≠ 0 := fun z => avg (funext fun y => by
    rw [← bc y, z]
    rfl)
  have Bbper : ∀ p, Function.Periodic Bb p → p = 0 := by
    intro p hp
    have q : Function.Periodic F ((p.val : ℕ) : ZMod d) := by
      intro y
      have := hp (-(c y) - p)
      change Fs (-(-(c y) - p + p)) = Fs (-(-(c y) - p)) at this
      rw [show -(-(c y) - p + p) = c y by ring,
        show -(-(c y) - p) = c (y + (p.val : ZMod d)) by
          rw [map_add, cn, ZMod.natCast_zmod_val]
          ring, fc, fc] at this
      exact this.symm
    have := congrArg c (show ((p.val : ℕ) : ZMod d) = _ from rfl)
    obtain ⟨r, e⟩ := (per _).1 q
    have := congrArg c e
    rwa [cn, ZMod.natCast_zmod_val, map_mul, ch, zero_mul] at this
  obtain ⟨P, P1, Ph, Pd, Pq, Pper, Pavg⟩ := cyclic_separation Bs Bb 0 (-(δ : ZMod h))
    (fun x => by rw [zero_sub]; exact Bodd x) Bbodd Bs0 cyc Bbper
  -- `P` divides `δ`
  have dv : ∀ a : ℕ, (P : ZMod h) ∣ (a : ZMod h) ↔ P ∣ a := by
    intro a
    rw [CyclicSep.dvd_iff_val Pd, ZMod.val_natCast]
    exact Nat.dvd_mod_iff Pd
  have Pδ : P ∣ δ := (dv δ).1 (dvd_neg.1 Pq)
  have P3 : 3 ≤ P := by
    by_contra w
    have P2 : P = 2 := by omega
    refine Bs0 (funext fun x => ?_)
    have pp : Function.Periodic Bs ((2 : ℕ) : ZMod h) := (Pper _).2 (by rw [P2])
    have e : -x + (x.val : ZMod h) * ((2 : ℕ) : ZMod h) = x := by
      rw [ZMod.natCast_zmod_val]
      push_cast
      ring
    have even : Bs x = Bs (-x) := by
      have := (pp.nat_mul x.val) (-x)
      rwa [e] at this
    rw [Bodd] at even
    have : (2 : K) * Bs x = 0 := by linear_combination even
    exact (mul_eq_zero.1 this).resolve_left two_ne_zero
  have Fz : ∀ x : ℕ, ¬P ∣ x → F x = 0 := by
    intro x hx
    have P0 : 0 < P := by omega
    have m0 : ((h / P : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.2
      (Nat.div_pos (Nat.le_of_dvd (NeZero.pos h) Pd) P0).ne'
    have zP : ((h / P : ℕ) : ZMod h) * P = 0 := by
      rw [← Nat.cast_mul, Nat.div_mul_cancel Pd, ZMod.natCast_self]
    have inv : ∀ y : ZMod h, ∑ j ∈ range (h / P), Bb (y + P + j * P)
        = ∑ j ∈ range (h / P), Bb (y + j * P) := by
      intro y
      have e : ∀ a : ℕ, y + P + a * P = y + ((a + 1 : ℕ) : ZMod h) * P := fun a => by
        push_cast
        ring
      rw [sum_congr rfl fun a _ => by rw [e]]
      have s1 := sum_range_succ' (fun a : ℕ => Bb (y + (a : ZMod h) * P)) (h / P)
      have s2 := sum_range_succ (fun a : ℕ => Bb (y + (a : ZMod h) * P)) (h / P)
      rw [s2, zP, Nat.cast_zero, zero_mul] at s1
      exact (add_right_cancel s1).symm
    have invn : ∀ (y : ZMod h) (b : ℕ), ∑ j ∈ range (h / P), Bb (y + b * P + j * P)
        = ∑ j ∈ range (h / P), Bb (y + j * P) := by
      intro y b
      have p : Function.Periodic (fun y => ∑ j ∈ range (h / P), Bb (y + j * P)) (P : ZMod h) :=
        inv
      exact p.nat_mul b y
    set r := x % P with hr
    have rr : r < P := Nat.mod_lt _ P0
    have Pr : ¬P ∣ r := fun w => hx ((Nat.dvd_mod_iff dvd_rfl).1 w)
    have off : ∀ a : ℕ, ¬P ∣ a → ¬(P : ZMod h) ∣ -(a : ZMod h) := fun a ha w =>
      ha ((dv a).1 (dvd_neg.1 w))
    have ex := Pavg _ (off x hx)
    have er := Pavg _ (off r Pr)
    have shift : -(r : ZMod h) = -(x : ZMod h) + (x / P : ℕ) * P := by
      have : (r : ZMod h) + (x / P : ℕ) * P = x := by
        rw [← Nat.cast_mul, ← Nat.cast_add, hr, Nat.mod_add_div']
      linear_combination -this
    rw [shift, invn] at er
    have same : Bb (-(x : ZMod h)) = Bb (-(r : ZMod h)) := by
      refine mul_left_cancel₀ m0 ?_
      rw [ex, shift, er]
    have rδ : r ≤ δ := le_trans rr.le (Nat.le_of_dvd δ0 Pδ)
    have vx : Bb (-(x : ZMod h)) = F x := by
      change Fs (- -(x : ZMod h)) = _
      rw [neg_neg, ← cn x, fc]
    have vr : Bb (-(r : ZMod h)) = F r := by
      change Fs (- -(r : ZMod h)) = _
      rw [neg_neg, ← cn r, fc]
    rw [← vx, same, vr, blank r rδ]
  refine ⟨P, P3, Ph, Pd, Pδ, fun p => ?_, Fz, fun a0 a0h a0s a0g => ?_⟩
  · rw [← dv, ← Pper]
    constructor
    · intro w x
      have := w (x.val : ZMod d)
      rw [← bc, ← bc, map_add, lift, cn] at this
      exact this
    · intro w y
      rw [← bc, ← bc, map_add, cn]
      exact w (c y)
  · have Pa : P ∣ a0 := a0g P Pd fun x hx => by
      by_contra w
      exact hx (Fz x w)
    -- an active position and its reflection
    have nz : ∃ x : ZMod h, Fs x ≠ 0 := by
      by_contra w
      push Not at w
      exact hF0 (funext fun y => by rw [← fc y, w]; rfl)
    obtain ⟨x, hx⟩ := nz
    have act : ∀ z : ZMod h, Fs z ≠ 0 → δ < z.val ∧ a0 ∣ z.val := by
      intro z hz
      have e : Fs z = F (z.val : ℕ) := rfl
      rw [e] at hz
      refine ⟨?_, a0s _ hz⟩
      by_contra w
      exact hz (blank _ (not_lt.1 w))
    have x' : Fs (δ - x) ≠ 0 := by
      rw [Fodd]
      exact neg_ne_zero.2 hx
    obtain ⟨l1, m1⟩ := act x hx
    obtain ⟨l2, m2⟩ := act _ x'
    have ne : ((δ : ZMod h) - x).val ≠ x.val := by
      intro e
      have e' : (δ : ZMod h) - x = x := ZMod.val_injective h e
      have := Fodd x
      rw [e'] at this
      have z : (2 : K) * Fs x = 0 := by linear_combination this
      exact hx ((mul_eq_zero.1 z).resolve_left two_ne_zero)
    -- the two reflected positions add to `h + δ`
    have sum : ((δ : ZMod h) - x).val + x.val = h + δ := by
      have v1 := ZMod.val_lt x
      have v2 := ZMod.val_lt ((δ : ZMod h) - x)
      have e : (((δ : ZMod h) - x).val + x.val) % h = δ := by
        rw [← ZMod.val_add, sub_add_cancel, ZMod.val_natCast, Nat.mod_eq_of_lt δh]
      rcases lt_or_ge (((δ : ZMod h) - x).val + x.val) h with w | w
      · rw [Nat.mod_eq_of_lt w] at e
        omega
      · rw [Nat.mod_eq_sub_mod w, Nat.mod_eq_of_lt (by omega)] at e
        omega
    have aδ : a0 ∣ δ := by
      have := Nat.dvd_add m2 m1
      rw [sum] at this
      exact (Nat.dvd_add_right a0h).1 this
    refine ⟨Pa, aδ, ?_⟩
    have v1 := ZMod.val_lt x
    have v2 := ZMod.val_lt ((δ : ZMod h) - x)
    have step : ∀ u v : ℕ, a0 ∣ u → a0 ∣ v → u < v → u + a0 ≤ v := by
      intro u v a b uv
      have := Nat.le_of_dvd (by omega) (Nat.dvd_sub b a)
      omega
    rcases lt_or_gt_of_ne ne with w | w
    · have s1 := step δ _ aδ m2 l2
      have s2 := step _ _ m2 m1 w
      have s3 := step _ h m1 a0h v1
      omega
    · have s1 := step δ _ aδ m1 l1
      have s2 := step _ _ m1 m2 w
      have s3 := step _ h m2 a0h v2
      omega

/-! ### An instance -/

namespace NextPeriodInstance

/-- The list of period three. -/
def B (i : ZMod 12) : ℤ := if i.val % 3 = 1 then 1 else if i.val % 3 = 2 then -1 else 0

/-- The component, supported at `6` and `9`. -/
def F (i : ZMod 12) : ℤ := if i = 6 then 1 else if i = 9 then -1 else 0

/-- The hypotheses of `next_period` are satisfiable: `d = h = 12`, `ρ = 0`, `δ = 3`. -/
theorem instance_exists : ∃ P : ℕ, 3 ≤ P ∧ P < 12 ∧ P ∣ 3 := by
  set BQ : ZMod 12 → ℚ := fun i => (B i : ℚ) with hBQ
  set FQ : ZMod 12 → ℚ := fun i => (F i : ℚ) with hFQ
  have odd : ∀ i, B (0 - i) = -B i := by unfold B; decide
  have odF : ∀ i, F (0 + 3 - i) = -F i := by unfold F; decide
  have eq : ∀ i j : ZMod 12, F i * (B j + B (3 - i - j)) + F j * (B (3 - i - j) + B i)
      + F (3 - i - j) * (B i + B j) = 0 := by unfold F B; decide
  have per : ∀ p : ZMod 12, (∀ y, F (y + p) = F y) → p = 0 := by unfold F; decide
  have top : ((12 : ℕ) : ZMod 12) = 0 := ZMod.natCast_self 12
  have sum : liftSum 12 BQ = BQ := by
    funext y
    simp [liftSum]
  obtain ⟨P, a, b, -, c, -⟩ := next_period (d := 12) (h := 12) dvd_rfl BQ FQ 0 3 (by omega)
    (by omega) (dvd_zero _)
    (fun i => by simp only [hBQ, odd, Int.cast_neg])
    (fun i => by simp only [hFQ, Nat.cast_ofNat, odF, Int.cast_neg])
    (fun z => by
      have := congrFun z 6
      simp [hFQ, F] at this)
    (fun p => by
      rw [top, zero_dvd_iff]
      constructor
      · intro hp
        refine per p fun y => ?_
        have := hp y
        simp only [hFQ] at this
        exact_mod_cast this
      · rintro rfl y
        rw [add_zero])
    (fun a ha => by
      have : ∀ a ∈ Finset.range 4, F (a : ZMod 12) = 0 := by unfold F; decide
      simp only [hFQ, this a (Finset.mem_range.2 (by omega)), Int.cast_zero])
    (fun i j k hs => by
      have e : k = 3 - i - j := by
        rw [zero_add, Nat.cast_ofNat] at hs
        rw [← hs]
        ring
      simp only [hBQ, hFQ, e]
      exact_mod_cast eq i j)
    (by
      rw [sum]
      intro z
      have := congrFun z 1
      have e : B 1 = 1 := by unfold B; decide
      simp [hBQ, e] at this)
  exact ⟨P, a, b, c⟩

end NextPeriodInstance

end SkewExistenceAyb
