/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.ClosingColumn.Consecutive

/-!
# One growth step: the cycle computation

`subsec:one-increase` with the single-increase case of `subsec:bottom-cycle`: the only step is
`d → b`, the nonzero column starts at `A = c - (c mod d)`, and the column sums at `A + i` force
the first grade `v` moved by `A`, the nonvanishing of `c_{A+v}`, the bound `v - ρ > e + 1`,
`eq:last-increment`, and a lost representative where that increment is nonzero.

The column equations are the hypothesis: `eq:column-sum` vanishes at `A + i`, `0 < i < d`, on the
residues off `-i mod d` and off the open arc of `eq:lost-arc`.
-/

namespace SkewExistenceAyb.LastCol

open Finset SkewExistenceAyb.Slab SkewExistenceAyb.ClosingColumn

variable {K : Type*} [Field K] [CharZero K] {b d c e v : ℕ} {Q : ℕ → ZMod b → K}
  {w : ℕ → K}

/-- The class of `s` modulo `d` on the cycle `ZMod b`. -/
private noncomputable def cls (b d : ℕ) [NeZero b] (s : ZMod b) : Finset (ZMod b) := by
  classical exact univ.filter fun x => x - s ∈ H b d

private lemma mem_cls [NeZero b] {s x : ZMod b} : x ∈ cls b d s ↔ x - s ∈ H b d := by
  classical simp [cls]

private lemma card_cls [NeZero b] (hd : d ∣ b) (s : ZMod b) : (cls b d s).card = b / d := by
  classical
  have h1 : (cls b d s).card = (cls b d 0).card := by
    refine card_nbij' (fun x => x - s) (fun x => x + s) ?_ ?_ ?_ ?_ <;> intro x hx
    · rw [mem_coe, mem_cls, sub_zero]; exact mem_cls.1 hx
    · rw [mem_coe, mem_cls, add_sub_cancel_right]; simpa [mem_cls] using hx
    · simp
    · simp
  have h2 : (cls b d 0).card = Nat.card (H b d) := by
    rw [Nat.card_eq_fintype_card]
    exact (Fintype.card_of_subtype _ fun x => by rw [mem_cls, sub_zero]).symm
  rw [h1, h2, H, Nat.card_zmultiples, ZMod.addOrderOf_coe d (NeZero.ne b),
    Nat.gcd_eq_right hd]

omit [CharZero K] in
/-- An increment by a shift of the class sums to zero on every class. -/
private lemma sum_cls_shift [NeZero b] {t : ZMod b} (ht : t ∈ H b d) (s : ZMod b)
    (g : ZMod b → K) : ∑ x ∈ cls b d s, (g (x + t) - g x) = 0 := by
  rw [sum_sub_distrib, sub_eq_zero]
  refine sum_nbij' (fun x => x + t) (fun x => x - t) ?_ ?_ ?_ ?_ (fun _ _ => rfl) <;> intro x hx
  · rw [mem_cls] at hx ⊢
    rw [add_sub_right_comm]
    exact add_mem hx ht
  · rw [mem_cls] at hx ⊢
    rw [sub_right_comm]
    exact sub_mem hx ht
  · simp
  · simp

/-- The leading list cannot have every increment by `0 < i < d` vanish off the class `-i`. -/
private lemma no_period [NeZero b] (hQ : SlabLists b d c e Q) (hdb : d < b) {i : ℕ} (hi : 0 < i)
    (hid : i < d)
    (off : ∀ s : ZMod b, s + (i : ZMod b) ∉ H b d → Q 0 (s + i) = Q 0 s) : False := by
  classical
  set f : ZMod b → K := fun s => Q 0 (s + i) - Q 0 s with hf
  have per : ∀ s x : ZMod b, x - s ∈ H b d → f x = f s := by
    intro s x h
    obtain ⟨t, ht, rfl⟩ : ∃ t ∈ H b d, x = s + t := ⟨x - s, h, by ring⟩
    simp only [hf, add_right_comm s t, hQ.lead_mem ht]
  have total : ∑ x, f x = 0 := by
    simp only [hf, sum_sub_distrib, sub_eq_zero]
    exact Equiv.sum_comp (Equiv.addRight (i : ZMod b)) (Q 0)
  have split : ∑ x, f x = ∑ x ∈ cls b d (-(i : ZMod b)), f x := by
    symm
    refine sum_subset (subset_univ _) fun x _ hx => ?_
    rw [mem_cls, sub_neg_eq_add] at hx
    exact sub_eq_zero.2 (off x hx)
  have base : f (-(i : ZMod b)) = 0 := by
    rw [split, sum_congr rfl fun x hx => per _ x (mem_cls.1 hx), sum_const,
      card_cls hQ.d_dvd, nsmul_eq_mul] at total
    refine (mul_eq_zero.1 total).resolve_left (Nat.cast_ne_zero.2 ?_)
    exact (Nat.div_pos hdb.le (by omega)).ne'
  have all : ∀ s, Q 0 (s + i) = Q 0 s := by
    intro s
    by_cases h : s + (i : ZMod b) ∈ H b d
    · refine sub_eq_zero.1 ((per (-(i : ZMod b)) s ?_).trans base)
      rwa [sub_neg_eq_add]
    · exact off s h
  exact absurd (Nat.le_of_dvd hi (hQ.lead_least i all)) (by omega)

/-- What the column sums give at one growth step.  `v` is the first grade moved by
`A = c - (c mod d)`. -/
structure OneIncrease (b d c e v : ℕ) (Q : ℕ → ZMod b → K) (w : ℕ → K) : Prop where
  lt_period : v < d
  /-- `n_0 = v - ρ > e + 1`. -/
  far : c % d + e + 1 < v
  /-- The lower grades are not moved on the admitted classes. -/
  first : ∀ u < v, ∀ s : ZMod b,
    ¬((d : ℤ) ∣ (c : ℤ) - e + u ∧ s - (((c : ℤ) - e : ℤ) : ZMod b) ∈ H b d) →
    Q u (s + ((c - c % d : ℕ) : ZMod b)) = Q u s
  /-- The column vanishes strictly between `A` and `A + v`. -/
  gap : ∀ i, 0 < i → i < v → w (c - c % d + i) = 0
  /-- `λ ≠ 0`. -/
  top : w (c - c % d + v) ≠ 0
  /-- `eq:last-increment`. -/
  increment : ∀ l : ℕ, e < l → l + c % d < v →
    Q v (-(l : ZMod b) + ((c - c % d : ℕ) : ZMod b)) - Q v (-(l : ZMod b))
      = (((b / d : ℕ) : K) - 1) * (w (c - c % d + v) / w (c - c % d))
        * (Q 0 (-(l : ZMod b) + v) - Q 0 (-(l : ZMod b)))
  /-- The increment is nonzero at some lost representative. -/
  moves : ∃ l : ℕ, e < l ∧ l + c % d < v ∧
    Q v (-(l : ZMod b) + ((c - c % d : ℕ) : ZMod b)) ≠ Q v (-(l : ZMod b))

/-- **`subsec:one-increase`, on the cycle.** -/
theorem one_increase [NeZero b] (hQ : SlabLists b d c e Q) (hs : IsSucc c e Q d b) (hdb : d < b)
    (hcb : c < b) (hA : 0 < c - c % d) (low : ∀ y, 0 < y → y < c - c % d → w y = 0)
    (top : w (c - c % d) ≠ 0)
    (column : ∀ i, 0 < i → i < d → ∀ s : ZMod b, s + (i : ZMod b) ∉ H b d →
      (∀ l : ℕ, e < l → l + c % d < i → s ≠ -(l : ZMod b)) →
      closingSum Q w (c - c % d + i) s = 0) :
    ∃ v, OneIncrease b d c e v Q w := by
  classical
  have hed := hQ.e_lt
  have hdpos : 0 < d := by omega
  obtain ⟨A, hAdef⟩ : ∃ A, A = c - c % d := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = c % d := ⟨_, rfl⟩
  have hdA : d ∣ A := hAdef ▸ Nat.dvd_sub_mod c
  have hAH : (A : ZMod b) ∈ H b d := (mem_H_nat hQ.d_dvd _).2 hdA
  have hAb : A < b := by omega
  have hrz : (((c : ℤ) - e : ℤ) : ZMod b) = (c : ZMod b) - e := by push_cast; ring
  -- the first moved grade
  have moved : ∃ u, u < d ∧ ∃ s : ZMod b,
      ¬((d : ℤ) ∣ (c : ℤ) - e + u ∧ s - (((c : ℤ) - e : ℤ) : ZMod b) ∈ H b d) ∧
      Q u (s + A) ≠ Q u s := by
    by_contra h
    push Not at h
    have := hs.least _ hAH fun u hu s hadm => h u hu s (fun hh h' => hadm ⟨hh, h'⟩)
    rw [mem_H_nat dvd_rfl] at this
    exact absurd (Nat.le_of_dvd (hAdef ▸ hA) this) (by omega)
  obtain ⟨v, hv, hmin⟩ : ∃ v, (v < d ∧ ∃ s : ZMod b,
      ¬((d : ℤ) ∣ (c : ℤ) - e + v ∧ s - (((c : ℤ) - e : ℤ) : ZMod b) ∈ H b d) ∧
      Q v (s + A) ≠ Q v s) ∧ ∀ u < v, ∀ s : ZMod b,
      ¬((d : ℤ) ∣ (c : ℤ) - e + u ∧ s - (((c : ℤ) - e : ℤ) : ZMod b) ∈ H b d) →
      Q u (s + A) = Q u s := by
    refine ⟨Nat.find moved, Nat.find_spec moved, fun u hu s hadm => ?_⟩
    have hud : u < d := hu.trans (Nat.find_spec moved).1
    by_contra hne
    exact Nat.find_min moved hu ⟨hud, s, hadm, hne⟩
  obtain ⟨hvd, sm, hsm, hmove⟩ := hv
  have hv0 : 0 < v := by
    rcases Nat.eq_zero_or_pos v with h | h
    · subst h
      exact absurd (hQ.lead_mem hAH sm) hmove
    · exact h
  -- an admitted class: off `-i`, the omitted class does not occur
  have admitted : ∀ (u : ℕ) (s : ZMod b), s + (u : ZMod b) ∉ H b d →
      ¬((d : ℤ) ∣ (c : ℤ) - e + u ∧ s - (((c : ℤ) - e : ℤ) : ZMod b) ∈ H b d) := by
    rintro u s h ⟨h1, h2⟩
    apply h
    have h3 := (mem_H hQ.d_dvd _).2 h1
    have := add_mem h2 h3
    convert this using 1
    push_cast
    ring
  -- the column sum reduces to its two ends
  have two : ∀ i, 0 < i → (∀ j, 0 < j → j < i → w (A + j) = 0) → ∀ s,
      closingSum Q w (A + i) s
        = w A * (Q i (s + A) - Q i s) + w (A + i) * (Q 0 (s + i) - Q 0 s) := by
    intro i hi zero s
    have hA0 : 0 < A := hAdef ▸ hA
    unfold closingSum
    rw [sum_eq_add A (A + i) (by omega)]
    · rw [Nat.add_sub_cancel_left, Nat.sub_self, Nat.cast_add, add_comm (A : ZMod b) i,
        ← add_assoc, hQ.lead_mem hAH]
    · intro y hy hne
      have hy' := mem_Ioc.1 hy
      have : w y = 0 := by
        rcases lt_trichotomy y A with h | h | h
        · exact low y hy'.1 (hAdef ▸ h)
        · exact absurd h hne.1
        · have := zero (y - A) (by omega) (by omega)
          rwa [Nat.add_sub_cancel' h.le] at this
      rw [this, zero_mul]
    · exact fun h => (h (mem_Ioc.2 ⟨hA0, by omega⟩)).elim
    · exact fun h => (h (mem_Ioc.2 ⟨by omega, le_rfl⟩)).elim
  have q2 : 2 ≤ b / d := by
    rw [Nat.le_div_iff_mul_le hdpos]
    obtain ⟨k, hk⟩ := hQ.d_dvd
    have : 1 < k := by
      by_contra h
      have := Nat.mul_le_mul_left d (not_lt.1 h)
      omega
    have := Nat.mul_le_mul_left d this
    rw [Nat.mul_comm 2]
    omega
  -- the two class sums
  have shift : ∀ (i : ℕ) (s x : ZMod b), x ∈ cls b d s →
      x - s ∈ H b d ∧ (s + (i : ZMod b) ∉ H b d → x + (i : ZMod b) ∉ H b d) ∧
      Q 0 (x + i) - Q 0 x = Q 0 (s + i) - Q 0 s := by
    intro i s x hx
    rw [mem_cls] at hx
    obtain ⟨t, ht, rfl⟩ : ∃ t ∈ H b d, x = s + t := ⟨x - s, hx, by ring⟩
    refine ⟨hx, fun h h' => h ?_, by rw [add_right_comm s t, hQ.lead_mem ht, hQ.lead_mem ht]⟩
    have := sub_mem h' ht
    convert this using 1
    ring
  have full : ∀ (i : ℕ) (s : ZMod b), s + (i : ZMod b) ∉ H b d →
      (∀ x ∈ cls b d s, w A * (Q i (x + A) - Q i x) + w (A + i) * (Q 0 (x + i) - Q 0 x) = 0) →
      w (A + i) * (Q 0 (s + i) - Q 0 s) = 0 := by
    intro i s hsi h
    have := sum_eq_zero h
    rw [sum_add_distrib, ← mul_sum, sum_cls_shift hAH s (Q i), mul_zero, zero_add,
      sum_congr rfl (fun x hx => by rw [(shift i s x hx).2.2]), sum_const, card_cls hQ.d_dvd,
      nsmul_eq_mul] at this
    exact (mul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 (by omega))
  have part : ∀ (i : ℕ) (p : ZMod b),
      (∀ x ∈ cls b d p, x ≠ p →
        w A * (Q i (x + A) - Q i x) + w (A + i) * (Q 0 (x + i) - Q 0 x) = 0) →
      w A * (Q i (p + A) - Q i p)
        = (((b / d : ℕ) : K) - 1) * (w (A + i) * (Q 0 (p + i) - Q 0 p)) := by
    intro i p h
    have hp : p ∈ cls b d p := mem_cls.2 (by rw [sub_self]; exact zero_mem _)
    have h0 : ∑ x ∈ cls b d p, w A * (Q i (x + A) - Q i x) = 0 := by
      rw [← mul_sum, sum_cls_shift hAH p (Q i), mul_zero]
    have h1 : ∑ x ∈ (cls b d p).erase p, (w A * (Q i (x + A) - Q i x)
        + w (A + i) * (Q 0 (p + i) - Q 0 p)) = 0 := by
      refine sum_eq_zero fun x hx => ?_
      obtain ⟨hne, hx⟩ := mem_erase.1 hx
      rw [← (shift i p x hx).2.2]
      exact h x hx hne
    rw [sum_add_distrib, sum_erase_eq_sub hp, h0, sum_const, card_erase_of_mem hp,
      card_cls hQ.d_dvd, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ b / d), Nat.cast_one] at h1
    linear_combination -h1
  -- at most one lost representative in a class
  have unique : ∀ i < d, ∀ l l' : ℕ, l + ρ < i → l' + ρ < i →
      -(l : ZMod b) - -(l' : ZMod b) ∈ H b d → l = l' := by
    intro i hi l l' h h' hm
    have : -(l : ZMod b) - -(l' : ZMod b) = (((l' : ℤ) - l : ℤ) : ZMod b) := by
      push_cast; ring
    rw [this, mem_H hQ.d_dvd] at hm
    have := Int.eq_zero_of_abs_lt_dvd hm (by rw [abs_lt]; omega)
    omega
  have eqn : ∀ i, 0 < i → i < d → (∀ j, 0 < j → j < i → w (A + j) = 0) → ∀ x : ZMod b,
      x + (i : ZMod b) ∉ H b d → (∀ l : ℕ, e < l → l + ρ < i → x ≠ -(l : ZMod b)) →
      w A * (Q i (x + A) - Q i x) + w (A + i) * (Q 0 (x + i) - Q 0 x) = 0 := by
    intro i hi hid zero x hx hl
    rw [← two i hi zero, hAdef]
    exact column i hi hid x hx (hρ ▸ hl)
  have wA : w A ≠ 0 := hAdef ▸ top
  -- vanishing below `v`
  have gap : ∀ i, 0 < i → i < v → w (A + i) = 0 := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi hiv
      have zero : ∀ j, 0 < j → j < i → w (A + j) = 0 := fun j hj hji =>
        ih j hji hj (hji.trans hiv)
      have hid : i < d := hiv.trans hvd
      by_contra hw
      refine no_period hQ hdb hi hid fun s hsi => ?_
      obtain ⟨x, hx, hxl⟩ : ∃ x ∈ cls b d s,
          ∀ l : ℕ, e < l → l + ρ < i → x ≠ -(l : ZMod b) := by
        by_contra h
        push Not at h
        obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 (show 1 < (cls b d s).card by
          rw [card_cls hQ.d_dvd]; omega)
        obtain ⟨l, -, hl, rfl⟩ := h x hx
        obtain ⟨l', -, hl', rfl⟩ := h y hy
        have := sub_mem (mem_cls.1 hx) (mem_cls.1 hy)
        rw [sub_sub_sub_cancel_right] at this
        exact hxy (by rw [unique i hid l l' hl hl' this])
      have hxi := (shift i s x hx).2.1 hsi
      have h := eqn i hi hid zero x hxi hxl
      rw [hmin i hiv x (admitted i x hxi), sub_self, mul_zero, zero_add,
        (shift i s x hx).2.2] at h
      exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left hw)
  have zero := gap
  -- the class of a point, when it has no lost representative
  have clean : ∀ (s : ZMod b), s + (v : ZMod b) ∉ H b d →
      (∀ x ∈ cls b d s, ∀ l : ℕ, e < l → l + ρ < v → x ≠ -(l : ZMod b)) →
      w (A + v) * (Q 0 (s + v) - Q 0 s) = 0 := by
    intro s hsv h
    exact full v s hsv fun x hx =>
      eqn v hv0 hvd zero x ((shift v s x hx).2.1 hsv) (h x hx)
  have lost : ∀ l : ℕ, e < l → l + ρ < v →
      w A * (Q v (-(l : ZMod b) + A) - Q v (-(l : ZMod b)))
        = (((b / d : ℕ) : K) - 1)
          * (w (A + v) * (Q 0 (-(l : ZMod b) + v) - Q 0 (-(l : ZMod b))))
      ∧ -(l : ZMod b) + (v : ZMod b) ∉ H b d := by
    intro l hel hlv
    have off : -(l : ZMod b) + (v : ZMod b) ∉ H b d := by
      have : -(l : ZMod b) + (v : ZMod b) = ((v - l : ℕ) : ZMod b) := by
        rw [Nat.cast_sub (by omega : l ≤ v)]; ring
      rw [this, mem_H_nat hQ.d_dvd]
      intro h
      exact absurd (Nat.le_of_dvd (by omega) h) (by omega)
    refine ⟨part v _ fun x hx hne => ?_, off⟩
    refine eqn v hv0 hvd zero x ((shift v _ x hx).2.1 off) fun l' _ hl' h => hne ?_
    subst h
    rw [unique v hvd l' l hl' hlv (mem_cls.1 hx)]
  have wv : w (A + v) ≠ 0 := by
    intro hw
    have off : ∀ x : ZMod b, x + (v : ZMod b) ∉ H b d → Q v (x + A) = Q v x := by
      intro x hx
      refine sub_eq_zero.1 ((mul_eq_zero.1 ?_).resolve_left wA)
      by_cases h : ∀ l : ℕ, e < l → l + ρ < v → x ≠ -(l : ZMod b)
      · have := eqn v hv0 hvd zero x hx h
        rwa [hw, zero_mul, add_zero] at this
      · push Not at h
        obtain ⟨l, hel, hlv, rfl⟩ := h
        rw [(lost l hel hlv).1, hw, zero_mul, mul_zero]
    refine hmove (by_contra fun _ => hmove ?_)
    by_cases hx : sm + (v : ZMod b) ∈ H b d
    swap
    · exact off sm hx
    have hrv : ¬(d : ℤ) ∣ (c : ℤ) - e + v := by
      intro h
      refine hsm ⟨h, ?_⟩
      have := sub_mem hx ((mem_H hQ.d_dvd _).2 h)
      convert this using 1
      push_cast
      ring
    have hb' : ¬(((c : ℤ) - e + v : ℤ) : ZMod b) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact fun h => hrv ((Int.natCast_dvd_natCast.2 hQ.d_dvd).trans h)
    have sk := fun s => hQ.skew v s hv0 (hvd.trans hdb) (fun h => hb' h.1)
    have x' := off ((((c : ℤ) - e : ℤ) : ZMod b) - v - sm - A) (by
      intro h
      refine hrv ((mem_H hQ.d_dvd _).1 ?_)
      have := add_mem (add_mem h hx) hAH
      convert this using 1
      push_cast
      ring)
    rw [sub_add_cancel, sk sm, show (((c : ℤ) - e : ℤ) : ZMod b) - v - sm - A
      = (((c : ℤ) - e : ℤ) : ZMod b) - v - (sm + A) by ring, sk (sm + A), neg_inj] at x'
    exact x'.symm
  have far : ρ + e + 1 < v := by
    by_contra h
    refine no_period hQ hdb hv0 hvd fun s hsv => ?_
    exact sub_eq_zero.1 ((mul_eq_zero.1
      (clean s hsv fun x _ l h1 h2 => by omega)).resolve_left wv)
  have coeff_ne : (((b / d : ℕ) : K) - 1) ≠ 0 := by
    rw [sub_ne_zero]
    exact_mod_cast (show b / d ≠ 1 by omega)
  have fne : ∃ l : ℕ, e < l ∧ l + ρ < v ∧
      Q 0 (-(l : ZMod b) + v) ≠ Q 0 (-(l : ZMod b)) := by
    by_contra h
    push Not at h
    refine no_period hQ hdb hv0 hvd fun s hsv => ?_
    by_cases hc : ∀ x ∈ cls b d s, ∀ l : ℕ, e < l → l + ρ < v → x ≠ -(l : ZMod b)
    · exact sub_eq_zero.1 ((mul_eq_zero.1 (clean s hsv hc)).resolve_left wv)
    · push Not at hc
      obtain ⟨x, hx, l, hel, hlv, rfl⟩ := hc
      rw [← sub_eq_zero, ← (shift v s _ hx).2.2, h l hel hlv, sub_self]
  subst hAdef hρ
  refine ⟨v, hvd, far, hmin, gap, wv, fun l hel hlv => ?_, ?_⟩
  · have := (lost l hel hlv).1
    field_simp
    linear_combination this
  · obtain ⟨l, hel, hlv, hf⟩ := fne
    refine ⟨l, hel, hlv, fun h => ?_⟩
    have := (lost l hel hlv).1
    rw [h, sub_self, mul_zero, eq_comm] at this
    exact mul_ne_zero coeff_ne (mul_ne_zero wv (sub_ne_zero.2 hf)) this

/-! ### A witness -/

/-- The integer tables of the witness lists. -/
private def oneTable (u : ℕ) (s : ZMod 10) : ℤ :=
  if u = 0 then ![0, 0, 2, -2, 0, 0, 0, 2, -2, 0] s
  else if u = 4 then ![0, 0, -1, 2, -1, 0, 0, 1, -2, 1] s
  else 0

private def oneRows (y : ℕ) : ℤ := if y = 5 ∨ y = 9 then 1 else 0

/-- The lists of the witness, `b = 10`, `d = c = 5`, `e = 0`. -/
def oneLists (u : ℕ) (s : ZMod 10) : ℚ := (oneTable u s : ℚ)

/-- The column of the witness: rows `5` and `9`. -/
def oneColumn (y : ℕ) : ℚ := (oneRows y : ℚ)

lemma oneLists_slab : SlabLists 10 5 5 0 oneLists := by
  have r : (((5 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) : ℤ) = 5 := by norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, by omega, by omega⟩
  · intro s
    rw [r]
    have h : ∀ s : ZMod 10, oneTable 0 (((5 : ℤ) : ZMod 10) - s) = -oneTable 0 s := by decide
    simp only [oneLists, h s, Int.cast_neg]
  · intro u s hu hub _
    rw [r]
    have h : ∀ u ∈ range 10, 0 < u → ∀ s : ZMod 10,
        ¬(u = 5 ∧ s = 5) → oneTable u (((5 : ℤ) : ZMod 10) - u - s) = -oneTable u s := by decide
    rename_i ex
    rw [r] at ex
    simp only [oneLists]
    have adm : ¬(u = 5 ∧ s = 5) := fun hh =>
      ex ⟨by rw [hh.1]; decide, by rw [hh.2]; rfl⟩
    rw [h u (mem_range.2 hub) hu s adm, Int.cast_neg]
  · intro s
    have h : ∀ s : ZMod 10, oneTable 0 (s + (5 : ℕ)) = oneTable 0 s := by decide
    simp only [oneLists, h s]
  · intro l h
    have h0 := h 2
    rw [← ZMod.natCast_mod l 10] at h0
    simp only [oneLists, Int.cast_inj] at h0
    have key : ∀ m ∈ range 10, oneTable 0 (2 + (m : ZMod 10)) = oneTable 0 2 → m % 5 = 0 := by
      decide
    have := key (l % 10) (mem_range.2 (Nat.mod_lt _ (by norm_num))) h0
    omega

lemma oneLists_succ : IsSucc 5 0 oneLists 5 10 := by
  refine ⟨by norm_num, dvd_rfl, fun u _ s _ => ?_, fun t ht pres => ?_⟩
  · rw [ZMod.natCast_self, add_zero]
  · have h10 : H 10 10 = ⊥ := by
      rw [H, ZMod.natCast_self, AddSubgroup.zmultiples_zero_eq_bot]
    rw [h10, AddSubgroup.mem_bot]
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 ht
    have key : ∀ x : ZMod 10, (∃ j : ZMod 10, x = j * 5) → x = 0 ∨ x = 5 := by decide
    rcases key (k • ((5 : ℕ) : ZMod 10)) ⟨k, by rw [zsmul_eq_mul]; norm_num⟩ with h | h
    · exact h
    · have := pres 4 (by norm_num) 2 (fun hh => by omega)
      rw [h] at this
      simp only [oneLists, Int.cast_inj] at this
      exact absurd this (by decide)

/-- The hypotheses of `one_increase` hold together with a nonzero column. -/
theorem one_increase_nonvacuous :
    SlabLists 10 5 5 0 oneLists ∧ IsSucc 5 0 oneLists 5 10 ∧ oneColumn (5 - 5 % 5) ≠ 0 ∧
      (∀ y : ℕ, 0 < y → y < 5 - 5 % 5 → oneColumn y = 0) ∧
      (∀ i : ℕ, 0 < i → i < 5 → ∀ s : ZMod 10, s + (i : ZMod 10) ∉ H 10 5 →
        (∀ l : ℕ, 0 < l → l + 5 % 5 < i → s ≠ -(l : ZMod 10)) →
        closingSum oneLists oneColumn (5 - 5 % 5 + i) s = 0) := by
  refine ⟨oneLists_slab, oneLists_succ, ?_, ?_, ?_⟩
  · have h : oneRows (5 - 5 % 5) = 1 := by decide
    simp [oneColumn, h]
  · intro y _ hy
    have : ¬(y = 5 ∨ y = 9) := by omega
    simp [oneColumn, oneRows, this]
  · intro i hi hi5 s hsi harc
    have h : ∀ i ∈ range 5, 0 < i → ∀ s : ZMod 10, s + (i : ZMod 10) ≠ 0 → s + (i : ZMod 10) ≠ 5 →
        (∀ l ∈ range 5, 0 < l → l < i → s ≠ -(l : ZMod 10)) →
        ∑ y ∈ Ioc (0 : ℕ) (5 + i), oneRows y
          * (oneTable (5 + i - y) (s + y) - oneTable (5 + i - y) s) = 0 := by decide
    have key := h i (mem_range.2 hi5) hi s
      (fun h0 => hsi (by rw [h0]; exact zero_mem _))
      (fun h5 => hsi (by rw [h5]; exact AddSubgroup.mem_zmultiples _))
      (fun l _ hl0 hl => harc l hl0 (by omega))
    have := congrArg (Int.cast : ℤ → ℚ) key
    push_cast at this
    rw [show 5 - 5 % 5 + i = 5 + i by omega]
    exact this

end SkewExistenceAyb.LastCol
