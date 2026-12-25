/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# The lag slice: the measured data and the regular pairs

The data of `lem:lag-slice` for the decreasing cost bound.  The inputs are `eq:retained-shift`,
`eq:retained-window`, skewness, and the measured `b`-cycles `F v`, odd about `-a - v`, with
leading list of least period `d`, for `-d < a < d`.

`D α i` is the retained coefficient with exponents `n - i` and `i + t + α`.

* `LagData.regular`: neither exponent on `d`.
* `LagData.row_eq_zero`: the equation that leaves only the row of a gridded position.
-/

namespace SkewExistenceAyb.Offsets

open Finset

variable {K : Type*} [Field K] [CharZero K]

/-- The positions admitted in `eq:retained-shift`: between `-max a 0` and `n`, or zero, and off `b`
or literally zero. -/
def Admitted (b n : ℕ) (a i : ℤ) : Prop :=
  (-max a 0 < i ∨ i = 0) ∧ i < n ∧ (¬(b : ℤ) ∣ i ∨ i = 0)

/-- One cyclic term of `eq:retained-shift`. -/
def retainedTerm (D : ℕ → ℤ → K) (F : ℕ → ℤ → K) (t s : ℕ) (i j : ℤ) : K :=
  ∑ α ∈ range (s + 1), D α i * (F (s - α) j - F (s - α) (j + i + t + α))

/-- The measured data of `lem:lag-slice`. -/
structure LagData (d b t n : ℕ) (a : ℤ) (D F : ℕ → ℤ → K) : Prop where
  d_pos : 0 < d
  d_b : d ∣ b
  b_pos : 0 < b
  b_t : b ∣ t
  b_le_t : b ≤ t
  b_n : b ∣ n
  room : t + 4 * b ≤ n
  a_gt : -(d : ℤ) < a
  a_lt : a < d
  /-- `eq:retained-window`. -/
  window : ∀ α i, D α i ≠ 0 → (b : ℤ) - α ≤ i ∧ i ≤ (n : ℤ) - t - b
  /-- A coefficient is retained only with both exponents off `b`. -/
  retained : ∀ α i, D α i ≠ 0 → ¬(b : ℤ) ∣ i ∧ ¬(b : ℤ) ∣ i + α
  /-- The two exponents may be exchanged. -/
  skew : ∀ α i, D α i = -D α ((n : ℤ) - t - α - i)
  periodic : ∀ v x, F v (x + b) = F v x
  lead_periodic : ∀ x, F 0 (x + d) = F 0 x
  least : ∀ p : ℤ, (∀ x, F 0 (x + p) = F 0 x) → (d : ℤ) ∣ p
  odd : ∀ v x, F v x = -F v (-a - v - x)
  /-- The blanks of the leading list at a nonpositive center. -/
  blank : ∀ x, 0 ≤ x → x ≤ -a → F 0 x = 0
  /-- The slice of cost zero is already on `d`. -/
  zero : ∀ i, D 0 i ≠ 0 → (d : ℤ) ∣ i
  /-- `eq:retained-shift`. -/
  shift : ∀ s, 0 < s → s + d ≤ b → ∀ i j k : ℤ, i + j + k = (n : ℤ) - a - t - s →
    Admitted b n a i → Admitted b n a j → Admitted b n a k →
    retainedTerm D F t s i j + retainedTerm D F t s j k + retainedTerm D F t s k i = 0

namespace LagData

variable {d b t n : ℕ} {a : ℤ} {D F : ℕ → ℤ → K}

/-- Both exponents of the coefficient of cost `α` at `i` are on `d`. -/
def OnGrid (d : ℕ) (α : ℕ) (i : ℤ) : Prop := (d : ℤ) ∣ i ∧ (d : ℤ) ∣ i + α

omit [CharZero K] in
theorem d_t (h : LagData d b t n a D F) : d ∣ t := h.d_b.trans h.b_t

omit [CharZero K] in
theorem d_n (h : LagData d b t n a D F) : d ∣ n := h.d_b.trans h.b_n

omit [CharZero K] in
theorem lead_odd (h : LagData d b t n a D F) (x : ℤ) : F 0 x = -F 0 (-a - x) := by
  simpa using h.odd 0 x

omit [CharZero K] in
/-- The cycles depend only on the position mod `b`. -/
theorem cycle_congr (h : LagData d b t n a D F) (v : ℕ) {x y : ℤ} (e : (b : ℤ) ∣ y - x) :
    F v y = F v x := by
  obtain ⟨m, hm⟩ := e
  have per : Function.Periodic (F v) (b : ℤ) := h.periodic v
  rw [show y = x + m * b by rw [mul_comm]; omega]
  exact per.int_mul m x

omit [CharZero K] in
theorem lead_add_mul (h : LagData d b t n a D F) (x m : ℤ) : F 0 (x + d * m) = F 0 x := by
  have per : Function.Periodic (F 0) (d : ℤ) := h.lead_periodic
  have := per.int_mul m x
  rwa [mul_comm] at this

omit [CharZero K] in
theorem lead_congr (h : LagData d b t n a D F) {x y : ℤ} (e : (d : ℤ) ∣ y - x) :
    F 0 y = F 0 x := by
  obtain ⟨m, hm⟩ := e
  rw [show y = x + d * m by omega, h.lead_add_mul]

/-- **A moved residue off the two omitted ones.**  The increments of the leading list by `p`, `d`
not dividing `p`, are nonzero somewhere other than two residues at which they agree. -/
theorem exists_moved (h : LagData d b t n a D F) {p : ℤ} (hp : ¬(d : ℤ) ∣ p) (z₁ z₂ : ℤ)
    (agree : F 0 (z₁ + p) - F 0 z₁ = F 0 (z₂ + p) - F 0 z₂) :
    ∃ j : ℤ, F 0 (j + p) ≠ F 0 j ∧ ¬(d : ℤ) ∣ j - z₁ ∧ ¬(d : ℤ) ∣ j - z₂ := by
  have d0 : NeZero d := ⟨h.d_pos.ne'⟩
  by_contra none
  push Not at none
  set g : ZMod d → K := fun r => F 0 ((r.val : ℤ) + p) - F 0 (r.val : ℤ) with hg
  have val : ∀ j : ℤ, g (j : ZMod d) = F 0 (j + p) - F 0 j := by
    intro j
    have e : (d : ℤ) ∣ ((j : ZMod d).val : ℤ) - j := by
      rw [ZMod.val_intCast]
      exact ⟨-(j / d), by rw [Int.emod_def]; ring⟩
    simp only [hg]
    rw [h.lead_congr e, h.lead_congr (x := j + p) (y := ((j : ZMod d).val : ℤ) + p)
      (by rwa [add_sub_add_right_eq_sub])]
  have total : ∑ r, g r = 0 := by
    have back : ∀ r : ZMod d, g r = F 0 (((r + (p : ZMod d)).val : ℤ)) - F 0 (r.val : ℤ) := by
      intro r
      simp only [hg]
      congr 1
      refine h.lead_congr ?_
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast [ZMod.natCast_zmod_val]
      ring
    simp only [back, sum_sub_distrib]
    rw [sub_eq_zero]
    exact Equiv.sum_comp (Equiv.addRight (p : ZMod d)) fun r => F 0 (r.val : ℤ)
  have supp : ∀ r, g r ≠ 0 → r = z₁ ∨ r = z₂ := by
    intro r hr
    have er : ((r.val : ℤ) : ZMod d) = r := by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    have ne : F 0 ((r.val : ℤ) + p) ≠ F 0 (r.val : ℤ) := sub_ne_zero.1 hr
    by_cases c : (d : ℤ) ∣ (r.val : ℤ) - z₁
    · left
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, er, sub_eq_zero] at c
      exact c
    · right
      have c' := none _ ne c
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, er, sub_eq_zero] at c'
      exact c'
  have gz : g (z₁ : ZMod d) = g (z₂ : ZMod d) := by rw [val, val, agree]
  have z0 : g (z₁ : ZMod d) = 0 := by
    have sub : ∑ r, g r = ∑ r ∈ {(z₁ : ZMod d), (z₂ : ZMod d)}, g r := by
      refine (sum_subset (subset_univ _) fun r _ hr => ?_).symm
      by_contra c
      rcases supp r c with rfl | rfl <;> simp at hr
    rw [total] at sub
    by_cases e : (z₁ : ZMod d) = (z₂ : ZMod d)
    · rw [e, pair_eq_singleton, sum_singleton] at sub
      rw [e]
      exact sub.symm
    · rw [sum_pair e, ← gz, ← two_mul] at sub
      exact (mul_eq_zero.1 sub.symm).resolve_left two_ne_zero
  have all : ∀ r, g r = 0 := by
    intro r
    by_contra c
    rcases supp r c with rfl | rfl
    · exact c z0
    · exact c (gz ▸ z0)
  refine hp (h.least p fun x => ?_)
  have := all (x : ZMod d)
  rw [val] at this
  exact sub_eq_zero.1 this

omit [CharZero K] in
/-- A term whose row is not on the grid keeps only its cost `s`, if the lower costs are on the
grid. -/
theorem term_off (t' s : ℕ) (lower : ∀ α < s, ∀ i, D α i ≠ 0 → OnGrid d α i) {i : ℤ}
    (hi : ¬(d : ℤ) ∣ i) (j : ℤ) :
    retainedTerm D F t' s i j = D s i * (F 0 j - F 0 (j + i + t' + s)) := by
  unfold retainedTerm
  rw [sum_range_succ, Nat.sub_self, sum_eq_zero, zero_add]
  intro α hα
  have : D α i = 0 := by
    by_contra c
    exact hi (lower α (mem_range.1 hα) i c).1
  rw [this, zero_mul]

/-- **The regular pairs** of cost `s`: neither exponent on `d`. -/
theorem regular (h : LagData d b t n a D F) {s : ℕ} (s0 : 0 < s) (sb : s + d ≤ b)
    (lower : ∀ α < s, ∀ i, D α i ≠ 0 → OnGrid d α i) :
    ∀ x : ℤ, ¬(d : ℤ) ∣ x → ¬(d : ℤ) ∣ x + s → D s x = 0 := by
  have nn : (d : ℤ) ∣ n := Int.natCast_dvd_natCast.2 h.d_n
  have tt : (d : ℤ) ∣ t := Int.natCast_dvd_natCast.2 h.d_t
  have db : (d : ℤ) ∣ b := Int.natCast_dvd_natCast.2 h.d_b
  have offb : ∀ z : ℤ, ¬(d : ℤ) ∣ z → ¬(b : ℤ) ∣ z := fun z hz c => hz (db.trans c)
  have key : ∀ N : ℕ, ∀ x : ℤ, x.toNat = N → ¬(d : ℤ) ∣ x → ¬(d : ℤ) ∣ x + s → D s x = 0 := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro x hN hx hxs
      by_contra ne
      obtain ⟨x1, x2⟩ := h.window s x ne
      have xd : (d : ℤ) ≤ x := by omega
      have xd' : (d : ℤ) < x := lt_of_le_of_ne xd fun e => hx (e ▸ dvd_rfl)
      have agree : F 0 (0 + -x) - F 0 0 = F 0 (x - a + -x) - F 0 (x - a) := by
        rw [zero_add, show x - a + -x = -a by ring, h.lead_odd (-a), h.lead_odd (x - a),
          show -a - -a = 0 by ring, show -a - (x - a) = -x by ring]
        ring
      obtain ⟨j0, moved, j1, j2⟩ := h.exists_moved (p := -x) (by rwa [dvd_neg]) 0 (x - a) agree
      rw [sub_zero] at j1
      have d0 : (0 : ℤ) < d := by exact_mod_cast h.d_pos
      -- a representative `j` with `j` and `x - a - j` both admitted and below `x`
      obtain ⟨j, jm, joff, koff, jlo, jhi, klo, khi⟩ : ∃ j : ℤ, F 0 (j + -x) ≠ F 0 j ∧
          ¬(d : ℤ) ∣ j ∧ ¬(d : ℤ) ∣ x - a - j ∧ -max a 0 < j ∧ j < x ∧
          -max a 0 < x - a - j ∧ x - a - j < x := by
        have congr_case : ∀ j j' : ℤ, (d : ℤ) ∣ j - j' → F 0 (j' + -x) ≠ F 0 j' →
            ¬(d : ℤ) ∣ j' → ¬(d : ℤ) ∣ j' - (x - a) →
            F 0 (j + -x) ≠ F 0 j ∧ ¬(d : ℤ) ∣ j ∧ ¬(d : ℤ) ∣ x - a - j := by
          intro j j' jr m o1 o2
          refine ⟨?_, fun c => o1 ?_, fun c => o2 ?_⟩
          · rwa [h.lead_congr jr, h.lead_congr (x := j' + -x) (y := j + -x)
              (by rwa [add_sub_add_right_eq_sub])]
          · have := dvd_sub c jr; rwa [sub_sub_cancel] at this
          · have := dvd_add c jr
            rw [show x - a - j + (j - j') = -(j' - (x - a)) by ring, dvd_neg] at this
            exact this
        rcases le_or_gt 0 a with a0 | a0
        · have al := h.a_lt
          set j := (a + j0 - 1) % d + 1 - a with hj
          have jr : (d : ℤ) ∣ j - j0 :=
            ⟨-((a + j0 - 1) / d), by rw [hj, Int.emod_def]; ring⟩
          have e0 := Int.emod_nonneg (a + j0 - 1) d0.ne'
          have e1 := Int.emod_lt_of_pos (a + j0 - 1) d0
          obtain ⟨c1, c2, c3⟩ := congr_case j j0 jr moved j1 j2
          exact ⟨j, c1, c2, c3, by omega, by omega, by omega, by omega⟩
        · have al := h.a_gt
          obtain ⟨j', j'ne, m, o1, o2⟩ : ∃ j' : ℤ, F 0 j' ≠ 0 ∧ F 0 (j' + -x) ≠ F 0 j' ∧
              ¬(d : ℤ) ∣ j' ∧ ¬(d : ℤ) ∣ j' - (x - a) := by
            by_cases z : F 0 j0 = 0
            · have e1 : F 0 (x - a - j0) = -F 0 (j0 + -x) := by
                rw [h.lead_odd, show -a - (x - a - j0) = j0 + -x by ring]
              have e2 : F 0 (x - a - j0 + -x) = 0 := by
                rw [show x - a - j0 + -x = -a - j0 by ring,
                  show F 0 (-a - j0) = -F 0 j0 by rw [h.lead_odd j0, neg_neg], z, neg_zero]
              have ne0 : F 0 (x - a - j0) ≠ 0 := by
                rw [e1, neg_ne_zero]; rwa [z] at moved
              refine ⟨x - a - j0, ne0, by rw [e2]; exact ne0.symm, fun c => j2 ?_, fun c => j1 ?_⟩
              · rwa [← dvd_neg, neg_sub]
              · rwa [show x - a - j0 - (x - a) = -j0 by ring, dvd_neg] at c
            · exact ⟨j0, z, moved, j1, j2⟩
          set j := j' % d with hj
          have jr : (d : ℤ) ∣ j - j' := ⟨-(j' / d), by rw [hj, Int.emod_def]; ring⟩
          have e0 := Int.emod_nonneg j' d0.ne'
          have e1 := Int.emod_lt_of_pos j' d0
          have big : -a < j := by
            by_contra c
            exact j'ne (by rw [← h.lead_congr jr]; exact h.blank j (by omega) (by omega))
          obtain ⟨c1, c2, c3⟩ := congr_case j j' jr m o1 o2
          exact ⟨j, c1, c2, c3, by omega, by omega, by omega, by omega⟩
      set k := x - a - j with hk
      set i1 := (n : ℤ) - t - s - x with hi1
      have i1off : ¬(d : ℤ) ∣ i1 := fun c => hxs (by
        have := dvd_sub (dvd_sub nn tt) c
        rwa [show (n : ℤ) - t - i1 = x + s by rw [hi1]; ring] at this)
      have eq := h.shift s s0 sb i1 j k (by rw [hi1, hk]; ring)
        ⟨Or.inl (by omega), by omega, Or.inl (offb _ i1off)⟩
        ⟨Or.inl jlo, by omega, Or.inl (offb _ joff)⟩
        ⟨Or.inl klo, by omega, Or.inl (offb _ koff)⟩
      -- the two smaller positions
      have small : ∀ p m : ℤ, ¬(d : ℤ) ∣ p → p < x → retainedTerm D F t s p m = 0 := by
        intro p m hp px
        rw [term_off t s lower hp]
        by_cases c : (d : ℤ) ∣ p + s
        · rw [h.lead_congr (x := m) (y := m + p + t + s) (by
            rw [show m + p + t + s - m = (p + s) + t by ring]
            exact dvd_add c tt), sub_self, mul_zero]
        · by_cases z : D s p = 0
          · rw [z, zero_mul]
          obtain ⟨p1, -⟩ := h.window s p z
          exact absurd (ih p.toNat (by omega) p rfl hp c) z
      rw [small j k joff jhi, term_off t s lower koff] at eq
      have third : D s k * (F 0 i1 - F 0 (i1 + k + t + s)) = 0 := by
        have := small k i1 koff khi
        rwa [term_off t s lower koff] at this
      rw [third, term_off t s lower i1off, add_zero, add_zero] at eq
      have mate : D s i1 = -D s x := by
        rw [h.skew s i1, show (n : ℤ) - t - s - i1 = x by rw [hi1]; ring]
      have coef : F 0 j - F 0 (j + i1 + t + s) ≠ 0 := by
        have e1 : F 0 (j + i1 + t + s) = F 0 (j + -x) := by
          refine h.lead_congr ?_
          rw [show j + i1 + t + s - (j + -x) = n by rw [hi1]; ring]
          exact nn
        rw [e1]
        exact sub_ne_zero.2 jm.symm
      rw [mate] at eq
      exact ne (neg_eq_zero.1 ((mul_eq_zero.1 eq).resolve_right coef))
  exact fun x => key _ x rfl

/-- **A gridded row alone.**  At cost `s` off `d`, with the two other positions off `d`, the
equation `eq:retained-shift` leaves only the row of the gridded position. -/
theorem row_eq_zero (h : LagData d b t n a D F) {s : ℕ} (s0 : 0 < s) (sb : s + d ≤ b)
    (lower : ∀ α < s, ∀ i, D α i ≠ 0 → OnGrid d α i) {y j : ℤ} (dy : (d : ℤ) ∣ y)
    (ylo : 0 < y) (yhi : y < n) (yoff : ¬(b : ℤ) ∣ y)
    (joff : ¬(d : ℤ) ∣ j) (jr : ¬(d : ℤ) ∣ a + s + j)
    (jlo : -max a 0 < j) (jhi : j < n)
    (klo : -max a 0 < (n : ℤ) - a - t - s - y - j)
    (khi : (n : ℤ) - a - t - s - y - j < n) :
    retainedTerm D F t s y j = 0 := by
  have nn : (d : ℤ) ∣ n := Int.natCast_dvd_natCast.2 h.d_n
  have tt : (d : ℤ) ∣ t := Int.natCast_dvd_natCast.2 h.d_t
  have db : (d : ℤ) ∣ b := Int.natCast_dvd_natCast.2 h.d_b
  have offb : ∀ z : ℤ, ¬(d : ℤ) ∣ z → ¬(b : ℤ) ∣ z := fun z hz c => hz (db.trans c)
  set k := (n : ℤ) - a - t - s - y - j with hk
  have koff : ¬(d : ℤ) ∣ k := fun c => jr (by
    have := dvd_sub (dvd_sub (dvd_sub nn tt) dy) c
    rwa [show (n : ℤ) - t - y - k = a + s + j by rw [hk]; ring] at this)
  have eq := h.shift s s0 sb y j k (by rw [hk]; ring)
    ⟨Or.inl (by omega), yhi, Or.inl yoff⟩ ⟨Or.inl jlo, jhi, Or.inl (offb _ joff)⟩
    ⟨Or.inl klo, khi, Or.inl (offb _ koff)⟩
  have small : ∀ p m : ℤ, ¬(d : ℤ) ∣ p → retainedTerm D F t s p m = 0 := by
    intro p m hp
    rw [term_off t s lower hp]
    by_cases c : (d : ℤ) ∣ p + s
    · rw [h.lead_congr (x := m) (y := m + p + t + s) (by
        rw [show m + p + t + s - m = (p + s) + t by ring]
        exact dvd_add c tt), sub_self, mul_zero]
    · rw [h.regular s0 sb lower p hp c, zero_mul]
  rwa [small j k joff, small k y koff, add_zero, add_zero] at eq

omit [CharZero K] in
/-- A sum over the representatives of one class mod `d` of a `b`-periodic list is invariant under
translation by a multiple of `d`. -/
theorem class_sum_shift {d b : ℕ} (db : d ∣ b) (b0 : 0 < b) (G : ℤ → K)
    (per : ∀ x, G (x + b) = G x) (r w : ℤ) (dw : (d : ℤ) ∣ w) :
    ∑ m ∈ range (b / d), G (r + d * m + w) = ∑ m ∈ range (b / d), G (r + d * m) := by
  have d0 : 0 < d := Nat.pos_of_ne_zero fun e => by
    subst e
    exact b0.ne' (Nat.eq_zero_of_zero_dvd db)
  set q := b / d with hq
  have bq : (b : ℤ) = d * q := by exact_mod_cast (Nat.mul_div_cancel' db).symm
  have q0 : NeZero q := ⟨(Nat.div_pos (Nat.le_of_dvd b0 db) d0).ne'⟩
  obtain ⟨c, hc⟩ := dw
  have per' : Function.Periodic G (b : ℤ) := per
  set H : ZMod q → K := fun z => G (r + d * z.val) with hH
  have val : ∀ z : ℤ, H (z : ZMod q) = G (r + d * z) := by
    intro z
    have e : ((z : ZMod q).val : ℤ) = z - q * (z / q) := by
      rw [ZMod.val_intCast, Int.emod_def]
    simp only [hH]
    rw [e, show r + d * (z - q * (z / q)) = r + d * z - (z / q) * b by rw [bq]; ring]
    exact per'.sub_int_mul_eq _
  have conv : ∀ f : ZMod q → K, ∑ m ∈ range q, f (m : ZMod q) = ∑ z, f z := by
    intro f
    refine sum_nbij (fun m => (m : ZMod q)) (fun _ _ => mem_univ _) (fun x hx y hy e => ?_)
      (fun z _ => ⟨z.val, mem_range.2 (ZMod.val_lt z), ZMod.natCast_zmod_val z⟩) (fun _ _ => rfl)
    have := congrArg ZMod.val e
    rwa [ZMod.val_natCast_of_lt (mem_range.1 hx), ZMod.val_natCast_of_lt (mem_range.1 hy)] at this
  have left : ∀ m : ℕ, G (r + d * m + w) = H ((m : ZMod q) + (c : ZMod q)) := by
    intro m
    rw [show (m : ZMod q) + (c : ZMod q) = (((m : ℤ) + c : ℤ) : ZMod q) by push_cast; ring, val,
      hc]
    congr 1
    ring
  have right : ∀ m : ℕ, G (r + d * m) = H (m : ZMod q) := by
    intro m
    rw [show (m : ZMod q) = ((m : ℤ) : ZMod q) by push_cast; ring, val]
  simp only [left, right]
  rw [conv fun z => H (z + c), conv H]
  exact Equiv.sum_comp (Equiv.addRight (c : ZMod q)) H

end LagData

end SkewExistenceAyb.Offsets
