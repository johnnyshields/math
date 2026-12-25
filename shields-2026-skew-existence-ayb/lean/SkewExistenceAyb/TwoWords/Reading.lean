/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.TwoWords.Consumer

/-!
# The ordered identity at every start, from measured words

For two measured words and a translation `a` with `b ∣ a`, the individual difference is read at a
representative of each residue mod
`b` in `[b + h, 2b + h)`, `h = H + c`.  `Columns.OrderedAt` then follows at every test
from

* `invariant`: the individual differences repeat with period `b` on a window of starts;
* `long`: the individual entries of reach above `b + H + c` vanish at the starts below
  `3b + h + a`, which holds when no positive item covers them (`root_ent_clear`);
* `residual`: the tests of reach at most `H + c`, of column `c`, or of shift `-H`.

`invariant` and `residual` are not derived from the words.
-/

namespace SkewExistenceAyb.TwoWords

open SkewExistenceAyb SkewExistenceAyb.Columns SkewExistenceAyb.Placements SkewGluing
  SkewRestorationClock.Words

variable {d b H c N a Tm : ℕ} {F G : Diagram} {w : Coequal F G N} {Fu : ℕ → ZMod b → HField}

/-- **An individual entry not covered by a positive item vanishes**, including the axes and the
positions off the domain. -/
theorem root_ent_clear (m : Measured w H b c Fu) {x j : ℕ} (hxj : x < j)
    (clear : ∀ p e, IsPositiveItem (wordX F) (wordY F) p e → e < span F → p ≤ x → j ≤ e → False) :
    (root m).ent x j = 0 := by
  change SkewExistenceAyb.cint (SkewExistenceAyb.ent (cM w.left w.span_left)) x ((N : ℤ) - j) = 0
  unfold SkewExistenceAyb.cint
  split_ifs with hc
  swap
  · rfl
  have hj : j ≤ N := by omega
  rw [Int.toNat_natCast, show ((N : ℤ) - j).toNat = N - j by omega]
  rcases Nat.eq_zero_or_pos x with h0 | h0
  · rw [h0, ent_cM_row_zero]
  rcases eq_or_lt_of_le hj with h1 | h1
  · rw [h1, Nat.sub_self, ent_cM_col_zero]
  by_contra hne
  obtain ⟨p, e, hp, he, item, hlt⟩ := exists_item_of_cM_ne_zero w.left w.span_left h0 hxj h1 hne
  exact clear p e item hlt hp he

/-- The individual difference at the start `y` and reach `T` between the placements `y` and
`y + a`. -/
noncomputable def delta (m : Measured w H b c Fu) (a T y : ℕ) : HField :=
  (root m).ent y (y + T : ℕ) - (root m).ent (y + a : ℕ) (y + a + T : ℕ)

/-- The representative in `[b + h, 2b + h)` of a residue mod `b`. -/
def rep (b h : ℕ) (x : ZMod b) : ℕ := b + h + (x - ((b + h : ℕ) : ZMod b)).val

/-- The individual difference of a residue, read at its representative. -/
noncomputable def reading (m : Measured w H b c Fu) (a T : ℕ) (x : ZMod b) : HField :=
  delta m a T (rep b (H + c) x)

/-- What `eq:shifted-upper` at the two translated placements still needs. -/
structure ReadingData (hdb : d ∣ b) (m : Measured w H b c Fu) (a Tm : ℕ) : Prop where
  width : 0 < H + c
  dvd : b ∣ a
  room : Tm + a + 3 * b + (H + c) ≤ N
  invariant : ∀ T y, H + c < y → y < 2 * b + (H + c) → delta m a T (y + b) = delta m a T y
  large : ∀ T y, Tm < T → b + (H + c) ≤ y → y < 2 * b + (H + c) → delta m a T y = 0
  long : ∀ x j : ℕ, x < 3 * b + (H + c) + a → x + (H + c) + b < j → (root m).ent x j = 0
  residual : ∀ (T : ℕ) (x r : ZMod b), res hdb dvd_rfl x ≠ 0 →
    res hdb dvd_rfl x + ZMod.castHom hdb (ZMod d) r ≠ 0 → ¬(T = 0 ∧ r = -((H + c : ℕ) : ZMod b)) →
    T ≤ H + c ∨ x + T = c ∨ r = -(H : ZMod b) →
    ∑ u ∈ Finset.range b,
      ((Fu u (x + r) - Fu u (r + u)) * reading m a (T + u) (x - u)
        + (Fu u (x + T - (H + c : ℕ) + u) + Fu u (r + u))
          * reading m a (T + u) (x + (shift (H + c) r : ZMod b))) = 0

variable {hdb : d ∣ b} {m : Measured w H b c Fu}

theorem rep_bounds [NeZero b] (h : ℕ) (x : ZMod b) : b + h ≤ rep b h x ∧ rep b h x < 2 * b + h := by
  have := ZMod.val_lt (x - ((b + h : ℕ) : ZMod b))
  unfold rep
  omega

theorem cast_rep [NeZero b] (h : ℕ) (x : ZMod b) : (rep b h x : ZMod b) = x := by
  unfold rep
  rw [Nat.cast_add, ZMod.natCast_zmod_val, add_sub_cancel]

/-- A number of the window is the representative of its residue. -/
theorem eq_rep [NeZero b] {h y : ℕ} {x : ZMod b} (h1 : b + h ≤ y) (h2 : y < 2 * b + h)
    (hy : (y : ZMod b) = x) : y = rep b h x := by
  unfold rep
  rw [← hy, ← Nat.cast_sub h1, ZMod.val_natCast_of_lt (by omega)]
  omega

/-- The representative is irrelevant on the window `(h, 3b + h)`. -/
theorem delta_eq_reading [NeZero b] (R : ReadingData hdb m a Tm) (T : ℕ) {y : ℕ} {x : ZMod b}
    (h1 : H + c < y) (h2 : y < 3 * b + (H + c)) (hy : (y : ZMod b) = x) :
    delta m a T y = reading m a T x := by
  have hb : H + c < b := by
    by_contra hcon
    have := m.step
    omega
  unfold reading
  rcases lt_or_ge y (b + (H + c)) with low | low
  · rw [← R.invariant T y h1 (by omega), ← eq_rep (b := b) (y := y + b) (h := H + c) (x := x)
      (by omega) (by omega) (by rw [Nat.cast_add, ZMod.natCast_self, add_zero, hy])]
  rcases lt_or_ge y (2 * b + (H + c)) with mid | high
  · rw [← eq_rep low mid hy]
  obtain ⟨z, rfl⟩ : ∃ z, y = z + b := ⟨y - b, by omega⟩
  rw [R.invariant T z (by omega) (by omega), ← eq_rep (b := b) (y := z) (h := H + c) (x := x)
    (by omega) (by omega) (by rwa [Nat.cast_add, ZMod.natCast_self, add_zero] at hy)]

/-- **Every test is placed or vanishes.** -/
theorem tPlaced_reading [NeZero b] (R : ReadingData hdb m a Tm) :
    TPlaced hdb dvd_rfl Fu (H + c) b (reading m a) := by
  intro T x r hx hr hex
  have hs := m.step
  have cast : ∀ z : ZMod b, ZMod.castHom (dvd_refl b) (ZMod b) z = z := fun z => by simp
  simp only [cast]
  by_cases res0 : T ≤ H + c ∨ x + T = c ∨ r = -(H : ZMod b)
  · exact Or.inl (R.residual T x r hx hr hex res0)
  obtain ⟨hT, hcol, hsh⟩ : H + c < T ∧ x + T ≠ c ∧ r ≠ -(H : ZMod b) := by
    push Not at res0
    exact res0
  by_cases big : Tm < T
  · left
    refine Finset.sum_eq_zero fun u _ => ?_
    have z : ∀ y : ZMod b, reading m a (T + u) y = 0 := fun y =>
      R.large _ _ (by omega) (rep_bounds _ y).1 (rep_bounds _ y).2
    rw [z, z, mul_zero, mul_zero, add_zero]
  right
  -- the positions
  obtain ⟨t, ht0, htb, hrt⟩ : ∃ t, 0 < t ∧ t ≤ b ∧ r = (t : ZMod b) - (H + c : ℕ) := by
    refine ⟨(r + ((H + c - 1 : ℕ) : ZMod b)).val + 1, by omega, ZMod.val_lt _, ?_⟩
    rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_sub (show 1 ≤ H + c by
      have := R.width; omega)]
    push_cast
    ring
  have room := R.room
  have hw := R.width
  have hb : H + c < b := by omega
  obtain ⟨i, hi⟩ : ∃ i, i = rep b (H + c) x := ⟨_, rfl⟩
  have i1 : b + (H + c) ≤ i := hi ▸ (rep_bounds _ x).1
  have i2 : i < 2 * b + (H + c) := hi ▸ (rep_bounds _ x).2
  obtain ⟨I, hI⟩ : ∃ I, I + (H + c) = i + t := ⟨i + t - (H + c), by omega⟩
  have ix : (i : ZMod b) = x := by rw [hi, cast_rep]
  have Ix : (I : ZMod b) = x + r := by
    have e : ((I + (H + c) : ℕ) : ZMod b) = ((i + t : ℕ) : ZMod b) := by rw [hI]
    push_cast at e
    rw [ix] at e
    rw [hrt]
    push_cast
    linear_combination e
  have castN : (N : ZMod b) = c := by
    obtain ⟨k, hk⟩ := m.span.2
    rw [show N = c + b * k by have := m.span.1; omega]
    simp
  have exI : ¬b ∣ I := fun h => hr (by
    simp only [res, cast]
    rw [← map_add, ← Ix, (ZMod.natCast_eq_zero_iff I b).2 h, map_zero])
  have exJ : ¬b ∣ (N - (i + T)) := fun h => hcol (by
    have e := (ZMod.natCast_eq_zero_iff _ b).2 h
    rw [Nat.cast_sub (by omega), castN, Nat.cast_add, ix] at e
    linear_combination -e)
  have exK : ¬b ∣ (N - t) := fun h => hsh (by
    have e := (ZMod.natCast_eq_zero_iff _ b).2 h
    rw [Nat.cast_sub (by omega), castN] at e
    rw [hrt]
    push_cast
    linear_combination -e)
  have sh : shift (H + c) r = (t : ℤ) - (H + c : ℕ) := by
    unfold shift
    have e : r + ((H + c - 1 : ℕ) : ZMod b) = ((t - 1 : ℕ) : ZMod b) := by
      rw [hrt, Nat.cast_sub (show 1 ≤ H + c by omega), Nat.cast_sub (show 1 ≤ t by omega)]
      ring
    rw [e, ZMod.val_natCast_of_lt (by omega)]
    omega
  -- the moving entries of grades `u ≥ b` vanish at both placements
  have zero : ∀ i' I' u : ℕ, b ≤ u → i' < 3 * b + (H + c) + a → I' < 3 * b + (H + c) + a →
      I' + (H + c) = i' + t → (root m).arms i' T t I' (i' + T) u = 0 := by
    intro i' I' u hu h2 h4 h5
    have z1 : (root m).ent ((t : ℤ) - T - u) t = 0 := by
      unfold Board.ent SkewExistenceAyb.cint
      rw [ite_eq_right (by omega)]
    have z2 : (root m).ent (((root m).l : ℤ) - t) (((root m).l : ℤ) - t + T + u) = 0 := by
      change (root m).ent ((N : ℤ) - t) ((N : ℤ) - t + T + u) = 0
      unfold Board.ent SkewExistenceAyb.cint
      rw [ite_eq_right (by change ¬(_ ∧ 0 ≤ (N : ℤ) - _); omega)]
    have z3 : (root m).ent ((i' : ℤ) - u) (i' + T : ℕ) = 0 := by
      by_cases h : u ≤ i'
      · rw [show (i' : ℤ) - u = (i' - u : ℕ) by omega]
        exact R.long _ _ (by omega) (by omega)
      · unfold Board.ent SkewExistenceAyb.cint
        rw [ite_eq_right (by omega)]
    have z4 : (root m).ent I' (((i' + T : ℕ) : ℤ) + t - (root m).e + u) = 0 := by
      change (root m).ent I' (((i' + T : ℕ) : ℤ) + t - (H + c : ℕ) + u) = 0
      rw [show ((i' + T : ℕ) : ℤ) + t - (H + c : ℕ) + u = (I' + T + u : ℕ) by omega]
      exact R.long _ _ h4 (by omega)
    simp only [Board.arms, z1, z2, z3, z4, mul_zero, sub_zero, add_zero]
  obtain ⟨k, hk⟩ := R.dvd
  refine ⟨?_⟩
  rw [hrt]
  refine ofMeasured m dvd_rfl (x := x) (a := a) (i := i) (I := I) (T := T) (t := t) R.dvd ht0 htb
    hI (by omega) R.width hT (by omega) (by omega) exI exJ exK (by rw [cast, ix]) ?_ ?_ ?_
  · intro u hu
    have h := delta_eq_reading R (T + u) (y := i - u) (x := x - u) (by omega) (by omega)
      (by rw [Nat.cast_sub (by omega), ix])
    rw [← h]
    unfold delta
    rw [show (i : ℤ) - u = (i - u : ℕ) by omega,
      show ((i + a : ℕ) : ℤ) - u = (i - u + a : ℕ) by omega,
      show i - u + (T + u) = i + T by omega, show i - u + a + (T + u) = i + T + a by omega]
  · intro u hu
    have h := delta_eq_reading R (T + u) (y := I) (x := x + (((t : ℤ) - (H + c : ℕ) : ℤ) : ZMod b))
      (by omega) (by omega) (by rw [Ix, hrt]; push_cast; ring)
    rw [← h]
    unfold delta
    rw [show ((i + T : ℕ) : ℤ) + t - (H + c : ℕ) + u = (I + (T + u) : ℕ) by omega,
      show ((i + T + a : ℕ) : ℤ) + t - (H + c : ℕ) + u = (I + a + (T + u) : ℕ) by omega]
  · refine Finset.sum_eq_zero fun u hu => ?_
    have hu' := (Finset.mem_Ico.1 hu).1
    rw [zero i I u hu' (by omega) (by omega) hI, show i + T + a = i + a + T by omega,
      zero (i + a) (I + a) u hu' (by omega) (by omega) (by omega), sub_self]

/-- **`Columns.OrderedAt` for two measured words.** -/
theorem orderedAt_reading [NeZero b] (R : ReadingData hdb m a Tm) :
    OrderedAt hdb dvd_rfl Fu (H + c) b (reading m a) :=
  (tPlaced_reading R).orderedAt

end SkewExistenceAyb.TwoWords
