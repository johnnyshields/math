/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.WideCross.ShiftedRow
import SkewExistenceAyb.Placements.CellSteps

/-!
# `eq:delayed-row` between two pairs of a domain at any displacement

`shields-2026-skew-existence-ayb.tex`, `subsec:empty-colors`, `subsec:reverse-masks`, items of any
width.

* `shifted_delayed_row`: `eq:delayed-row`.
* `shifted_delayed_row_diag`: the row at `n = δ` with its extra diagonal term.
-/

namespace SkewExistenceAyb.WideCross

open Finset SkewExistenceAyb SkewExistenceAyb.Placements SkewExistenceAyb.Wide

variable {g δ m m₀ : ℕ} {Fp : ℕ → ZMod g → HField} {B : Board HField}
  {c c' r₀ r' : ℕ → ℕ → HField}

/-- `shifted_pair_row` with the squares written as entries of the board. -/
theorem shifted_row_ent [NeZero g] (P : ShiftedPairFacts g δ Fp B m c c')
    (P₀ : ShiftedPairFacts g δ Fp B m₀ r₀ r') {n a t : ℕ} (a0 : 0 < a) (δa : δ < a + t)
    (nδ : n + δ < g) (ag : a + n < g) (t0 : 0 < t) (tg : t + n < g) (off : ¬g ∣ a + n + t - δ)
    (strict : ∀ x y, 0 < x → x < y → y < g → c x y = r₀ x y ∧ c' x y = r' x y)
    (hs : ∀ x y, 0 < x → x < a → a < y → y < g → c' x y = 0 ∧ r' x y = 0) :
    ∑ u ∈ range (n + 1), (Fp u ((a : ZMod g) + t + n - u) - Fp u t)
        * (B.ent ((m * g + a + n - u : ℕ) : ℤ) (m * g + a : ℕ)
          - B.ent ((m₀ * g + a + n - u : ℕ) : ℤ) (m₀ * g + a : ℕ))
      + ∑ u ∈ range (n + 1), (Fp u a + Fp u t)
        * (B.ent ((m * g + a + n + t - δ : ℕ) : ℤ) (m * g + a + t + u - δ : ℕ)
          - B.ent ((m₀ * g + a + n + t - δ : ℕ) : ℤ) (m₀ * g + a + t + u - δ : ℕ)) = 0 := by
  refine Eq.trans ?_ (shifted_pair_row P P₀ a0 δa nδ ag t0 tg off strict hs)
  congr 1
  refine sum_congr rfl fun u hu => ?_
  have un := mem_range.1 hu
  have e : ∀ j : ℕ, j * g + a + n - u = j * g + (a + n - u) := fun _ => by omega
  rw [e, e, P.sq _ _ (by omega) (by omega) a0 (by omega),
    P₀.sq _ _ (by omega) (by omega) a0 (by omega)]

/-- **`eq:delayed-row`** between the pairs at `m` and `m₀`: `D k` is the difference of the
cells and `D k₂ - D k₃` that of their successors. -/
theorem shifted_delayed_row [NeZero g] (P : ShiftedPairFacts g δ Fp B m c c')
    (P₀ : ShiftedPairFacts g δ Fp B m₀ r₀ r') {ι : Type*} (D : ι → ℕ → ℕ → HField) {n : ℕ}
    (ng : n < g)
    (grow : ∀ x : ZMod g, x ≠ 0 → (∀ v < n, Function.Periodic (Fp v) x) → n < x.val)
    (ch : ∀ k, Changes Fp n (D k)) (k k₂ k₃ : ι)
    (here : ∀ x j, 0 < x → x < g → 0 < j → j < g →
      B.ent ((m * g + x : ℕ) : ℤ) (m * g + j : ℕ) - B.ent ((m₀ * g + x : ℕ) : ℤ) (m₀ * g + j : ℕ)
        = D k x j)
    (next : ∀ x j, 0 < x → x < g → 0 < j → j < g →
      B.ent (((m + 1) * g + x : ℕ) : ℤ) ((m + 1) * g + j : ℕ)
        - B.ent (((m₀ + 1) * g + x : ℕ) : ℤ) ((m₀ + 1) * g + j : ℕ) = D k₂ x j - D k₃ x j)
    (cross : ∀ I J, 0 < J → J < g → g < I → I < 2 * g → I - J ≤ n →
      B.ent ((m * g + I : ℕ) : ℤ) (m * g + J : ℕ)
        = B.ent ((m₀ * g + I : ℕ) : ℤ) (m₀ * g + J : ℕ))
    {a t : ℕ} (δa : δ < a) (nδ : n + δ < g) (ag : a + n < g) (t0 : 0 < t) (tg : t + n < g)
    (strict : ∀ x y, 0 < x → x < y → y < g → c x y = r₀ x y ∧ c' x y = r' x y)
    (hs : ∀ x y, 0 < x → x < a → a < y → y < g → c' x y = 0 ∧ r' x y = 0)
    (aP : ∀ v < n, Function.Periodic (Fp v) (a : ZMod g))
    (toff : ¬∀ v < n, Function.Periodic (Fp v) ((t : ZMod g) + n - δ)) :
    D k a a * (Fp n (t + a) - Fp n t)
      + ∑ v ∈ range n, D k (a + n - v) a * (Fp v (t + (n - v : ℕ)) - Fp v t) = 0 := by
  have a0 : 0 < a := by omega
  have g0 : 0 < g := Nat.pos_of_ne_zero (NeZero.ne g)
  have gcast : (g : ZMod g) = 0 := ZMod.natCast_self g
  have Ic : ((a + n + t - δ : ℕ) : ZMod g) = a + n + t - δ := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have Ioff : ¬∀ v < n, Function.Periodic (Fp v) ((a + n + t - δ : ℕ) : ZMod g) := fun h => by
    refine toff fun v hv => ?_
    have := (h v hv).sub_period (aP v hv)
    rwa [show ((a + n + t - δ : ℕ) : ZMod g) - a = t + n - δ by rw [Ic]; ring] at this
  have off : ¬g ∣ a + n + t - δ := fun d => by
    refine Ioff fun v _ => ?_
    rw [(ZMod.natCast_eq_zero_iff _ _).2 d]
    exact fun s => by rw [add_zero]
  have zeroM : ∀ u (j : ℕ), Function.Periodic (Fp u) (j : ZMod g) → u < g →
      (j : ZMod g) = a + t + u - δ → Fp u a + Fp u t = 0 := by
    intro u j per ug e
    have h1 := per ((δ : ZMod g) - u - t)
    have sk := P.skew u ug t
    rw [e, show (δ : ZMod g) - u - t + (a + t + u - δ) = a by ring] at h1
    rw [h1, sk, neg_add_cancel]
  have row := shifted_row_ent P P₀ a0 (by omega : δ < a + t) nδ ag t0 tg off strict hs
  have first := first_sum (B := B) (t := t) (D k) here aP a0 ag
  have second : ∑ u ∈ range (n + 1), (Fp u a + Fp u t)
      * (B.ent ((m * g + a + n + t - δ : ℕ) : ℤ) (m * g + a + t + u - δ : ℕ)
        - B.ent ((m₀ * g + a + n + t - δ : ℕ) : ℤ) (m₀ * g + a + t + u - δ : ℕ)) = 0 := by
    refine sum_eq_zero fun u hu => ?_
    have un : u ≤ n := by have := mem_range.1 hu; omega
    set I := a + n + t - δ with hI
    set J := a + t + u - δ with hJ
    have eI : ∀ m' : ℕ, m' * g + a + n + t - δ = m' * g + I := fun _ => by omega
    have eJ : ∀ m' : ℕ, m' * g + a + t + u - δ = m' * g + J := fun _ => by omega
    rw [eI, eI, eJ, eJ]
    have J0 : 0 < J := by omega
    have JI : J ≤ I := by omega
    have I2 : I < 2 * g := by omega
    have castJ : (J : ZMod g) = a + t + u - δ := by
      rw [hJ, Nat.cast_sub (by omega)]; push_cast; ring
    have Ig : I ≠ g := fun e => off (by rw [e])
    -- a nonzero difference in one cell forces the multiplier to vanish
    have kill : ∀ (k' : ι) (x j : ℕ), 0 < j → j ≤ x → x < g → (x : ZMod g) = (I : ZMod g) →
        (j : ZMod g) = (J : ZMod g) → x - j = I - J → D k' x j ≠ 0 → Fp u a + Fp u t = 0 := by
      intro k' x j j0 jx xg cx cj len ne
      have xoff : ¬∀ v < n, Function.Periodic (Fp v) (x : ZMod g) := by rwa [cx]
      rcases un.lt_or_eq with lt | eq
      · refine zeroM u j ((ch k').periodic_low ng grow lt j0 jx xg (by omega) xoff ne)
          (by omega) ?_
        rw [cj, castJ]
      · have xj : j = x := by omega
        rw [xj] at ne
        exact absurd ((le_delayAt ng.le).1 ((ch k').diag_le (by omega) xg ne)) xoff
    rcases lt_or_gt_of_ne Ig with low | high
    · rw [here I J (by omega) low J0 (by omega)]
      by_cases z : D k I J = 0
      · rw [z, mul_zero]
      rw [kill k I J J0 JI low rfl rfl rfl z, zero_mul]
    rcases lt_trichotomy J g with Jlow | Jeq | Jhigh
    · rcases un.lt_or_eq with lt | eq
      · rw [cross I J J0 Jlow high I2 (by omega), sub_self, mul_zero]
      · omega
    · rcases un.lt_or_eq with lt | eq
      swap
      · omega
      have per : Function.Periodic (Fp u) (J : ZMod g) := by
        rw [Jeq, gcast]
        exact fun s => by rw [add_zero]
      rw [zeroM u J per (by omega) castJ, zero_mul]
    have shift : ∀ y : ℕ, g ≤ y → ((y - g : ℕ) : ZMod g) = y := fun y hy => by
      rw [Nat.cast_sub hy, gcast, sub_zero]
    have eI' : ∀ m' : ℕ, m' * g + I = (m' + 1) * g + (I - g) := fun m' => by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have eJ' : ∀ m' : ℕ, m' * g + J = (m' + 1) * g + (J - g) := fun m' => by
      rw [Nat.add_mul, Nat.one_mul]; omega
    rw [eI' m, eI' m₀, eJ' m, eJ' m₀,
      next (I - g) (J - g) (by omega) (by omega) (by omega) (by omega)]
    have one : ∀ k' : ι, D k' (I - g) (J - g) ≠ 0 → Fp u a + Fp u t = 0 := fun k' ne =>
      kill k' (I - g) (J - g) (by omega) (by omega) (by omega) (shift I high.le)
        (shift J Jhigh.le) (by omega) ne
    by_cases z2 : D k₂ (I - g) (J - g) = 0
    · by_cases z3 : D k₃ (I - g) (J - g) = 0
      · rw [z2, z3, sub_self, mul_zero]
      · rw [one k₃ z3, zero_mul]
    · rw [one k₂ z2, zero_mul]
  rw [first, second, add_zero] at row
  exact row

/-- **The row at `n = δ` on the class of `0`** (`subsec:reverse-masks`): the second family keeps
only the diagonal entry at `a + t`, with multiplier `F_n(t)`. -/
theorem shifted_delayed_row_diag [NeZero g] {n : ℕ} (P : ShiftedPairFacts g n Fp B m c c')
    (P₀ : ShiftedPairFacts g n Fp B m₀ r₀ r') {ι : Type*} (D : ι → ℕ → ℕ → HField) {d : ℕ}
    (n0 : 0 < n) (nd : n < d)
    (low : ∀ x : ZMod g, Function.Periodic (Fp 0) x → d ∣ x.val) (blank : Fp 0 0 = 0)
    (ch : ∀ k, Changes Fp n (D k)) (k k₂ k₃ : ι)
    (here : ∀ x j, 0 < x → x < g → 0 < j → j < g →
      B.ent ((m * g + x : ℕ) : ℤ) (m * g + j : ℕ) - B.ent ((m₀ * g + x : ℕ) : ℤ) (m₀ * g + j : ℕ)
        = D k x j)
    (next : ∀ x j, 0 < x → x < g → 0 < j → j < g →
      B.ent (((m + 1) * g + x : ℕ) : ℤ) ((m + 1) * g + j : ℕ)
        - B.ent (((m₀ + 1) * g + x : ℕ) : ℤ) ((m₀ + 1) * g + j : ℕ) = D k₂ x j - D k₃ x j)
    (cross : ∀ I J, 0 < J → J < g → g < I → I < 2 * g → I - J ≤ n →
      B.ent ((m * g + I : ℕ) : ℤ) (m * g + J : ℕ)
        = B.ent ((m₀ * g + I : ℕ) : ℤ) (m₀ * g + J : ℕ))
    {a t : ℕ} (a0 : 0 < a) (ag : a + n < g) (t0 : 0 < t) (tg : t + n < g)
    (strict : ∀ x y, 0 < x → x < y → y < g → c x y = r₀ x y ∧ c' x y = r' x y)
    (hs : ∀ x y, 0 < x → x < a → a < y → y < g → c' x y = 0 ∧ r' x y = 0)
    (aP : ∀ v < n, Function.Periodic (Fp v) (a : ZMod g))
    (tP : ∀ v < n, Function.Periodic (Fp v) (t : ZMod g))
    (ta : (t : ZMod g) + a ≠ 0) (za : Fp n a = 0) :
    D k a a * (Fp n (t + a) - Fp n t)
      + ∑ v ∈ range n, D k (a + n - v) a * (Fp v (t + (n - v : ℕ)) - Fp v t)
      + Fp n t * (B.ent ((m * g + a + t : ℕ) : ℤ) (m * g + a + t : ℕ)
          - B.ent ((m₀ * g + a + t : ℕ) : ℤ) (m₀ * g + a + t : ℕ)) = 0 := by
  have g0 : 0 < g := Nat.pos_of_ne_zero (NeZero.ne g)
  have ng : n < g := by omega
  have gcast : (g : ZMod g) = 0 := ZMod.natCast_self g
  have da : d ∣ a := by
    have := low _ (aP 0 n0)
    rwa [ZMod.val_natCast_of_lt (by omega : a < g)] at this
  have na : n < a := by
    have := Nat.le_of_dvd a0 da
    omega
  have off : ¬g ∣ a + t := fun c => ta (by
    rw [add_comm, ← Nat.cast_add]
    exact (ZMod.natCast_eq_zero_iff _ _).2 c)
  have e0 : ∀ m' : ℕ, m' * g + a + n + t - n = m' * g + a + t := fun _ => by omega
  have nn : n + n < g := by
    have := na
    omega
  have row := shifted_row_ent P P₀ a0 (by omega : n < a + t) nn ag t0 tg
    (by rwa [show a + n + t - n = a + t by omega]) strict hs
  rw [first_sum (B := B) (t := t) (D k) here aP a0 ag] at row
  simp only [e0] at row
  have second : ∑ u ∈ range (n + 1), (Fp u a + Fp u t)
        * (B.ent ((m * g + a + t : ℕ) : ℤ) (m * g + a + t + u - n : ℕ)
          - B.ent ((m₀ * g + a + t : ℕ) : ℤ) (m₀ * g + a + t + u - n : ℕ))
      = Fp n t * (B.ent ((m * g + a + t : ℕ) : ℤ) (m * g + a + t : ℕ)
          - B.ent ((m₀ * g + a + t : ℕ) : ℤ) (m₀ * g + a + t : ℕ)) := by
    rw [sum_range_succ, sum_eq_zero, zero_add, za, zero_add,
      show m * g + a + t + n - n = m * g + a + t by omega,
      show m₀ * g + a + t + n - n = m₀ * g + a + t by omega]
    intro u hu
    have un := mem_range.1 hu
    rcases Nat.eq_zero_or_pos u with rfl | u0
    · have h1 := aP 0 n0 0
      have h2 := tP 0 n0 0
      rw [zero_add] at h1 h2
      rw [h1, h2, blank, add_zero, zero_mul]
    set I := a + t with hI
    set J := a + t + u - n with hJ
    have eJ : ∀ m' : ℕ, m' * g + a + t + u - n = m' * g + J := fun _ => by omega
    have eI : ∀ m' : ℕ, m' * g + a + t = m' * g + I := fun _ => by omega
    rw [eJ, eJ, eI, eI]
    have J0 : 0 < J := by omega
    have JI : J ≤ I := by omega
    have I2 : I < 2 * g := by omega
    have len : I - J = n - u := by omega
    have IP : Function.Periodic (Fp 0) (I : ZMod g) := by
      rw [hI, Nat.cast_add]
      exact (aP 0 n0).add_period (tP 0 n0)
    -- the column is not a period of the leading list
    have Joff : ¬Function.Periodic (Fp 0) (J : ZMod g) := fun h => by
      have p := IP.sub_period h
      rw [← Nat.cast_sub JI, len] at p
      have := low _ p
      rw [ZMod.val_natCast_of_lt (by omega : n - u < g)] at this
      have := Nat.eq_zero_of_dvd_of_lt this (by omega)
      omega
    have zero : ∀ (k' : ι) (x j : ℕ), 0 < j → j ≤ x → x < g → (j : ZMod g) = (J : ZMod g) →
        x - j = n - u → D k' x j = 0 := by
      intro k' x j j0 jx xg cj l
      by_contra ne
      have min := (ch k').minimal x j j0 jx xg ne
      have w : 1 ≤ delayAt Fp (j : ZMod g) := by omega
      have := (le_delayAt (by omega : 1 ≤ g)).1 w 0 Nat.one_pos
      rw [cj] at this
      exact Joff this
    have Ig : I ≠ g := fun e => off (by rw [e])
    rcases lt_or_gt_of_ne Ig with lo | hi
    · rw [here I J (by omega) lo J0 (by omega),
        zero k I J J0 JI lo rfl len, mul_zero]
    have shift : ∀ y : ℕ, g ≤ y → ((y - g : ℕ) : ZMod g) = y := fun y hy => by
      rw [Nat.cast_sub hy, gcast, sub_zero]
    rcases lt_trichotomy J g with Jlo | Jeq | Jhi
    · rw [cross I J J0 Jlo hi I2 (by omega), sub_self, mul_zero]
    · refine absurd ?_ Joff
      rw [Jeq, gcast]
      exact fun s => by rw [add_zero]
    have eI' : ∀ m' : ℕ, m' * g + I = (m' + 1) * g + (I - g) := fun m' => by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have eJ' : ∀ m' : ℕ, m' * g + J = (m' + 1) * g + (J - g) := fun m' => by
      rw [Nat.add_mul, Nat.one_mul]; omega
    rw [eI' m, eI' m₀, eJ' m, eJ' m₀,
      next (I - g) (J - g) (by omega) (by omega) (by omega) (by omega),
      zero k₂ (I - g) (J - g) (by omega) (by omega) (by omega) (shift J Jhi.le) (by omega),
      zero k₃ (I - g) (J - g) (by omega) (by omega) (by omega) (shift J Jhi.le) (by omega),
      sub_self, mul_zero]
  rw [second] at row
  exact row

end SkewExistenceAyb.WideCross
