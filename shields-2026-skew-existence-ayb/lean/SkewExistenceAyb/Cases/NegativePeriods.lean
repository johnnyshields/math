/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Cases.NegativeAges
import SkewExistenceAyb.Cases.SameLifts
import SkewExistenceAyb.Algebra.CyclicProduct

/-!
# The periods of the proper output profiles (`subsec:negative-ages`)

With `Z^w_j = X_{m+r-j,j+w}`, a position `j` is *regular* when `l` divides neither `j - r` nor
`j + w`.  From `eq:negative-shift` and `eq:same-lifts`: on the regular positions `Z^w` has period
`p` (the two comparisons), then every active shift acts individually (`lem:product`), so `Z^w` has
period `q` for `w < q`, and `Z^v` has period `l` for `v < l` (`Negative.period_q`,
`Negative.period_l`).
-/

namespace SkewExistenceAyb.Induction

open Finset Function

/-- The data of `subsec:negative-ages`: two arrays with `eq:polarized` on the box of side `M`,
the modulus `l` of `eq:negative-gcd`, and the two lifts `t`, `t + p` of the first support site of
the second reading with equal layers (`eq:same-lifts`). -/
structure Negative (X Y : ℕ → ℕ → HField) (m n p q l r t M : ℕ) : Prop where
  guard : Guard X Y m n 1 p
  gcd : NegativeGcd Y n p q l
  greatest : ∀ k, NegativeGcd Y n p q k → k ∣ l
  pol : ∀ a ≤ M, ∀ b ≤ M, ∀ c ≤ M,
    (∑ e ∈ range (b + 1), X a e * Y (b - e) c + ∑ e ∈ range (a + 1), X e b * Y c (a - e))
      + (∑ e ∈ range (c + 1), X b e * Y (c - e) a + ∑ e ∈ range (b + 1), X e c * Y a (b - e))
      + (∑ e ∈ range (a + 1), X c e * Y (a - e) b + ∑ e ∈ range (c + 1), X e a * Y b (c - e)) = 0
  mM : m + r ≤ M
  lower : ∀ i j, m < i + j → i + j < m + r → X i j = 0
  qH : q ≤ m - n
  qn : q ∣ n
  qp : q ∣ p
  qt : q ≤ t
  lead : Y (n - t) t ≠ 0
  room : p + 2 * t + q ≤ m
  tn : t + p ≤ n
  same : ∀ s < q, Guard.layer Y n s (n - t) = Guard.layer Y n s (n - t - p)
  gen : (q : ℤ) ∈ AddSubgroup.closure
    (insert (p : ℤ) {x : ℤ | ∃ j : ℕ, j < p ∧ Y (n - j) j ≠ 0 ∧ (j : ℤ) = x})

namespace Negative

variable {X Y : ℕ → ℕ → HField} {m n p q l r t M : ℕ}

/-- `j` is regular for the layer `w`. -/
def Regular (r l w j : ℕ) : Prop := ¬(l : ℤ) ∣ (j : ℤ) - r ∧ ¬l ∣ j + w

theorem pos (N : Negative X Y m n p q l r t M) : 0 < l ∧ 0 < q ∧ 0 < p ∧ l ∣ t ∧ l ∣ n := by
  have p0 : 0 < p := by have := N.guard.room; omega
  have q0 : 0 < q := Nat.pos_of_dvd_of_pos N.qp p0
  have l0 : 0 < l := Nat.pos_of_dvd_of_pos N.gcd.dvd_p p0
  have tn := N.tn
  have := N.gcd.grid 0 q0 (n - t) t (by omega) N.lead
  exact ⟨l0, q0, p0, this.2, N.gcd.dvd_n⟩

/-- A nonzero layer at an `l`-site has its cost on `l ℤ`. -/
theorem cost (N : Negative X Y m n p q l r t M) {a s : ℕ} (la : l ∣ a) (sq : s < q)
    (ne : Guard.layer Y n s a ≠ 0) : l ∣ s ∧ a ≤ n + s := by
  unfold Guard.layer at ne
  split_ifs at ne with h
  swap
  · exact absurd rfl ne
  refine ⟨?_, h⟩
  have := (N.gcd.grid s sq a (n + s - a) (by omega) ne).2
  have h1 : l ∣ n + s - a + a := Nat.dvd_add this la
  rw [Nat.sub_add_cancel h] at h1
  exact (Nat.dvd_add_right N.gcd.dvd_n).1 h1

private theorem shift_eq_zero (N : Negative X Y m n p q l r t M) {a j w : ℕ} (wq : w < q)
    (la : l ∣ a) (am : a ≤ m) (aj : a ≤ n + j) (rj : r ≤ j) (fit : j + n + w - a ≤ m + r)
    (jm : j ≤ m + r) (reg : Regular r l w j) :
    ∑ s ∈ range (w + 1), Guard.layer Y n s a
      * (X (m + r - j) (j + (w - s)) - X (m + r - (j + n + s - a)) (j + n + w - a)) = 0 :=
  N.guard.negative_shift N.gcd N.pol N.mM N.lower N.qH wq la am aj rj fit jm reg.1 reg.2

private theorem regular_add {w j w' j' : ℕ} (reg : Regular r l w j)
    (h1 : (l : ℤ) ∣ (j' : ℤ) - j) (h2 : (l : ℤ) ∣ ((j' + w' : ℕ) : ℤ) - ((j + w : ℕ) : ℤ)) :
    Regular r l w' j' := by
  constructor
  · intro c
    refine reg.1 ?_
    have := dvd_sub c h1
    rwa [show (j' : ℤ) - r - ((j' : ℤ) - j) = (j : ℤ) - r by ring] at this
  · intro c
    refine reg.2 (Int.natCast_dvd_natCast.1 ?_)
    have := dvd_sub (Int.natCast_dvd_natCast.2 c) h2
    rwa [show ((j' + w' : ℕ) : ℤ) - (((j' + w' : ℕ) : ℤ) - ((j + w : ℕ) : ℤ))
      = ((j + w : ℕ) : ℤ) by ring] at this

/-- **The `p`-step** (the two comparisons at `t` and `t + p`). -/
theorem step (N : Negative X Y m n p q l r t M) :
    ∀ w < q, ∀ J, r ≤ J → J + p + w ≤ m + r → Regular r l w J →
      X (m + r - (J + p)) (J + p + w) = X (m + r - J) (J + w) := by
  obtain ⟨l0, q0, p0, lt, ln⟩ := N.pos
  have lp := N.gcd.dvd_p
  have tn := N.tn
  have room := N.room
  have qt := N.qt
  have nm := N.guard.nm
  intro w
  induction w using Nat.strong_induction_on with
  | _ w IH =>
  intro wq J rJ fit reg
  have la : l ∣ n - t := Nat.dvd_sub ln lt
  have la' : l ∣ n - t - p := Nat.dvd_sub la lp
  have lt' : (l : ℤ) ∣ t := by exact_mod_cast lt
  have lp' : (l : ℤ) ∣ p := by exact_mod_cast lp
  set V : ℕ → HField := fun s => Guard.layer Y n s (n - t) with hV
  have V0 : V 0 ≠ 0 := by
    simp only [hV, Guard.layer]
    rw [ite_eq_left (by omega), show n + 0 - (n - t) = t by omega]
    exact N.lead
  have V' : ∀ s ∈ range (w + 1), Guard.layer Y n s (n - t - p) = V s := fun s hs => by
    rw [mem_range] at hs
    exact (N.same s (by omega)).symm
  -- the lower costs
  have lower : ∀ (s : ℕ), 0 < s → s ≤ w → V s ≠ 0 → ∀ J', r ≤ J' →
      (l : ℤ) ∣ (J' : ℤ) - J → J' + p + w ≤ m + r + s →
      X (m + r - (J' + p)) (J' + p + (w - s)) = X (m + r - J') (J' + (w - s)) := by
    intro s s0 sw ne J' rJ' dJ fit'
    have ls := (N.cost la (show s < q by omega) ne).1
    have ls' : (l : ℤ) ∣ s := by exact_mod_cast ls
    refine IH (w - s) (by omega) (by omega) J' rJ' (by omega) (regular_add reg dJ ?_)
    have := dvd_sub dJ ls'
    rwa [show ((J' + (w - s) : ℕ) : ℤ) - ((J + w : ℕ) : ℤ) = (J' : ℤ) - J - s by omega]
  -- reduce to the sum over the costs with a single surviving term
  have finish : ∑ s ∈ range (w + 1), V s
      * (X (m + r - (J + p)) (J + p + (w - s)) - X (m + r - J) (J + (w - s))) = 0 →
      (∀ s, 0 < s → s ≤ w → V s ≠ 0 →
        X (m + r - (J + p)) (J + p + (w - s)) = X (m + r - J) (J + (w - s))) →
      X (m + r - (J + p)) (J + p + w) = X (m + r - J) (J + w) := by
    intro sum zero
    rw [sum_eq_single 0] at sum
    · rw [Nat.sub_zero] at sum
      exact sub_eq_zero.1 ((mul_eq_zero.1 sum).resolve_left V0)
    · intro s hs s0
      rw [mem_range] at hs
      by_cases ne : V s = 0
      · rw [ne, zero_mul]
      rw [zero s (Nat.pos_of_ne_zero s0) (by omega) ne, sub_self, mul_zero]
    · exact fun c => absurd (mem_range.2 (by omega)) c
  rcases le_or_gt (r + t) J with c | c
  · -- the two comparisons at the same start
    set j := J - t with hj
    have ej : j + t = J := by omega
    have regj : Regular r l w j := regular_add reg
      (by rw [show (j : ℤ) - J = -(t : ℤ) by omega]; exact lt'.neg_right)
      (by rw [show ((j + w : ℕ) : ℤ) - ((J + w : ℕ) : ℤ) = -(t : ℤ) by omega]
          exact lt'.neg_right)
    have e1 := N.shift_eq_zero wq la (by omega) (show n - t ≤ n + j by omega) (by omega)
      (by omega) (by omega) regj
    have e2 := N.shift_eq_zero wq la' (by omega) (show n - t - p ≤ n + j by omega) (by omega)
      (by omega) (by omega) regj
    rw [sum_congr rfl fun s hs => by rw [V' s hs]] at e2
    have sum : ∑ s ∈ range (w + 1), V s
        * (X (m + r - (J + s + p)) (J + p + w) - X (m + r - (J + s)) (J + w)) = 0 := by
      have h : ∑ s ∈ range (w + 1), V s
          * (X (m + r - j) (j + (w - s)) - X (m + r - (j + n + s - (n - t))) (j + n + w - (n - t)))
          - ∑ s ∈ range (w + 1), V s * (X (m + r - j) (j + (w - s))
            - X (m + r - (j + n + s - (n - t - p))) (j + n + w - (n - t - p))) = 0 := by
        rw [e1, e2, sub_zero]
      rw [← sum_sub_distrib] at h
      rw [← h]
      refine sum_congr rfl fun s _ => ?_
      rw [show j + n + s - (n - t) = J + s by omega, show j + n + w - (n - t) = J + w by omega,
        show j + n + s - (n - t - p) = J + s + p by omega,
        show j + n + w - (n - t - p) = J + p + w by omega]
      ring
    -- the lower costs move both terms to the same cost
    have sum' : ∑ s ∈ range (w + 1), V s
        * (X (m + r - (J + s + p)) (J + s + p + (w - s))
          - X (m + r - (J + s)) (J + s + (w - s))) = 0 := by
      rw [← sum]
      refine sum_congr rfl fun s hs => ?_
      rw [mem_range] at hs
      rw [show J + s + p + (w - s) = J + p + w by omega,
        show J + s + (w - s) = J + w by omega]
    rw [sum_eq_single 0] at sum'
    · rw [Nat.add_zero, Nat.sub_zero] at sum'
      exact sub_eq_zero.1 ((mul_eq_zero.1 sum').resolve_left V0)
    · intro s hs s0
      rw [mem_range] at hs
      by_cases ne : V s = 0
      · rw [ne, zero_mul]
      have ls := (N.cost la (show s < q by omega) ne).1
      have ls' : (l : ℤ) ∣ s := by exact_mod_cast ls
      have regs : Regular r l (w - s) (J + s) := regular_add reg
        (by rw [show ((J + s : ℕ) : ℤ) - J = (s : ℤ) by omega]; exact ls')
        (by rw [show ((J + s + (w - s) : ℕ) : ℤ) - ((J + w : ℕ) : ℤ) = 0 by omega]
            exact dvd_zero _)
      rw [IH (w - s) (by omega) (by omega) (J + s) (by omega) (by omega) regs, sub_self,
        mul_zero]
    · exact fun c => absurd (mem_range.2 (by omega)) c
  · -- the two comparisons at the same landing
    have regp : Regular r l w (J + p) := regular_add reg
      (by rw [show ((J + p : ℕ) : ℤ) - J = (p : ℤ) by omega]; exact lp')
      (by rw [show ((J + p + w : ℕ) : ℤ) - ((J + w : ℕ) : ℤ) = (p : ℤ) by omega]; exact lp')
    have e1 := N.shift_eq_zero wq la (by omega) (show n - t ≤ n + (J + p) by omega) (by omega)
      (by omega) (by omega) regp
    have e2 := N.shift_eq_zero wq la' (by omega) (show n - t - p ≤ n + J by omega) rJ
      (by omega) (by omega) reg
    rw [sum_congr rfl fun s hs => by rw [V' s hs]] at e2
    refine finish ?_ (fun s s0 sw ne => lower s s0 sw ne J rJ (by rw [sub_self]; exact dvd_zero _)
      (by omega))
    have h : ∑ s ∈ range (w + 1), V s * (X (m + r - (J + p)) (J + p + (w - s))
          - X (m + r - (J + p + n + s - (n - t))) (J + p + n + w - (n - t)))
        - ∑ s ∈ range (w + 1), V s * (X (m + r - J) (J + (w - s))
          - X (m + r - (J + n + s - (n - t - p))) (J + n + w - (n - t - p))) = 0 := by
      rw [e1, e2, sub_zero]
    rw [← sum_sub_distrib] at h
    rw [← h]
    refine sum_congr rfl fun s _ => ?_
    rw [show J + p + n + s - (n - t) = J + p + t + s by omega,
      show J + p + n + w - (n - t) = J + p + t + w by omega,
      show J + n + s - (n - t - p) = J + p + t + s by omega,
      show J + n + w - (n - t - p) = J + p + t + w by omega]
    ring

/-- The cyclic list of the layer `w`: the value at the representative of `ρ` in `[r, r + p)`. -/
def list (X : ℕ → ℕ → HField) (m r p w : ℕ) (ρ : ZMod p) : HField :=
  X (m + r - (r + (ρ - (r : ZMod p)).val)) (r + (ρ - (r : ZMod p)).val + w)

/-- Every regular value of the window is read on the cycle. -/
theorem value (N : Negative X Y m n p q l r t M) {w : ℕ} (wq : w < q) :
    ∀ J, r ≤ J → J + w ≤ m + r → Regular r l w J →
      X (m + r - J) (J + w) = list X m r p w (J : ZMod p) := by
  obtain ⟨-, -, p0, -, -⟩ := N.pos
  have : NeZero p := ⟨p0.ne'⟩
  have lp' : (l : ℤ) ∣ p := by exact_mod_cast N.gcd.dvd_p
  intro J
  induction J using Nat.strong_induction_on with
  | _ J IH =>
  intro rJ fit reg
  rcases lt_or_ge J (r + p) with c | c
  · have e : ((J : ZMod p) - (r : ZMod p)).val = J - r := by
      rw [← Nat.cast_sub rJ, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rw [list, e, Nat.add_sub_cancel' rJ]
  · have reg' : Regular r l w (J - p) := regular_add reg
      (by rw [show ((J - p : ℕ) : ℤ) - J = -(p : ℤ) by omega]; exact lp'.neg_right)
      (by rw [show ((J - p + w : ℕ) : ℤ) - ((J + w : ℕ) : ℤ) = -(p : ℤ) by omega]
          exact lp'.neg_right)
    have h1 := N.step w wq (J - p) (by omega) (by omega) reg'
    rw [Nat.sub_add_cancel (show p ≤ J by omega)] at h1
    rw [h1, IH (J - p) (by omega) (by omega) (by omega) reg',
      Nat.cast_sub (show p ≤ J by omega), ZMod.natCast_self, sub_zero]

/-- The regular classes on the cycle of length `p`. -/
def RegularClass (r l w : ℕ) {p : ℕ} (lp : l ∣ p) (ρ : ZMod p) : Prop :=
  ZMod.castHom lp (ZMod l) ρ ≠ (r : ZMod l) ∧ ZMod.castHom lp (ZMod l) ρ + (w : ZMod l) ≠ 0

theorem regular_iff {r l w p j : ℕ} (lp : l ∣ p) :
    Regular r l w j ↔ RegularClass r l w lp (j : ZMod p) := by
  unfold Regular RegularClass
  rw [map_natCast]
  refine and_congr (not_congr ?_) (not_congr ?_)
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
      sub_eq_zero]
  · rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add]

/-- The shifts `z ∈ l ℤ` which preserve the regular values of the layer `w`. -/
def periods (X : ℕ → ℕ → HField) (m r p l w : ℕ) (lp : l ∣ p) : AddSubgroup ℤ where
  carrier := {z | (l : ℤ) ∣ z ∧ ∀ ρ : ZMod p, RegularClass r l w lp ρ →
    list X m r p w (ρ + (z : ZMod p)) = list X m r p w ρ}
  zero_mem' := ⟨dvd_zero _, fun ρ _ => by rw [Int.cast_zero, add_zero]⟩
  add_mem' := by
    rintro a b ⟨la, ha⟩ ⟨lb, hb⟩
    refine ⟨dvd_add la lb, fun ρ reg => ?_⟩
    have keep : RegularClass r l w lp (ρ + (a : ZMod p)) := by
      have : ZMod.castHom lp (ZMod l) (ρ + (a : ZMod p)) = ZMod.castHom lp (ZMod l) ρ := by
        rw [map_add, map_intCast, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 la, add_zero]
      unfold RegularClass at reg ⊢
      rwa [this]
    rw [Int.cast_add, ← add_assoc, hb _ keep, ha _ reg]
  neg_mem' := by
    rintro a ⟨la, ha⟩
    refine ⟨dvd_neg.2 la, fun ρ reg => ?_⟩
    have keep : RegularClass r l w lp (ρ - (a : ZMod p)) := by
      have : ZMod.castHom lp (ZMod l) (ρ - (a : ZMod p)) = ZMod.castHom lp (ZMod l) ρ := by
        rw [map_sub, map_intCast, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 la, sub_zero]
      unfold RegularClass at reg ⊢
      rwa [this]
    have := ha _ keep
    rw [sub_add_cancel] at this
    rw [Int.cast_neg, ← sub_eq_add_neg]
    exact this.symm

theorem p_mem (N : Negative X Y m n p q l r t M) (w : ℕ) :
    (p : ℤ) ∈ periods X m r p l w N.gcd.dvd_p :=
  ⟨by exact_mod_cast N.gcd.dvd_p, fun ρ _ => by
    rw [Int.cast_natCast, ZMod.natCast_self, add_zero]⟩

/-- **The individual shifts** (`lem:product` on a cycle of length `D`).  The layers `v + l c`,
`c ≤ T`, have period `D`; the shifts of `a` of index below `i₀` act on the layers of total at most
`i₀ + T`; then every shift of `a` of index `i₀ + i` acts on the layer `v + l b`, `i + b ≤ T`. -/
theorem shift_of_periodic (N : Negative X Y m n p q l r t M) {v a D i₀ T : ℕ}
    (vl : v < l) (la : l ∣ a) (am : a ≤ m) (vT : v + l * (i₀ + T) < q) (D0 : 0 < D)
    (fit : max r (a - n) + D + n + q ≤ m + r + a) (fit' : max r (a - n) + D ≤ m + r)
    (per : ∀ c ≤ T, (D : ℤ) ∈ periods X m r p l (v + l * c) N.gcd.dvd_p)
    (lower : ∀ i < i₀, ∀ c, i + c ≤ i₀ + T → Guard.layer Y n (l * i) a ≠ 0 →
      ((n + l * i : ℕ) : ℤ) - a ∈ periods X m r p l (v + l * c) N.gcd.dvd_p) :
    ∀ i b, i + b ≤ T → Guard.layer Y n (l * (i₀ + i)) a ≠ 0 →
      ((n + l * (i₀ + i) : ℕ) : ℤ) - a ∈ periods X m r p l (v + l * b) N.gcd.dvd_p := by
  obtain ⟨l0, q0, p0, lt, ln⟩ := N.pos
  have lp := N.gcd.dvd_p
  have : NeZero p := ⟨p0.ne'⟩
  have lD : (l : ℤ) ∣ (D : ℤ) := (per 0 (Nat.zero_le _)).1
  have lD' : l ∣ D := by exact_mod_cast lD
  have lr : (l : ℤ) ∣ (l : ℤ) := dvd_rfl
  intro i b ib ne
  set i1 := i₀ + i with hi1
  have ls : (l : ℤ) ∣ ((n + l * i1 : ℕ) : ℤ) - a := by
    have h1 : l ∣ n + l * i1 := Nat.dvd_add ln (dvd_mul_right _ _)
    exact dvd_sub (by exact_mod_cast h1) (by exact_mod_cast la)
  refine ⟨ls, fun ρ reg => ?_⟩
  have G0 : NeZero (D / l) := ⟨(Nat.div_pos (Nat.le_of_dvd D0 lD') l0).ne'⟩
  -- shifting by a multiple of `l` keeps the class
  have regs : ∀ (w : ℕ) (x : ℕ), RegularClass r l w lp ρ →
      RegularClass r l w lp (ρ + ((l * x : ℕ) : ZMod p)) := fun w x h => by
    have : ZMod.castHom lp (ZMod l) (ρ + ((l * x : ℕ) : ZMod p))
        = ZMod.castHom lp (ZMod l) ρ := by
      rw [map_add, map_natCast, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
    unfold RegularClass at h ⊢
    rwa [this]
  have regv : ∀ c, RegularClass r l (v + l * c) lp ρ := fun c => by
    have : ((v + l * c : ℕ) : ZMod l) = ((v + l * b : ℕ) : ZMod l) := by
      simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    unfold RegularClass at reg ⊢
    rwa [this]
  set F : ℕ → ZMod (D / l) → HField :=
    fun c y => list X m r p (v + l * c) (ρ + ((l * y.val : ℕ) : ZMod p)) with hF
  set shift : ℕ → ZMod (D / l) :=
    fun i' => ((((n + l * (i₀ + i') : ℕ) : ℤ) - a) / l : ℤ) with hshift
  set coef : ℕ → HField := fun i' => Guard.layer Y n (l * (i₀ + i')) a with hcoef
  have DL : ((D / l : ℕ) : ℤ) * l = D := by exact_mod_cast Nat.div_mul_cancel lD'
  have eq : ∀ N' ≤ T, ∃ β : HField, ∀ y, ∑ e ∈ antidiagonal N',
      coef e.1 * (F e.2 (y + shift e.1) - F e.2 y) = β := by
    intro N' N'T
    refine ⟨0, fun y => ?_⟩
    set w := v + l * (i₀ + N') with hw
    have wq : w < q := by
      have : l * (i₀ + N') ≤ l * (i₀ + T) := Nat.mul_le_mul_left _ (by omega)
      omega
    -- a representative of the class in the window
    set lo := max r (a - n) with hlo
    have lor : r ≤ lo := le_max_left _ _
    have loa : a - n ≤ lo := le_max_right _ _
    set z : ℤ := (ρ.val : ℤ) + (l * y.val : ℕ) with hz
    set j : ℕ := lo + ((z - lo) % (D : ℤ)).toNat with hj
    have m0 := Int.emod_nonneg (z - lo) (by omega : (D : ℤ) ≠ 0)
    have m1 := Int.emod_lt_of_pos (z - lo) (by omega : (0 : ℤ) < D)
    have jz : (D : ℤ) ∣ (j : ℤ) - z := by
      have : (j : ℤ) - z = -((D : ℤ) * ((z - lo) / D)) := by
        rw [hj, Nat.cast_add, Int.toNat_of_nonneg m0, Int.emod_def]
        ring
      rw [this]
      exact dvd_neg.2 (dvd_mul_right _ _)
    -- values at positions congruent to the class modulo `D`
    have read : ∀ c ≤ T, ∀ (J x : ℕ), r ≤ J → J + (v + l * c) ≤ m + r →
        (D : ℤ) ∣ (J : ℤ) - (ρ.val + (l * x : ℕ)) →
        X (m + r - J) (J + (v + l * c)) = list X m r p (v + l * c)
          (ρ + ((l * x : ℕ) : ZMod p)) := by
      intro c cT J x rJ fitJ dJ
      have cq : v + l * c < q := by
        have : l * c ≤ l * (i₀ + T) := Nat.mul_le_mul_left _ (by omega)
        omega
      obtain ⟨k, hk⟩ := dJ
      have mem : (k * D : ℤ) ∈ periods X m r p l (v + l * c) lp := by
        have := AddSubgroup.zsmul_mem _ (per c cT) k
        rwa [smul_eq_mul] at this
      have cls : (J : ZMod p) = (ρ + ((l * x : ℕ) : ZMod p)) + ((k * D : ℤ) : ZMod p) := by
        have e : (J : ℤ) = (ρ.val : ℤ) + (l * x : ℕ) + k * D := by
          rw [mul_comm k]
          omega
        have := congrArg (fun u : ℤ => (u : ZMod p)) e
        simpa only [Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val] using this
      have rc := regs (v + l * c) x (regv c)
      have rJc : Regular r l (v + l * c) J := by
        rw [regular_iff lp, cls]
        have : ZMod.castHom lp (ZMod l) ((ρ + ((l * x : ℕ) : ZMod p)) + ((k * D : ℤ) : ZMod p))
            = ZMod.castHom lp (ZMod l) (ρ + ((l * x : ℕ) : ZMod p)) := by
          rw [map_add, map_intCast, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 mem.1, add_zero]
        unfold RegularClass at rc ⊢
        rwa [this]
      rw [N.value cq J rJ fitJ rJc, cls]
      exact mem.2 _ rc
    have jlo : lo ≤ j := by omega
    have jhi : j < lo + D := by omega
    have dj : (D : ℤ) ∣ (j : ℤ) - (ρ.val + (l * y.val : ℕ)) := jz
    have regj : Regular r l w j := by
      rw [regular_iff lp]
      have cls : ZMod.castHom lp (ZMod l) (j : ZMod p) = ZMod.castHom lp (ZMod l) ρ := by
        have h1 : (l : ℤ) ∣ (j : ℤ) - (ρ.val : ℤ) := by
          have h2 := dvd_add (lD.trans dj)
            (show (l : ℤ) ∣ ((l * y.val : ℕ) : ℤ) by exact_mod_cast dvd_mul_right _ _)
          rwa [show (j : ℤ) - (ρ.val + (l * y.val : ℕ)) + (l * y.val : ℕ)
            = (j : ℤ) - ρ.val by ring] at h2
        have h3 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 h1
        rw [Int.cast_sub, sub_eq_zero, Int.cast_natCast, Int.cast_natCast] at h3
        rw [map_natCast, h3, ← map_natCast (ZMod.castHom lp (ZMod l)), ZMod.natCast_zmod_val]
      have := regv (i₀ + N')
      unfold RegularClass at this ⊢
      rwa [cls]
    have full := N.shift_eq_zero (a := a) (j := j) (w := w) wq la am (by omega) (by omega)
      (by omega) (by omega) regj
    -- only the costs on `l ℤ` carry a layer
    have image : ∑ i' ∈ range (i₀ + N' + 1), Guard.layer Y n (l * i') a
        * (X (m + r - j) (j + (w - l * i'))
          - X (m + r - (j + n + l * i' - a)) (j + n + w - a)) = 0 := by
      rw [← full]
      have inj : Set.InjOn (fun i' => l * i') (range (i₀ + N' + 1) : Set ℕ) :=
        fun x _ y _ h => Nat.eq_of_mul_eq_mul_left l0 h
      rw [← sum_image (f := fun s => Guard.layer Y n s a * (X (m + r - j) (j + (w - s))
        - X (m + r - (j + n + s - a)) (j + n + w - a))) inj]
      refine sum_subset (fun s hs => ?_) (fun s hs hn => ?_)
      · obtain ⟨i', hi', rfl⟩ := mem_image.1 hs
        rw [mem_range] at hi' ⊢
        have : l * i' ≤ l * (i₀ + N') := Nat.mul_le_mul_left _ (by omega)
        omega
      rw [mem_range] at hs
      by_cases ne' : Guard.layer Y n s a = 0
      · rw [ne', zero_mul]
      obtain ⟨⟨i', rfl⟩, -⟩ := N.cost la (show s < q by omega) ne'
      refine absurd (mem_image.2 ⟨i', mem_range.2 ?_, rfl⟩) hn
      by_contra h
      have : l * (i₀ + N' + 1) ≤ l * i' := Nat.mul_le_mul_left _ (by omega)
      rw [mul_add, mul_one] at this
      omega
    rw [show i₀ + N' + 1 = i₀ + (N' + 1) by ring, sum_range_add] at image
    have low : ∑ i' ∈ range i₀, Guard.layer Y n (l * i') a
        * (X (m + r - j) (j + (w - l * i'))
          - X (m + r - (j + n + l * i' - a)) (j + n + w - a)) = 0 := by
      refine sum_eq_zero fun i' hi' => ?_
      rw [mem_range] at hi'
      by_cases ne' : Guard.layer Y n (l * i') a = 0
      · rw [ne', zero_mul]
      have le : l * i' ≤ l * (i₀ + N') := Nat.mul_le_mul_left _ (by omega)
      have an : a ≤ n + l * i' := by
        by_contra h
        exact ne' (ite_eq_right h)
      have e : w - l * i' = v + l * (i₀ + N' - i') := by
        rw [Nat.mul_sub]
        omega
      have mem := lower i' hi' (i₀ + N' - i') (by omega) ne'
      have rj : Regular r l (v + l * (i₀ + N' - i')) j := by
        have : ((v + l * (i₀ + N' - i') : ℕ) : ZMod l) = (w : ZMod l) := by
          rw [hw]
          simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul]
        rw [regular_iff lp] at regj ⊢
        unfold RegularClass at regj ⊢
        rwa [this]
      have wq' : v + l * (i₀ + N' - i') < q := by
        have : l * (i₀ + N' - i') ≤ l * (i₀ + N') := Nat.mul_le_mul_left _ (by omega)
        omega
      have v1 := N.value wq' j (by omega) (by omega) rj
      have regJ : Regular r l (v + l * (i₀ + N' - i')) (j + n + l * i' - a) := by
        have d : (l : ℤ) ∣ ((j + n + l * i' - a : ℕ) : ℤ) - j := by
          have h1 : (l : ℤ) ∣ ((n + l * i' : ℕ) : ℤ) - a := mem.1
          rwa [show ((j + n + l * i' - a : ℕ) : ℤ) - j = ((n + l * i' : ℕ) : ℤ) - a by omega]
        refine regular_add rj d ?_
        rwa [show ((j + n + l * i' - a + (v + l * (i₀ + N' - i')) : ℕ) : ℤ)
          - ((j + (v + l * (i₀ + N' - i')) : ℕ) : ℤ)
          = ((j + n + l * i' - a : ℕ) : ℤ) - j by omega]
      have v2 := N.value wq' (j + n + l * i' - a) (by omega) (by omega) regJ
      have cls : ((j + n + l * i' - a : ℕ) : ZMod p)
          = (j : ZMod p) + ((((n + l * i' : ℕ) : ℤ) - a : ℤ) : ZMod p) := by
        have e' : ((j + n + l * i' - a : ℕ) : ℤ)
            = (j : ℤ) + (((n + l * i' : ℕ) : ℤ) - a) := by omega
        have := congrArg (fun u : ℤ => (u : ZMod p)) e'
        simpa only [Int.cast_add, Int.cast_natCast] using this
      have rc := (regular_iff lp).1 rj
      have shifted : X (m + r - (j + n + l * i' - a)) (j + n + w - a)
          = X (m + r - j) (j + (w - l * i')) := by
        rw [show j + n + w - a = j + n + l * i' - a + (v + l * (i₀ + N' - i')) by omega, v2, e,
          v1, cls]
        exact mem.2 _ rc
      rw [shifted, sub_self, mul_zero]
    rw [low, zero_add] at image
    rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← neg_zero, ← image, ← sum_neg_distrib]
    refine sum_congr rfl fun i' hi' => ?_
    rw [mem_range] at hi'
    simp only [hcoef]
    by_cases ne' : Guard.layer Y n (l * (i₀ + i')) a = 0
    · rw [ne', zero_mul, zero_mul, neg_zero]
    have le : l * (i₀ + i') ≤ l * (i₀ + N') := Nat.mul_le_mul_left _ (by omega)
    have an : a ≤ n + l * (i₀ + i') := by
      by_contra h
      exact ne' (ite_eq_right h)
    have cT : N' - i' ≤ T := by omega
    have e : w - l * (i₀ + i') = v + l * (N' - i') := by
      have : l * (N' - i') + l * (i₀ + i') = l * (i₀ + N') := by
        rw [← mul_add]
        congr 1
        omega
      omega
    have e2 : j + n + w - a = j + n + l * (i₀ + i') - a + (v + l * (N' - i')) := by omega
    have r1 := read (N' - i') cT j y.val (by omega) (by omega) dj
    have r2 := read (N' - i') cT (j + n + l * (i₀ + i') - a) (y + shift i').val (by omega)
      (by omega) (by
        have dv : (l : ℤ) ∣ ((n + l * (i₀ + i') : ℕ) : ℤ) - a := by
          have h1 : l ∣ n + l * (i₀ + i') := Nat.dvd_add ln (dvd_mul_right _ _)
          exact dvd_sub (by exact_mod_cast h1) (by exact_mod_cast la)
        have cyc : ((D / l : ℕ) : ℤ) ∣ ((y + shift i').val : ℤ) - y.val
            - (((n + l * (i₀ + i') : ℕ) : ℤ) - a) / l := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          simp only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, hshift]
          ring
        have h1 := mul_dvd_mul_right cyc (l : ℤ)
        rw [DL, sub_mul, Int.ediv_mul_cancel dv, sub_mul] at h1
        have h2 := dvd_sub dj h1
        rwa [show (j : ℤ) - (ρ.val + (l * y.val : ℕ))
            - (((y + shift i').val : ℤ) * l - (y.val : ℤ) * l
              - (((n + l * (i₀ + i') : ℕ) : ℤ) - a))
          = ((j + n + l * (i₀ + i') - a : ℕ) : ℤ)
            - (ρ.val + (l * (y + shift i').val : ℕ)) by
          rw [show ((j + n + l * (i₀ + i') - a : ℕ) : ℤ)
            = (j : ℤ) + (((n + l * (i₀ + i') : ℕ) : ℤ) - a) by omega]
          push_cast
          ring] at h2)
    simp only [hF]
    rw [← r1, ← r2, ← e2, ← e]
    ring
  have key := mul_diff_eq_zero coef shift F T eq (a := i) (b := b) ib 0
  have val := (mul_eq_zero.1 key).resolve_left ne
  rw [sub_eq_zero] at val
  simp only [hF, zero_add, ZMod.val_zero, mul_zero, Nat.cast_zero, add_zero] at val
  -- the representative of the shift acts as the shift
  have cyc : ((D / l : ℕ) : ℤ) ∣ ((shift i).val : ℤ) - (((n + l * i1 : ℕ) : ℤ) - a) / l := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, hshift, hi1]
    ring
  have h1 := mul_dvd_mul_right cyc (l : ℤ)
  rw [DL, sub_mul, Int.ediv_mul_cancel ls] at h1
  obtain ⟨k, hk⟩ := h1
  have mem : (k * D : ℤ) ∈ periods X m r p l (v + l * b) lp := by
    have := AddSubgroup.zsmul_mem _ (per b (by omega)) k
    rwa [smul_eq_mul] at this
  have rb : RegularClass r l (v + l * b) lp (ρ + (((((n + l * i1 : ℕ) : ℤ) - a : ℤ)) : ZMod p))
    := by
    have : ZMod.castHom lp (ZMod l) (ρ + (((((n + l * i1 : ℕ) : ℤ) - a : ℤ)) : ZMod p))
        = ZMod.castHom lp (ZMod l) ρ := by
      rw [map_add, map_intCast, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 ls, add_zero]
    have h := regv b
    unfold RegularClass at h ⊢
    rwa [this]
  have e : (ρ + ((l * (shift i).val : ℕ) : ZMod p))
      = ρ + (((((n + l * i1 : ℕ) : ℤ) - a : ℤ)) : ZMod p) + ((k * D : ℤ) : ZMod p) := by
    have h2 : ((l * (shift i).val : ℕ) : ℤ) = ((n + l * i1 : ℕ) : ℤ) - a + k * D := by
      rw [Nat.cast_mul, mul_comm k, mul_comm (l : ℤ)]
      omega
    have := congrArg (fun u : ℤ => (u : ZMod p)) h2
    rw [add_assoc, ← Int.cast_add, ← this, Int.cast_natCast]
  rw [e, mem.2 _ rb] at val
  exact val

/-- **The period `q`** of every layer below `q`. -/
theorem q_mem (N : Negative X Y m n p q l r t M) {w : ℕ} (wq : w < q) :
    (q : ℤ) ∈ periods X m r p l w N.gcd.dvd_p := by
  obtain ⟨l0, q0, p0, lt, ln⟩ := N.pos
  have three := N.guard.three
  have nm := N.guard.nm
  have qp := Nat.le_of_dvd p0 N.qp
  have tn := N.tn
  refine (AddSubgroup.closure_le _).2 ?_ N.gen
  rintro x (rfl | ⟨j, jp, ne, rfl⟩)
  · exact N.p_mem w
  have jn : j ≤ n := by omega
  have lj : l ∣ j := by
    have := (N.gcd.grid 0 q0 (n - j) j (by omega) ne).2
    exact this
  have lay : Guard.layer Y n 0 (n - j) = Y (n - j) j := by
    rw [Guard.layer, ite_eq_left (by omega), show n + 0 - (n - j) = j by omega]
  have wl : w % l + l * (w / l) = w := Nat.mod_add_div w l
  set T := (q - 1 - w % l) / l with hT
  have wT : w / l ≤ T := by
    rw [hT, Nat.le_div_iff_mul_le l0, mul_comm]
    omega
  have vT : w % l + l * (0 + T) < q := by
    have : (q - 1 - w % l) / l * l ≤ q - 1 - w % l := Nat.div_mul_le_self _ _
    rw [zero_add, hT, mul_comm l]
    omega
  have key := N.shift_of_periodic (v := w % l) (a := n - j) (D := p) (i₀ := 0) (T := T)
    (Nat.mod_lt _ l0) (Nat.dvd_sub ln lj) (by omega) vT p0 (by
      rw [show n - j - n = 0 by omega, Nat.max_zero]
      omega)
    (by
      rw [show n - j - n = 0 by omega, Nat.max_zero]
      omega)
    (fun c _ => N.p_mem _) (fun i hi => by omega) 0 (w / l) (by omega) (by
      rw [add_zero, mul_zero, lay]
      exact ne)
  rw [wl, add_zero, mul_zero, add_zero,
    show (n : ℤ) - ((n - j : ℕ) : ℤ) = (j : ℤ) by omega] at key
  exact key

/-- **The period `l`** of the proper output profiles `v < l` (`subsec:negative-ages`). -/
theorem l_mem (N : Negative X Y m n p q l r t M) {v : ℕ} (vl : v < l) :
    (l : ℤ) ∈ periods X m r p l v N.gcd.dvd_p := by
  obtain ⟨l0, q0, p0, lt, ln⟩ := N.pos
  have three := N.guard.three
  have nm := N.guard.nm
  have qp := Nat.le_of_dvd p0 N.qp
  have tn := N.tn
  have qt := N.qt
  have qH := N.qH
  have lq := N.gcd.dvd_q
  set C := (q - 1 - v) / l with hC
  have lq' : l ≤ q := Nat.le_of_dvd q0 lq
  have bound : ∀ i, i ≤ C → v + l * i < q := fun i hi => by
    have h1 : (q - 1 - v) / l * l ≤ q - 1 - v := Nat.div_mul_le_self _ _
    have h2 : l * i ≤ l * C := Nat.mul_le_mul_left _ hi
    rw [hC, mul_comm l ((q - 1 - v) / l)] at h2
    omega
  -- a first index at least `q`
  have big : ∀ a, q ≤ a → a ≤ m → l ∣ a → ∀ i c, i + c ≤ C → Guard.layer Y n (l * i) a ≠ 0 →
      ((n + l * i : ℕ) : ℤ) - a ∈ periods X m r p l (v + l * c) N.gcd.dvd_p := by
    intro a qa am la i c ic ne
    have key := N.shift_of_periodic (v := v) (a := a) (D := q) (i₀ := 0) (T := C) vl la am
      (by rw [zero_add]; exact bound C le_rfl) q0
      (by
        rcases le_or_gt (a - n) r with h | h
        · rw [max_eq_left h]
          omega
        · rw [max_eq_right h.le]
          omega)
      (by
        have : a - n ≤ m - n := by omega
        omega)
      (fun c' hc' => N.q_mem (bound c' hc')) (fun i' hi' => by omega) i c ic (by rwa [zero_add])
    rwa [zero_add] at key
  -- every first index
  have every : ∀ a, a ≤ m → l ∣ a → ∀ i c, i + c ≤ C → Guard.layer Y n (l * i) a ≠ 0 →
      ((n + l * i : ℕ) : ℤ) - a ∈ periods X m r p l (v + l * c) N.gcd.dvd_p := by
    intro a am la
    rcases le_or_gt q a with qa | qa
    · exact big a qa am la
    intro i
    induction i using Nat.strong_induction_on with
    | _ i IH =>
    intro c ic ne
    have an : a ≤ n := by omega
    have lay : Guard.layer Y n (l * i) a = Y a (n + l * i - a) := by
      rw [Guard.layer, ite_eq_left (by omega)]
    have a0 : 0 < a := by
      refine Nat.pos_of_ne_zero fun h => ne ?_
      rw [lay, h]
      exact N.guard.rows 0 one_pos _
    have liq : l * i < q := by
      have := bound i (by omega)
      omega
    set J := n + l * i - a with hJ
    have Jq : q ≤ J := by omega
    have Jm : J ≤ m := by omega
    have lJ : l ∣ J := Nat.dvd_sub (Nat.dvd_add ln (dvd_mul_right _ _)) la
    have layJ : Guard.layer Y n (l * i) J ≠ 0 := by
      rw [Guard.layer, ite_eq_left (by omega), show n + l * i - J = a by omega,
        N.guard.skY]
      rw [lay] at ne
      exact neg_ne_zero.2 ne
    set D := Nat.gcd q a with hD
    have D0 : 0 < D := Nat.gcd_pos_of_pos_left _ q0
    have Da : D ≤ a := Nat.le_of_dvd a0 (Nat.gcd_dvd_right _ _)
    have per : ∀ c' ≤ C - i, (D : ℤ) ∈ periods X m r p l (v + l * c') N.gcd.dvd_p := by
      intro c' hc'
      have h1 := big J Jq Jm lJ i c' (by omega) layJ
      rw [show ((n + l * i : ℕ) : ℤ) - (J : ℤ) = (a : ℤ) by omega] at h1
      have h2 := N.q_mem (w := v + l * c') (bound c' (by omega))
      have bez : (D : ℤ) = q * Nat.gcdA q a + a * Nat.gcdB q a := Nat.gcd_eq_gcd_ab q a
      rw [bez, mul_comm (q : ℤ), mul_comm (a : ℤ), ← smul_eq_mul, ← smul_eq_mul]
      exact add_mem (AddSubgroup.zsmul_mem _ h2 _) (AddSubgroup.zsmul_mem _ h1 _)
    have key := N.shift_of_periodic (v := v) (a := a) (D := D) (i₀ := i) (T := C - i) vl la am
      (by rw [show i + (C - i) = C by omega]; exact bound C le_rfl) D0
      (by
        rw [show a - n = 0 by omega, Nat.max_zero]
        omega)
      (by
        rw [show a - n = 0 by omega, Nat.max_zero]
        omega)
      per (fun i' hi' c' hc' ne' => IH i' hi' c' (by omega) ne') 0 c (by omega)
      (by rwa [add_zero])
    rwa [add_zero] at key
  -- the subgroup of periods carries the modulus of `eq:negative-gcd`
  set T := periods X m r p l v N.gcd.dvd_p with hT
  obtain ⟨g, hg⟩ := Int.subgroup_cyclic T
  rw [← AddSubgroup.zmultiples_eq_closure, ← Int.zmultiples_natAbs] at hg
  have inT : ∀ x : ℕ, (x : ℤ) ∈ T → g.natAbs ∣ x := fun x hx => by
    rw [hg, Int.mem_zmultiples_iff] at hx
    exact_mod_cast hx
  have qT : (q : ℤ) ∈ T := N.q_mem (by omega)
  have index : ∀ s < q, ∀ I J, I + J = n + s → Y I J ≠ 0 → (J : ℤ) ∈ T := by
    intro s sq I J IJ ne
    have gr := N.gcd.grid s sq I J IJ ne
    have ls : l ∣ s := by
      have h1 : l ∣ I + J := Nat.dvd_add gr.1 gr.2
      rw [IJ] at h1
      exact (Nat.dvd_add_right ln).1 h1
    obtain ⟨i, rfl⟩ := ls
    have iC : i ≤ C := by
      rw [hC, Nat.le_div_iff_mul_le l0, mul_comm]
      have : l ∣ q - l * i := Nat.dvd_sub lq (dvd_mul_right _ _)
      have := Nat.le_of_dvd (by omega) this
      omega
    have Im : I ≤ m := by omega
    have h := every I Im gr.1 i 0 (by omega) (by
      rw [Guard.layer, ite_eq_left (by omega), show n + l * i - I = J by omega]
      exact ne)
    rw [mul_zero, add_zero, show ((n + l * i : ℕ) : ℤ) - (I : ℤ) = (J : ℤ) by omega] at h
    exact h
  have G' : NegativeGcd Y n p q g.natAbs :=
    { dvd_q := inT q qT
      dvd_p := inT p (N.p_mem v)
      dvd_n := (inT q qT).trans N.qn
      grid := fun s sq I J IJ ne => by
        refine ⟨inT I (index s sq J I (by omega) ?_), inT J (index s sq I J IJ ne)⟩
        rw [N.guard.skY]
        exact neg_ne_zero.2 ne }
  have gl := N.greatest _ G'
  rw [hg, Int.mem_zmultiples_iff]
  exact_mod_cast gl

end Negative

/-! ## On an entry of `sec:consequences` -/

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification
  SkewExistenceAyb.Layers

private theorem changed_snd_diag {F B : Diagram} {N m n Q t D q₀ : ℕ} {h : Coequal F B N}
    (data : Entry h m n Q t D q₀) {X' Y' : ℕ → ℕ → HField}
    (ch : Changed (ent h.xM) (ent h.turn.xM) X' Y') :
    ∀ i j, i + j = n → Y' i j = ent h.turn.xM i j := by
  induction ch with
  | refl => exact fun _ _ _ => rfl
  | step θ r hr c ih =>
    intro i j e
    have h0 := constantCoeff_shift θ r
    have h1 := coeff_one_shift θ hr
    rw [substXY_diag h0 h1 (changed_keeps (v := 0) data c (fun i hi => by omega)).2.2.2.2.2.1 e]
    exact ih i j e

/-- **The data of `subsec:negative-ages` on an entry** with `n < m`: further common changes of
variable above the cost `r` make the two lifts agree (`eq:same-lifts`), and the arrays satisfy
`Negative` at the modulus `l` of `eq:negative-gcd`. -/
theorem exists_negative {F B : Diagram} {N m n Q t D q₀ p l₀ r k : ℕ} {W : ℤ → HField}
    {h : Coequal F B N} (data : Entry h m n Q t D q₀) (nm : n < m)
    (LD : LeadingData h m n p l₀ W) (pQ : p ∣ Q) (room : 2 * Q + p ≤ m) (tl : t < l₀)
    (q0l : q₀ ∣ l₀) {X' Y' : ℕ → ℕ → HField} (ch : Changed (ent h.xM) (ent h.turn.xM) X' Y')
    {f : ℤ → HField} (per : Periodic f k) (kq : k ∣ q₀) (rt : r + t < p) (mr : m + r ≤ N)
    (lower : ∀ i ≤ N, ∀ j ≤ N, m < i + j → i + j < m + r → X' i j = 0)
    (slice : ∀ u w : ℕ, 0 < u → u < m + r → u + w = m + r → X' u w = f (-u)) :
    ∃ (X'' Y'' : ℕ → ℕ → HField) (l : ℕ), Changed (ent h.xM) (ent h.turn.xM) X'' Y'' ∧
      (∀ i j, i + j ≤ m + r → X'' i j = X' i j) ∧ (∀ i j, i + j ≤ n + r → Y'' i j = Y' i j) ∧
      Negative X'' Y'' m n p q₀ l r t N := by
  obtain ⟨X'', Y'', c, eX, eY, same⟩ :=
    exists_same_lifts data nm LD pQ room tl q0l ch per kq rt mr lower slice
  obtain ⟨qH, qn, qt, bound⟩ := higherData_bounds data nm LD tl q0l
  have p0 := LD.p_pos
  have l00 := LD.l_pos
  have l0p : l₀ ≤ p := Nat.le_of_dvd p0 LD.l_dvd
  have Q0 : 0 < Q := lt_of_le_of_lt (Nat.zero_le _) data.order
  have pleQ : p ≤ Q := Nat.le_of_dvd Q0 pQ
  have t0 : 0 < t := by
    refine Nat.pos_of_ne_zero fun z => data.activeY ?_
    rw [z]
    unfold ent
    split_ifs
    exacts [h.turn.xM_zero_row _, rfl]
  have q00 : 0 < q₀ := Nat.pos_of_dvd_of_pos q0l l00
  have nN := data.nN
  have pm : p * 3 ≤ m := by omega
  have Ht : m - n + t < p := by omega
  have G := guard_of_changed (v := 1) data nm LD pQ room c one_pos (fun i hi j _ => by
    obtain rfl : i = 0 := by omega
    unfold ent
    split_ifs
    exacts [h.turn.xM_zero_row _, rfl]) (by omega)
  obtain ⟨l, L, greatest⟩ := exists_negativeGcd Y'' n p q₀ qn
  have keep := changed_keeps (v := 0) data c (fun i hi => by omega)
  have dY := changed_snd_diag data c
  have tn : t ≤ n := by omega
  have lead : Y'' (n - t) t ≠ 0 := by
    rw [dY _ _ (by omega), h.turn.ent_skew]
    exact neg_ne_zero.2 data.activeY
  have val : ∀ j : ℕ, j ≤ n → intList (diagList (ent h.turn.xM) n) j
      = ent h.turn.xM j (n - j) := fun j jn => by
    rw [intList, ite_eq_left (Int.natCast_nonneg j), Int.toNat_natCast, diagList, ite_eq_left jn]
  have offval : ∀ j : ℕ, 0 < j → j < n → ¬p ∣ j →
      intList (diagList (ent h.turn.xM) n) j = W j := by
    intro j j0 jn pj
    by_cases pn : p ∣ n
    · exact (LD.grid pn).2 j (by omega) (by omega) (by exact_mod_cast pj)
    · exact LD.free pn j (by omega) (by omega)
  have gen : (q₀ : ℤ) ∈ AddSubgroup.closure
      (insert (p : ℤ) {x : ℤ | ∃ j : ℕ, j < p ∧ Y'' (n - j) j ≠ 0 ∧ (j : ℤ) = x}) := by
    set T := AddSubgroup.closure
      (insert (p : ℤ) {x : ℤ | ∃ j : ℕ, j < p ∧ Y'' (n - j) j ≠ 0 ∧ (j : ℤ) = x}) with hT
    have pT : (p : ℤ) ∈ T := AddSubgroup.subset_closure (Set.mem_insert _ _)
    have pmul : ∀ z : ℤ, (p : ℤ) ∣ z → z ∈ T := fun z ⟨w, hw⟩ => by
      rw [hw, mul_comm, ← smul_eq_mul]
      exact AddSubgroup.zsmul_mem _ pT _
    have le : AddSubgroup.closure (support (intList (diagList (ent h.turn.xM) n))) ≤ T := by
      rw [AddSubgroup.closure_le]
      intro x hx
      rw [mem_support] at hx
      obtain ⟨j, rfl⟩ : ∃ j : ℕ, (j : ℤ) = x := by
        refine ⟨x.toNat, Int.toNat_of_nonneg (not_lt.1 fun c' => hx ?_)⟩
        exact ite_eq_right (by omega)
      have jn : j ≤ n := by
        by_contra c'
        rw [intList, ite_eq_left (Int.natCast_nonneg j), Int.toNat_natCast, diagList,
          ite_eq_right c'] at hx
        exact hx rfl
      by_cases pj : p ∣ j
      · exact pmul _ (by exact_mod_cast pj)
      have j0 : 0 < j := Nat.pos_of_ne_zero fun z => pj (z ▸ dvd_zero _)
      have jn' : j < n := by
        refine lt_of_le_of_ne jn fun e => hx ?_
        rw [val j jn, e, Nat.sub_self]
        unfold ent
        split_ifs
        exacts [h.turn.xM_zero_col _, rfl]
      set j' := j % p with hj'
      have j'p : j' < p := Nat.mod_lt _ p0
      have pj' : ¬p ∣ j' := fun d => pj ((Nat.dvd_mod_iff dvd_rfl).1 d)
      have j'0 : 0 < j' := Nat.pos_of_ne_zero fun z => pj' (z ▸ dvd_zero _)
      have split : (j : ℤ) = j' + ((p * (j / p) : ℕ) : ℤ) := by
        exact_mod_cast (Nat.mod_add_div j p).symm
      have wv : W j = W j' := by
        have := LD.periodic.int_mul (j / p : ℕ) (j' : ℤ)
        rw [← this]
        congr 1
        rw [split]
        push_cast
        ring
      have ne : ent h.turn.xM j' (n - j') ≠ 0 := by
        rw [← val j' (by omega), offval j' j'0 (by omega) pj', ← wv, ← offval j j0 jn' pj]
        exact hx
      have mem : (j' : ℤ) ∈ T := by
        refine AddSubgroup.subset_closure (Set.mem_insert_of_mem _ ⟨j', j'p, ?_, rfl⟩)
        rw [dY _ _ (by omega), h.turn.ent_skew]
        exact neg_ne_zero.2 ne
      change (j : ℤ) ∈ T
      rw [split]
      exact add_mem mem (pmul _ (by exact_mod_cast dvd_mul_right p _))
    exact le (data.gcdY ▸ AddSubgroup.mem_zmultiples (q₀ : ℤ))
  have N' : Negative X'' Y'' m n p q₀ l r t N :=
    { guard := G
      gcd := L
      greatest := greatest
      pol := keep.2.2.2.1
      mM := mr
      lower := fun i j a b => by
        rw [eX i j (by omega)]
        exact lower i (by omega) j (by omega) a b
      qH := Nat.le_of_dvd (by omega) qH
      qn := qn
      qp := q0l.trans LD.l_dvd
      qt := qt
      lead := lead
      room := by omega
      tn := by omega
      same := fun s sq => by
        rw [Guard.layer, Guard.layer, ite_eq_left (by omega), ite_eq_left (by omega),
          show n + s - (n - t) = t + s by omega,
          show n + s - (n - t - p) = t + p + s by omega]
        exact same s sq
      gen := gen }
  exact ⟨X'', Y'', l, c, eX, eY, N'⟩

/-- **The `l`-period of the proper output profiles** (`subsec:negative-ages`), at `n < m`: after
further common changes of variable above the cost `r`, for every `v < l` the values
`X''_{m+r-j,j+v}` at the regular positions of the window depend only on `j` modulo `l`, where `l`
is the modulus of `eq:negative-gcd`. -/
theorem exists_negative_periods {F B : Diagram} {N m n Q t D q₀ p l₀ r k : ℕ} {W : ℤ → HField}
    {h : Coequal F B N} (data : Entry h m n Q t D q₀) (nm : n < m)
    (LD : LeadingData h m n p l₀ W) (pQ : p ∣ Q) (room : 2 * Q + p ≤ m) (tl : t < l₀)
    (q0l : q₀ ∣ l₀) {X' Y' : ℕ → ℕ → HField} (ch : Changed (ent h.xM) (ent h.turn.xM) X' Y')
    {f : ℤ → HField} (per : Periodic f k) (kq : k ∣ q₀) (rt : r + t < p) (mr : m + r ≤ N)
    (lower : ∀ i ≤ N, ∀ j ≤ N, m < i + j → i + j < m + r → X' i j = 0)
    (slice : ∀ u w : ℕ, 0 < u → u < m + r → u + w = m + r → X' u w = f (-u)) :
    ∃ (X'' Y'' : ℕ → ℕ → HField) (l : ℕ), Changed (ent h.xM) (ent h.turn.xM) X'' Y'' ∧
      (∀ i j, i + j ≤ m + r → X'' i j = X' i j) ∧ (∀ i j, i + j ≤ n + r → Y'' i j = Y' i j) ∧
      NegativeGcd Y'' n p q₀ l ∧ (∀ k', NegativeGcd Y'' n p q₀ k' → k' ∣ l) ∧
      ∀ v < l, ∀ J J' : ℕ, r ≤ J → J + v ≤ m + r → r ≤ J' → J' + v ≤ m + r →
        (l : ℤ) ∣ (J' : ℤ) - J → ¬(l : ℤ) ∣ (J : ℤ) - r → ¬l ∣ J + v →
        X'' (m + r - J') (J' + v) = X'' (m + r - J) (J + v) := by
  obtain ⟨X'', Y'', l, c, eX, eY, N'⟩ :=
    exists_negative data nm LD pQ room tl q0l ch per kq rt mr lower slice
  have q00 : 0 < q₀ := Nat.pos_of_dvd_of_pos q0l LD.l_pos
  have L := N'.gcd
  refine ⟨X'', Y'', l, c, eX, eY, L, N'.greatest, fun v vl J J' rJ fit rJ' fit' dv h1 h2 => ?_⟩
  have vq : v < q₀ := lt_of_lt_of_le vl (Nat.le_of_dvd q00 L.dvd_q)
  have reg : Negative.Regular r l v J := ⟨h1, h2⟩
  have reg' : Negative.Regular r l v J' := by
    refine ⟨fun d => h1 ?_, fun d => h2 (Int.natCast_dvd_natCast.1 ?_)⟩
    · have := dvd_sub d dv
      rwa [show (J' : ℤ) - r - ((J' : ℤ) - J) = (J : ℤ) - r by ring] at this
    · have := dvd_sub (Int.natCast_dvd_natCast.2 d) dv
      rwa [show ((J' + v : ℕ) : ℤ) - ((J' : ℤ) - J) = ((J + v : ℕ) : ℤ) by push_cast; ring] at this
  rw [N'.value vq J' rJ' fit' reg', N'.value vq J rJ fit reg]
  obtain ⟨z, hz⟩ := dv
  have mem := AddSubgroup.zsmul_mem _ (N'.l_mem vl) z
  rw [smul_eq_mul] at mem
  have e : (J' : ZMod p) = (J : ZMod p) + ((z * l : ℤ) : ZMod p) := by
    have : (J' : ℤ) = (J : ℤ) + z * l := by
      rw [mul_comm z]
      omega
    have := congrArg (fun u : ℤ => (u : ZMod p)) this
    simpa only [Int.cast_add, Int.cast_natCast] using this
  rw [e]
  exact mem.2 _ ((Negative.regular_iff N'.gcd.dvd_p).1 reg)

end SkewExistenceAyb.Induction
