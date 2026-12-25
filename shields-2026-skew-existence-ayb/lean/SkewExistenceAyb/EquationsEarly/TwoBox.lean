/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# The two-box lists and the first small equation

Formalizes `shields-2026-skew-existence-ayb.tex`, `subsec:two-boxes`: `eq:two-box-lists`,
`eq:two-box-term` with the cyclic identity it satisfies, and `eq:small-triple` at the first grade
with a carrier pair off the grid.

The two arrays `X`, `Y` stand for the substituted lists `X'`, `Y'`: skew, with `X` vanishing below
total `m`, `Y` below total `n = m + H`, and satisfying the coefficient identity `eq:polarized` on
the box `[0, N]`, `n ≤ N`.  These are hypotheses here.
-/

namespace SkewExistenceAyb.EquationsEarly

open Finset

variable {R : Type*} [CommRing R]

/-- A list of `eq:two-box-lists`: `x^w_i = X'_{n-i, i-H+w}`, zero on invalid positions. -/
def boxX (X : ℕ → ℕ → R) (n H w : ℕ) (i : ℤ) : R :=
  if 0 ≤ i ∧ i ≤ n ∧ (H : ℤ) ≤ i + w then X ((n : ℤ) - i).toNat (i - H + w).toNat else 0

/-- A list of `eq:two-box-lists`: `y^v_j = Y'_{n-j, j+v}`, zero unless both exponents lie in
`[0, N]`. -/
def boxY (Y : ℕ → ℕ → R) (N n v : ℕ) (j : ℤ) : R :=
  if 0 ≤ j + v ∧ j + v ≤ N ∧ 0 ≤ (n : ℤ) - j ∧ (n : ℤ) - j ≤ N then
    Y ((n : ℤ) - j).toNat (j + v).toNat else 0

/-- The list `y^v` is odd about `n - v`. -/
theorem boxY_skew {Y : ℕ → ℕ → R} (skY : ∀ i j, Y i j = -Y j i) (N n v : ℕ) (j : ℤ) :
    boxY Y N n v ((n : ℤ) - v - j) = -boxY Y N n v j := by
  unfold boxY
  by_cases hc : 0 ≤ j + v ∧ j + v ≤ N ∧ 0 ≤ (n : ℤ) - j ∧ (n : ℤ) - j ≤ N
  · rw [ite_eq_left hc, ite_eq_left (by omega), skY]
    congr 3 <;> omega
  · rw [ite_eq_right hc, ite_eq_right (by omega), neg_zero]

/-- **`eq:two-box-term`.**  For `i + j + k = n + H - r` and `w ≤ r` the two forms of the term
agree. -/
theorem two_box_term (X : ℕ → ℕ → R) {Y : ℕ → ℕ → R} (skY : ∀ i j, Y i j = -Y j i)
    (N n H : ℕ) {r w : ℕ} (hw : w ≤ r) {i j k : ℤ} (h : i + j + k = (n : ℤ) + H - r) :
    boxX X n H w i * (boxY Y N n (r - w) j + boxY Y N n (r - w) k)
      = boxX X n H w i * (boxY Y N n (r - w) j - boxY Y N n (r - w) (j + i - H + w)) := by
  have e : j + i - H + w = (n : ℤ) - (r - w : ℕ) - k := by
    rw [Nat.cast_sub hw]; omega
  rw [e, boxY_skew skY, sub_neg_eq_add]

/-- One cyclic placement of a coefficient of `eq:polarized`. -/
def polTerm (X Y : ℕ → ℕ → R) (a b c : ℕ) : R :=
  ∑ p ∈ range (b + 1), X a p * Y (b - p) c + ∑ p ∈ range (a + 1), X p b * Y c (a - p)

/-- Reindexing a sum over `p ≤ L` by `p = s + w`, `w ≤ r`, when the terms vanish elsewhere. -/
private theorem sum_shift {L r : ℕ} {s : ℤ} (g f : ℕ → R)
    (hlo : ∀ p ≤ L, (p : ℤ) < s → g p = 0)
    (hhi : ∀ p ≤ L, s + r < p → g p = 0)
    (hfg : ∀ w ≤ r, ∀ p : ℕ, (p : ℤ) = s + w → p ≤ L → f w = g p)
    (hf : ∀ w ≤ r, (s + w < 0 ∨ (L : ℤ) < s + w) → f w = 0) :
    ∑ p ∈ range (L + 1), g p = ∑ w ∈ range (r + 1), f w := by
  refine sum_bij_ne_zero (fun p _ _ => ((p : ℤ) - s).toNat) ?_ ?_ ?_ ?_
  · intro p hp hne
    rw [mem_range] at hp ⊢
    have h1 : ¬(p : ℤ) < s := fun c => hne (hlo p (by omega) c)
    have h2 : ¬s + r < p := fun c => hne (hhi p (by omega) c)
    omega
  · intro p hp hne q hq hne' he
    rw [mem_range] at hp hq
    have h1 : ¬(p : ℤ) < s := fun c => hne (hlo p (by omega) c)
    have h2 : ¬(q : ℤ) < s := fun c => hne' (hlo q (by omega) c)
    omega
  · intro w hw hne
    rw [mem_range] at hw
    have h1 : ¬(s + w < 0 ∨ (L : ℤ) < s + w) := fun c => hne (hf w (by omega) c)
    have hp : (((s + w).toNat : ℕ) : ℤ) = s + w := by omega
    have hfg' := hfg w (by omega) _ hp (by omega)
    refine ⟨(s + w).toNat, mem_range.2 (by omega), by rwa [← hfg'], by omega⟩
  · intro p hp hne
    rw [mem_range] at hp
    have h1 : ¬(p : ℤ) < s := fun c => hne (hlo p (by omega) c)
    have h2 : ¬s + r < p := fun c => hne (hhi p (by omega) c)
    exact (hfg _ (by omega) p (by omega) (by omega)).symm

variable {X Y : ℕ → ℕ → R}

/-- A cyclic placement of `eq:polarized` in the two-box lists. -/
private theorem polTerm_lists (skX : ∀ i j, X i j = -X j i) (skY : ∀ i j, Y i j = -Y j i)
    {N m n H r : ℕ} (hn : n = m + H) (hN : n ≤ N)
    (vX : ∀ i j, i + j < m → X i j = 0) (vY : ∀ i j, i + j < n → Y i j = 0)
    {a j k : ℕ} (ha : a ≤ n) (hj : j ≤ n) (hk : k ≤ n) (hsum : a + j + k + r = n + H) :
    polTerm X Y (n - a) (n - j) (n - k)
      = -∑ w ∈ range (r + 1),
          (boxX X n H w a + boxX X n H w j) * boxY Y N n (r - w) k := by
  have h1 : ∑ p ∈ range (n - j + 1), X (n - a) p * Y (n - j - p) (n - k)
      = ∑ w ∈ range (r + 1), -(boxX X n H w a * boxY Y N n (r - w) k) := by
    refine sum_shift (s := (a : ℤ) - H) _ _ (fun p _ hs => ?_) (fun p hp hs => ?_)
      (fun w hw p hp hpL => ?_) (fun w hw hout => ?_)
    · rw [vX _ _ (by omega), zero_mul]
    · rw [vY _ _ (by omega), mul_zero]
    · unfold boxX boxY
      rw [ite_eq_left (by omega), ite_eq_left (by omega), skY (n - j - p), mul_neg, neg_inj]
      congr 2 <;> omega
    · unfold boxX
      rw [ite_eq_right (by omega), zero_mul, neg_zero]
  have h2 : ∑ p ∈ range (n - a + 1), X p (n - j) * Y (n - k) (n - a - p)
      = ∑ w ∈ range (r + 1), -(boxX X n H w j * boxY Y N n (r - w) k) := by
    refine sum_shift (s := (j : ℤ) - H) _ _ (fun p _ hs => ?_) (fun p hp hs => ?_)
      (fun w hw p hp hpL => ?_) (fun w hw hout => ?_)
    · rw [vX _ _ (by omega), zero_mul]
    · rw [vY _ _ (by omega), mul_zero]
    · unfold boxX boxY
      rw [ite_eq_left (by omega), ite_eq_left (by omega), skX p, neg_mul, neg_inj]
      congr 2 <;> omega
    · unfold boxX
      rw [ite_eq_right (by omega), zero_mul, neg_zero]
  rw [polTerm, h1, h2, ← sum_add_distrib, ← sum_neg_distrib]
  exact sum_congr rfl fun w _ => by ring

/-- **The cyclic identity of `eq:two-box-term`.**  For `i + j + k = n + H - r` in `[0, n]` the sum
over `0 ≤ w ≤ r` and the cyclic placements vanishes. -/
theorem two_box_sum (skX : ∀ i j, X i j = -X j i) (skY : ∀ i j, Y i j = -Y j i)
    {N m n H r : ℕ} (hn : n = m + H) (hN : n ≤ N)
    (vX : ∀ i j, i + j < m → X i j = 0) (vY : ∀ i j, i + j < n → Y i j = 0)
    (pol : ∀ a ≤ N, ∀ b ≤ N, ∀ c ≤ N,
      polTerm X Y a b c + polTerm X Y b c a + polTerm X Y c a b = 0)
    {i j k : ℕ} (hi : i ≤ n) (hj : j ≤ n) (hk : k ≤ n) (hsum : i + j + k + r = n + H) :
    ∑ w ∈ range (r + 1),
      (boxX X n H w i * (boxY Y N n (r - w) j + boxY Y N n (r - w) k)
        + boxX X n H w j * (boxY Y N n (r - w) k + boxY Y N n (r - w) i)
        + boxX X n H w k * (boxY Y N n (r - w) i + boxY Y N n (r - w) j)) = 0 := by
  have h := pol (n - i) (by omega) (n - j) (by omega) (n - k) (by omega)
  rw [polTerm_lists skX skY (r := r) hn hN vX vY hi hj hk hsum,
    polTerm_lists skX skY (r := r) hn hN vX vY hj hk hi (by omega),
    polTerm_lists skX skY (r := r) hn hN vX vY hk hi hj (by omega),
    ← neg_add, ← neg_add, neg_eq_zero, ← sum_add_distrib, ← sum_add_distrib] at h
  rw [← h]
  exact sum_congr rfl fun w _ => by ring

/-- Below the first grade with a carrier pair off the grid, a carrier entry vanishes at a private
position, and at every position `i ≤ ρ = H mod L`. -/
theorem boxX_eq_zero_of_lt (zX : ∀ p, X p 0 = 0) {m n H L r w : ℕ} (hn : n = m + H)
    (hL : 0 < L) (hr : r ≤ H) (hw : w < r)
    (grid : ∀ p q, p + q < m + r → X p q ≠ 0 → L ∣ p ∧ L ∣ q)
    {i : ℕ} (hleg : ¬(L : ℤ) ∣ (n : ℤ) - i ∨ i ≤ H % L) :
    boxX X n H w i = 0 := by
  unfold boxX
  split_ifs with hc
  swap
  · rfl
  by_contra hne
  have hg := grid _ _ (by omega) hne
  rcases hleg with hp | hρ
  · refine hp ?_
    have := Int.natCast_dvd_natCast.2 hg.1
    rwa [Int.toNat_of_nonneg (by omega)] at this
  · have hρL := Nat.mod_lt H hL
    have hq : ((i : ℤ) - H + w).toNat = 0 :=
      Nat.eq_zero_of_dvd_of_lt hg.2 (by omega)
    rw [hq] at hne
    exact hne (zX _)

/-- **`eq:small-triple`.**  Let `r ≤ H` be such that the carrier pairs of total below `m + r` lie
on the grid `L`.  For `i + j + k = n + H - r` with every index private, or at most the small
representative `ρ = H mod L`,
`∑_cyc x_i (C_j + C_k) = 0`, where `x = x^r` and `C = -y^0`. -/
theorem small_triple (skX : ∀ i j, X i j = -X j i) (skY : ∀ i j, Y i j = -Y j i)
    (zX : ∀ p, X p 0 = 0) {N m n H L r : ℕ} (hn : n = m + H) (hN : n ≤ N) (hL : 0 < L)
    (hr : r ≤ H)
    (vX : ∀ i j, i + j < m → X i j = 0) (vY : ∀ i j, i + j < n → Y i j = 0)
    (pol : ∀ a ≤ N, ∀ b ≤ N, ∀ c ≤ N,
      polTerm X Y a b c + polTerm X Y b c a + polTerm X Y c a b = 0)
    (grid : ∀ p q, p + q < m + r → X p q ≠ 0 → L ∣ p ∧ L ∣ q)
    {i j k : ℕ} (hi : i ≤ n) (hj : j ≤ n) (hk : k ≤ n) (hsum : i + j + k + r = n + H)
    (li : ¬(L : ℤ) ∣ (n : ℤ) - i ∨ i ≤ H % L) (lj : ¬(L : ℤ) ∣ (n : ℤ) - j ∨ j ≤ H % L)
    (lk : ¬(L : ℤ) ∣ (n : ℤ) - k ∨ k ≤ H % L) :
    boxX X n H r i * (-boxY Y N n 0 j + -boxY Y N n 0 k)
      + boxX X n H r j * (-boxY Y N n 0 k + -boxY Y N n 0 i)
      + boxX X n H r k * (-boxY Y N n 0 i + -boxY Y N n 0 j) = 0 := by
  have h := two_box_sum skX skY (r := r) hn hN vX vY pol hi hj hk hsum
  rw [sum_range_succ, sum_eq_zero, zero_add, Nat.sub_self] at h
  · linear_combination -h
  · intro w hw
    rw [mem_range] at hw
    rw [boxX_eq_zero_of_lt zX hn hL hr hw grid li, boxX_eq_zero_of_lt zX hn hL hr hw grid lj,
      boxX_eq_zero_of_lt zX hn hL hr hw grid lk]
    ring

end SkewExistenceAyb.EquationsEarly
