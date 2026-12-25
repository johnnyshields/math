/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Reach.Conjugation

/-!
# `eq:negative-conjugation` at a positive relative start, on nested items

For a matched item `[a, a + l]` of a comparison of reach `e`, right multiplication of the block of
`[X]` at the item by the row gauge `ν` is left multiplication of the initial rows by `ν`.  The
same holds for an item nested in matched items, with the composite gauge `U_D / U_A`.
-/

namespace SkewExistenceAyb.DescLoad

open Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb
open PowerSeries (coeff)

variable {N a l e : ℕ} {F G D D' : Diagram}

/-- A truncated Cauchy product read on a convolution. -/
theorem cauchy (α β : PowerSeries HField) (f : ℕ → HField) {M : ℕ}
    (f0 : ∀ s, M < s → f s = 0) :
    ∑ u ∈ range (M + 1), coeff u α * ∑ t ∈ range (M + 1), coeff t β * f (u + t)
      = ∑ s ∈ range (M + 1), coeff s (α * β) * f s := by
  have inner : ∀ u ∈ range (M + 1), coeff u α * ∑ t ∈ range (M + 1), coeff t β * f (u + t)
      = ∑ t ∈ range (M + 1 - u), coeff u α * coeff t β * f (u + t) := by
    intro u _
    rw [mul_sum, ← sum_subset (range_mono (show M + 1 - u ≤ M + 1 by omega)) fun t _ h => by
      rw [mem_range] at h
      rw [f0 _ (by omega), mul_zero, mul_zero]]
    exact sum_congr rfl fun t _ => (mul_assoc _ _ _).symm
  rw [sum_congr rfl inner, ← sum_range_diag_flip (M + 1)
    fun u t => coeff u α * coeff t β * f (u + t)]
  refine sum_congr rfl fun s _ => ?_
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_mul]
  refine sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  rw [show k + (s - k) = s by omega]

/-- Associativity of the truncated convolution. -/
theorem conv_assoc (α β : PowerSeries HField) (f : ℕ → HField) (i : ℕ) :
    ∑ q ∈ range (i + 1), coeff (i - q) α * ∑ p ∈ range (q + 1), coeff (q - p) β * f p
      = ∑ p ∈ range (i + 1), coeff (i - p) (α * β) * f p := by
  set P : PowerSeries HField := PowerSeries.mk f with hP
  have one : ∀ (g : PowerSeries HField) (n : ℕ),
      ∑ p ∈ range (n + 1), coeff (n - p) g * f p = coeff n (P * g) := by
    intro g n
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine sum_congr rfl fun p _ => ?_
    rw [hP, PowerSeries.coeff_mk, mul_comm]
  rw [one, mul_comm α, ← mul_assoc, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun q _ => ?_
  rw [one, mul_comm]

/-- **The conjugation on an item** `[a, a + l]` with gauge `g`: for `i < l - e` and `c > e`,
`∑_u g[u] [X]_{a+i, a+c+u} = ∑_{p ≤ i} g[i-p] [X]_{p c}`. -/
def Conj (h : Coequal F G N) (e a l : ℕ) (g : PowerSeries HField) : Prop :=
  ∀ i c, i + e < l → e < c →
    ∑ u ∈ range (N + 1), coeff u g * h.rx (a + i) (a + c + u)
      = ∑ p ∈ range (i + 1), coeff (i - p) g * h.rx p c

section Base

variable {h : Coequal F G N} (M : Matched (D := D) (D' := D') h a l) (r : h.ReachLE e)
include M r

/-- The intrinsic block times the left gauge. -/
noncomputable def inner (M : Matched (D := D) (D' := D') h a l) (p d : ℕ) : HField :=
  ∑ t ∈ range (N + 1), M.coequal.rx p (d + t) * coeff t (M.left.mu h.left)

omit r in
theorem inner_eq (p d : ℕ) :
    inner M p d
      = ∑ t ∈ range (N + 1), coeff t (M.left.mu h.left) * M.coequal.rx p (d + t) :=
  sum_congr rfl fun _ _ => mul_comm _ _

/-- The item block at every column past the reach. -/
theorem block_all {i c : ℕ} (hi : i + e < l) (hc : e < c) :
    h.rx (a + i) (a + c)
      = ∑ p ∈ range (i + 1), coeff (i - p) (M.left.nu h.left) * inner M p c := by
  by_cases cl : c ≤ l
  · exact M.block_eq r hi hc cl
  have rD := M.reach_interior r
  rw [Coequal.rx_of_reach r (by omega)]
  refine (sum_eq_zero fun p hp => ?_).symm
  rw [mem_range] at hp
  refine mul_eq_zero_of_right _ (sum_eq_zero fun t _ => ?_)
  rw [Coequal.rx_of_reach rD (by omega), zero_mul]

/-- The initial rows through the two gauges. -/
theorem initial_two {p d : ℕ} (hp : p + e < l) (hd : e < d) :
    ∑ u ∈ range (N + 1), coeff u (M.left.nu h.left) * inner M p (d + u) = h.rx p d := by
  have rD := M.reach_interior r
  have lN : l ≤ N := by
    have := M.left.lt_span
    have := h.span_left
    omega
  have shift : ∀ u, inner M p (d + u)
      = ∑ t ∈ range (N + 1), coeff t (M.left.mu h.left) * M.coequal.rx p (d + (u + t)) :=
    fun u => by
      rw [inner_eq]
      simp only [Nat.add_assoc]
  simp only [shift]
  rw [cauchy (M.left.nu h.left) (M.left.mu h.left) (fun s => M.coequal.rx p (d + s))
    (M := N) fun s hs => Coequal.rx_of_reach rD (by omega), M.initial_eq r hp hd]
  exact sum_congr rfl fun _ _ => mul_comm _ _

/-- **`eq:negative-conjugation` on a matched item.** -/
theorem conj_item : Conj h e a l (M.left.nu h.left) := by
  intro i c hi hc
  set ν := M.left.nu h.left with hν
  rw [sum_congr rfl fun u _ => by
    rw [Nat.add_assoc a c u, block_all M r hi (show e < c + u by omega), ← hν, mul_sum], sum_comm]
  refine sum_congr rfl fun p hp => ?_
  rw [mem_range] at hp
  rw [← initial_two M r (show p + e < l by omega) hc, ← hν, mul_sum]
  exact sum_congr rfl fun u _ => by ring

/-- **The conjugation composes** along an item nested in a matched item. -/
theorem conj_nest {a₂ l₂ : ℕ} {g : PowerSeries HField}
    (conj : Conj M.coequal e a₂ l₂ g) (sub : a₂ + l₂ ≤ l) :
    Conj h e (a + a₂) l₂ (M.left.nu h.left * g) := by
  intro i c hi hc
  have rD := M.reach_interior r
  set ν := M.left.nu h.left with hν
  have lN : l ≤ N := by
    have := M.left.lt_span
    have := h.span_left
    omega
  -- the inner gauge on the intrinsic block times the left gauge
  have innerConj : ∀ q, q ≤ i → ∀ d, e < d →
      ∑ u ∈ range (N + 1), coeff u g * inner M (a₂ + q) (a₂ + d + u)
        = ∑ p ∈ range (q + 1), coeff (q - p) g * inner M p d := by
    intro q hq d hd
    have short : ∀ x y, x ≤ a₂ + q → l ≤ y → M.coequal.rx x y = 0 := fun x y hx hy =>
      Coequal.rx_of_reach rD (by omega)
    have one : ∀ t, ∑ u ∈ range (N + 1), coeff u g * M.coequal.rx (a₂ + q) (a₂ + d + u + t)
        = ∑ p ∈ range (q + 1), coeff (q - p) g * M.coequal.rx p (d + t) := by
      intro t
      have := conj q (d + t) (by omega) (by omega)
      have trim : ∑ u ∈ range (l + 1), coeff u g * M.coequal.rx (a₂ + q) (a₂ + (d + t) + u)
          = ∑ u ∈ range (N + 1), coeff u g * M.coequal.rx (a₂ + q) (a₂ + d + u + t) := by
        refine (sum_congr rfl fun u _ => ?_).trans
          (sum_subset (range_mono (show l + 1 ≤ N + 1 by omega)) fun u _ out => ?_)
        · rw [show a₂ + (d + t) + u = a₂ + d + u + t by omega]
        · rw [mem_range] at out
          rw [short _ _ le_rfl (by omega), mul_zero]
      rw [← trim]
      exact this
    simp only [inner, mul_sum]
    rw [sum_comm, sum_comm (s := range (q + 1))]
    refine sum_congr rfl fun t _ => ?_
    simp only [← mul_assoc]
    rw [← sum_mul, ← sum_mul, one t]
  -- split the product gauge
  rw [← cauchy ν g (fun s => h.rx (a + a₂ + i) (a + a₂ + c + s)) (M := N) fun s hs => by
    have r0 : h.rx (a + a₂ + i) (a + a₂ + c + s) = 0 := Coequal.rx_top h _ (by omega)
    exact r0]
  have row : ∀ u v, h.rx (a + a₂ + i) (a + a₂ + c + (u + v))
      = ∑ q ∈ range (i + 1), coeff (i - q) ν * inner M (a₂ + q) (a₂ + c + u + v) := by
    intro u v
    rw [show a + a₂ + i = a + (a₂ + i) by omega,
      show a + a₂ + c + (u + v) = a + (a₂ + c + u + v) by omega,
      block_all M r (show a₂ + i + e < l by omega) (show e < a₂ + c + u + v by omega), ← hν,
      show a₂ + i + 1 = a₂ + (i + 1) by omega, sum_range_add, sum_eq_zero, zero_add]
    · refine sum_congr rfl fun q _ => ?_
      rw [show a₂ + i - (a₂ + q) = i - q by omega]
    · intro q hq
      rw [mem_range] at hq
      refine mul_eq_zero_of_right _ (sum_eq_zero fun t _ => ?_)
      rw [Coequal.rx_of_reach rD (by omega), zero_mul]
  simp only [row]
  have reorder : ∑ v ∈ range (N + 1), coeff v ν * ∑ u ∈ range (N + 1), coeff u g
        * ∑ q ∈ range (i + 1), coeff (i - q) ν * inner M (a₂ + q) (a₂ + c + v + u)
      = ∑ q ∈ range (i + 1), coeff (i - q) ν * ∑ v ∈ range (N + 1), coeff v ν
          * ∑ u ∈ range (N + 1), coeff u g * inner M (a₂ + q) (a₂ + (c + v) + u) := by
    simp only [mul_sum]
    rw [sum_congr rfl fun v _ => sum_comm, sum_comm]
    refine sum_congr rfl fun q _ => sum_congr rfl fun v _ => sum_congr rfl fun u _ => ?_
    rw [show a₂ + c + v + u = a₂ + (c + v) + u by omega]
    ring
  rw [reorder, ← conv_assoc ν g (fun p => h.rx p c) i]
  refine sum_congr rfl fun q hq => ?_
  rw [mem_range] at hq
  congr 1
  rw [sum_congr rfl fun v _ => by rw [innerConj q (by omega) (c + v) (by omega), mul_sum],
    sum_comm]
  refine sum_congr rfl fun p hp => ?_
  rw [mem_range] at hp
  rw [← initial_two M r (show p + e < l by omega) hc, ← hν, mul_sum]
  exact sum_congr rfl fun v _ => by ring

end Base

/-- Items nested in matched items: `[a, a + l]` with gauge `g = U_D / U_A`. -/
inductive Nest : ∀ {F G : Diagram} {N : ℕ}, Coequal F G N → ℕ → ℕ → PowerSeries HField → Prop
  | item {F G D D' : Diagram} {N a l : ℕ} {h : Coequal F G N}
      (M : Matched (D := D) (D' := D') h a l) : Nest h a l (M.left.nu h.left)
  | step {F G D D' : Diagram} {N a l a₂ l₂ : ℕ} {h : Coequal F G N} {g : PowerSeries HField}
      (M : Matched (D := D) (D' := D') h a l) (inner : Nest M.coequal a₂ l₂ g)
      (sub : a₂ + l₂ ≤ l) :
      Nest h (a + a₂) l₂ (M.left.nu h.left * g)

/-- **`eq:negative-conjugation` on every enclosing interval.** -/
theorem Nest.conj {h : Coequal F G N} {g : PowerSeries HField} (n : Nest h a l g)
    (r : h.ReachLE e) : Conj h e a l g := by
  induction n with
  | item M => exact conj_item M r
  | step M _ sub ih => exact conj_nest M r (ih (M.reach_interior r)) sub

end SkewExistenceAyb.DescLoad
