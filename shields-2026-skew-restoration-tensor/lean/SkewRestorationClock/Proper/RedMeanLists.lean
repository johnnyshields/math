/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Proper/RedMeanLists.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.SignedEnv

/-!
# `lem:red-supply`: the residue means of a list

Formalizes `shields-2026-skew-restoration-clock.tex`, «Active shifts in a proper subgroup»
(`lem:red-supply`, proof): "For a grid `q ∣ g ∣ d_*` denote by a bar the mean on each residue modulo
`g`, extended periodically."

`mbar p q f` is the mean of a `p`-periodic list over the lifts `i + t q`, `t < p / q`.  It is `q`-periodic
(`mbar_periodic`), equals `f` on a class where `f` is `q`-periodic (`mbar_eq_of_periodic`), preserves
skewness (`mbar_skew`) and has total sum zero when `f` is skew (`sum_mbar_eq_zero`).

Sorry-free.
-/

namespace SkewRestorationClock.Proper

open SkewRestorationClock.Domino

variable {K : Type*} [Field K]

/-- The mean of `f` over the lifts of a residue modulo `q` (a `p`-cycle). -/
noncomputable def mbar (p q : ℕ) (f : ℤ → K) : ℤ → K := fun i =>
  ((q : K) / p) * ∑ t ∈ Finset.range (p / q), f (i + (t : ℤ) * q)

variable {p q : ℕ}

/-- The sum of a `p`-periodic list over a `p`-cycle of lifts is invariant under a shift by `q`. -/
theorem sum_cycle_shift (hq : 0 < q) (hqp : q ∣ p) {f : ℤ → K} (hf : ∀ x, f (x + p) = f x)
    (i : ℤ) :
    ∑ t ∈ Finset.range (p / q), f (i + q + (t : ℤ) * q) =
      ∑ t ∈ Finset.range (p / q), f (i + (t : ℤ) * q) := by
  obtain ⟨n, hn⟩ := hqp
  have hnq : p / q = n := by rw [hn, Nat.mul_div_cancel_left _ hq]
  rw [hnq]
  have h1 : ∀ t : ℕ, f (i + q + (t : ℤ) * q) = f (i + ((t + 1 : ℕ) : ℤ) * q) := fun t => by
    congr 1; push_cast; ring
  simp only [h1]
  set g : ℕ → K := fun t => f (i + (t : ℤ) * q) with hg
  have e1 := Finset.sum_range_succ' g n
  have e2 := Finset.sum_range_succ g n
  have h2 : g n = g 0 := by
    have := hf i
    have e : i + (n : ℤ) * q = i + p := by rw [hn]; push_cast; ring
    simp only [hg, e, this]; simp
  show ∑ t ∈ Finset.range n, g (t + 1) = ∑ t ∈ Finset.range n, g t
  linear_combination e2 - e1 + h2

theorem mbar_periodic (hq : 0 < q) (hqp : q ∣ p) {f : ℤ → K} (hf : ∀ x, f (x + p) = f x) (i : ℤ) :
    mbar p q f (i + q) = mbar p q f i := by
  unfold mbar
  rw [sum_cycle_shift hq hqp hf i]

theorem mbar_eq_of_periodic [CharZero K] (hq : 0 < q) (hqp : q ∣ p) (hp : 0 < p) {f : ℤ → K}
    {i : ℤ} (hper : ∀ t : ℕ, f (i + (t : ℤ) * q) = f i) : mbar p q f i = f i := by
  unfold mbar
  simp only [hper, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  obtain ⟨n, hn⟩ := hqp
  have hnq : p / q = n := by rw [hn, Nat.mul_div_cancel_left _ hq]
  rw [hnq]
  have hq0 : (q : K) ≠ 0 := Nat.cast_ne_zero.2 hq.ne'
  have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.2 (by rintro rfl; simp at hn; omega)
  rw [hn]
  push_cast
  field_simp

theorem sum_neg_cycle (hq : 0 < q) (hqp : q ∣ p) {f : ℤ → K} (hf : ∀ x, f (x + p) = f x) (y : ℤ) :
    ∑ t ∈ Finset.range (p / q), f (y - (t : ℤ) * q) =
      ∑ t ∈ Finset.range (p / q), f (y + (t : ℤ) * q) := by
  obtain ⟨n, hn⟩ := hqp
  have hnq : p / q = n := by rw [hn, Nat.mul_div_cancel_left _ hq]
  rw [hnq]
  have h1 : ∀ t ∈ Finset.range n, f (y - (t : ℤ) * q) = f (y + ((n - 1 - t + 1 : ℕ) : ℤ) * q) := by
    intro t ht
    have htn := Finset.mem_range.1 ht
    have := hf (y - (t : ℤ) * q)
    rw [← this]
    congr 1
    have e : ((n - 1 - t + 1 : ℕ) : ℤ) = n - t := by omega
    rw [e, hn]; push_cast; ring
  rw [Finset.sum_congr rfl h1]
  rw [Finset.sum_range_reflect (fun u : ℕ => f (y + ((u + 1 : ℕ) : ℤ) * q)) n]
  have := sum_cycle_shift hq ⟨n, hn⟩ hf y
  rw [hnq] at this
  rw [← this]
  exact Finset.sum_congr rfl fun t _ => by congr 1; push_cast; ring

theorem mbar_skew (hq : 0 < q) (hqp : q ∣ p) {f : ℤ → K} (hf : ∀ x, f (x + p) = f x) {c : ℤ}
    (hs : ∀ y, f (c - y) = -f y) (y : ℤ) : mbar p q f (c - y) = -mbar p q f y := by
  unfold mbar
  have : ∀ t : ℕ, f (c - y + (t : ℤ) * q) = -f (y - (t : ℤ) * q) := fun t => by
    have := hs (y - (t : ℤ) * q)
    rw [show c - (y - (t : ℤ) * q) = c - y + (t : ℤ) * q by ring] at this
    exact this
  simp only [this, Finset.sum_neg_distrib, sum_neg_cycle hq hqp hf]
  ring

theorem sum_mbar_eq_zero [CharZero K] (hq : 0 < q) (hqp : q ∣ p) {f : ℤ → K}
    (hf : ∀ x, f (x + p) = f x) {c : ℤ} (hs : ∀ y, f (c - y) = -f y) :
    ∑ d ∈ Finset.range q, mbar p q f d = 0 := by
  have hper : ∀ x, mbar p q f (x + q) = mbar p q f x := mbar_periodic hq hqp hf
  have h1 := sum_reflect hq hper c
  have h2 : ∑ d ∈ Finset.range q, mbar p q f (c - d) = -∑ d ∈ Finset.range q, mbar p q f d := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun d _ => mbar_skew hq hqp hf hs d
  rw [h1] at h2
  have : (2 : K) * ∑ d ∈ Finset.range q, mbar p q f d = 0 := by linear_combination h2
  exact (mul_eq_zero.1 this).resolve_left two_ne_zero

end SkewRestorationClock.Proper
