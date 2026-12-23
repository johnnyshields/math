-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/FiniteMultiplication.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/FiniteMultiplication.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/FiniteMultiplication.lean (dependency closure of the cell admission)
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The finite-multiplication identity of the stationary packet

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:stationary-packet` ("for any input
series `a(z)`, direct finite multiplication gives
`[z^{M+b-1}]{G[aC]_{<M} - C[aG]_{<M}} = ∑_{i ≥ b, j < b} (G_i C_j - C_i G_j) a_{M+b-1-i-j}`").

* `trunc`: the truncation `[f]_{<M}`.
* `coeff_mul_trunc`: `[z^n] (G [aC]_{<M})` for `n = M + b - 1` is a sum over `i ≥ b`.
* `finite_mul_identity`: the identity above.

Sorry-free.
-/

namespace SkewRibbonRecognition

open PowerSeries Finset

variable {R : Type*} [CommRing R]

/-- The truncation `[f]_{<M}` of a series to degrees below `M`. -/
noncomputable def trunc (M : ℕ) (f : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun m => if m < M then coeff m f else 0

/-- The coefficient sum with the `i ≥ b` restriction, over the full square. -/
def sq (b n : ℕ) (g c a : ℕ → R) : R :=
  ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1),
    if b ≤ i ∧ i + j ≤ n then g i * c j * a (n - i - j) else 0

theorem inner_eq (n i : ℕ) (hi : i ≤ n) (c a : ℕ → R) :
    ∑ q ∈ Finset.antidiagonal (n - i), c q.1 * a q.2 =
      ∑ j ∈ range (n + 1), if i + j ≤ n then c j * a (n - i - j) else 0 := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext j
  simp only [Finset.mem_range, Finset.mem_filter]
  omega

theorem coeff_mul_trunc (M b : ℕ) (hb : 1 ≤ b) (hbM : b ≤ M) (G C a : PowerSeries R) :
    coeff (M + b - 1) (G * trunc M (a * C)) =
      sq b (M + b - 1) (fun i => coeff i G) (fun j => coeff j C) (fun l => coeff l a) := by
  set n := M + b - 1 with hn
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  unfold sq
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := by have := Finset.mem_range.mp hi; omega
  simp only [trunc, coeff_mk]
  by_cases hbi : b ≤ i
  · have hlt : n - i < M := by omega
    rw [if_pos hlt, mul_comm a C, coeff_mul]
    have := inner_eq n i hi' (fun j => coeff j C) (fun l => coeff l a)
    rw [this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : i + j ≤ n
    · rw [if_pos hj, if_pos ⟨hbi, hj⟩, mul_assoc]
    · rw [if_neg hj, if_neg (fun h => hj h.2), mul_zero]
  · have : ¬ (n - i < M) ∨ b > i := Or.inr (by omega)
    have hlt : ¬ (n - i < M) := by omega
    rw [if_neg hlt, mul_zero]
    refine (Finset.sum_eq_zero fun j _ => ?_).symm
    rw [if_neg (fun h => hbi h.1)]

/-- The antisymmetric part cancels: `sq b n g c a - sq b n c g a` is the sum over `i ≥ b`, `j < b`. -/
def sqLow (b n : ℕ) (g c a : ℕ → R) : R :=
  ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1),
    if b ≤ i ∧ j < b ∧ i + j ≤ n then (g i * c j - c i * g j) * a (n - i - j) else 0

theorem sq_sub_sq (b n : ℕ) (g c a : ℕ → R) : sq b n g c a - sq b n c g a = sqLow b n g c a := by
  classical
  have hsplit : ∀ g c : ℕ → R, sq b n g c a =
      (∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1),
        if b ≤ i ∧ j < b ∧ i + j ≤ n then g i * c j * a (n - i - j) else 0) +
      ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1),
        if b ≤ i ∧ b ≤ j ∧ i + j ≤ n then g i * c j * a (n - i - j) else 0 := by
    intro g c
    unfold sq
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h1 : b ≤ i
    · by_cases h2 : j < b
      · by_cases h3 : i + j ≤ n
        · simp [h1, h2, h3, not_le.mpr h2]
        · simp [h3]
      · have h2' : b ≤ j := not_lt.mp h2
        by_cases h3 : i + j ≤ n
        · simp [h1, h2, h2', h3]
        · simp [h3]
    · simp [h1]
  have hsym : (∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1),
        if b ≤ i ∧ b ≤ j ∧ i + j ≤ n then g i * c j * a (n - i - j) else 0) =
      ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1),
        if b ≤ i ∧ b ≤ j ∧ i + j ≤ n then c i * g j * a (n - i - j) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h : b ≤ j ∧ b ≤ i ∧ j + i ≤ n
    · rw [if_pos h, if_pos ⟨h.2.1, h.1, by omega⟩, show n - i - j = n - j - i by omega]; ring
    · rw [if_neg h, if_neg (fun h' => h ⟨h'.2.1, h'.1, by omega⟩)]
  rw [hsplit g c, hsplit c g, hsym]
  unfold sqLow
  rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : b ≤ i ∧ j < b ∧ i + j ≤ n
  · rw [if_pos h, if_pos h, if_pos h]; ring
  · rw [if_neg h, if_neg h, if_neg h]; ring

/-- **The finite-multiplication identity.** -/
theorem finite_mul_identity (M b : ℕ) (hb : 1 ≤ b) (hbM : b ≤ M) (G C a : PowerSeries R) :
    coeff (M + b - 1) (G * trunc M (a * C) - C * trunc M (a * G)) =
      sqLow b (M + b - 1) (fun i => coeff i G) (fun j => coeff j C) (fun l => coeff l a) := by
  rw [map_sub, coeff_mul_trunc M b hb hbM, coeff_mul_trunc M b hb hbM, sq_sub_sq]

end SkewRibbonRecognition
