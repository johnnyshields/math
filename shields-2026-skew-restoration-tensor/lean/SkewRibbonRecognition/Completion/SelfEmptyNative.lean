-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SelfEmptyNative.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SelfEmptyNative.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SelfEmptyNative.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SelfEmptyChartIndep

/-!
# The two solutions of the native system of an empty finer

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:self-inner`, "The empty finer"
(`rt:self-empty-kernel`): with the chart `g` of `H P = Q` (`ChartRecurrence`), the native
block `N = (h_{i + jr - c - lr})` over the rows `i ∈ I`, `j < M` and the columns `c ∈ C`, `l < M`,
is solved by

* `u(c, l) = g_{c, l - y}` (`l ≥ y`, else `0`) for the column `Q₀(·, y) = (h_{i + jr - ry})`
  (`native_right`), and
* `ℓ(i, j) = g_{r - i, x - 1 - j}` (`j < x`, else `0`) for the row `P(x, ·) = (h_{rx - c - lr})`
  (`native_left`), using `I = r - C`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Finset

variable {F : Type} [Field F] [Algebra ℚ F]

/-- The letters extended by zero below `0`. -/
def Hl (h : ℕ → F) (n : ℤ) : F := if n < 0 then 0 else h n.toNat

theorem chartR_eq {r : ℕ} (hr : 0 < r) {C : Finset ℕ} {h : ℕ → F} {g : ℕ → ℕ → F} {i j : ℕ}
    (hi : i < r) :
    chartR r C h g (i + j * r) = Hl h ((i : ℤ) + j * r) -
      ∑ c ∈ C, ∑ l ∈ range (j + 1), g c l * Hl h ((i : ℤ) + j * r - (c + l * r)) := by
  have hdiv : (i + j * r) / r = j := by
    rw [Nat.add_mul_div_right _ _ hr, Nat.div_eq_of_lt hi]; ring
  unfold chartR
  rw [hdiv]
  congr 1
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun l _ => ?_
  by_cases hle : c + l * r ≤ i + j * r
  · rw [if_pos hle]
    congr 1
    simp only [Hl]
    rw [if_neg (by omega)]
    congr 1
    omega
  · rw [if_neg hle]
    simp only [Hl]
    rw [if_pos (by omega), mul_zero]

/-- **The right solution** `u(c, l) = g_{c, l - y}` of `N u = (h_{i + jr - ry})`. -/
theorem native_right {r : ℕ} (hr : 0 < r) {I C : Finset ℕ} {h : ℕ → F} {g : ℕ → ℕ → F}
    {M : ℕ} (hI : ∀ i ∈ I, i < r)
    (hrow : ∀ j < M, ∀ i ∈ I, chartR r C h g (i + j * r) = 0) (y : ℕ) {i j : ℕ} (hi : i ∈ I)
    (hj : j < M) :
    ∑ c ∈ C, ∑ l ∈ range M, (if y ≤ l then g c (l - y) else 0) *
        Hl h ((i : ℤ) + j * r - (c + l * r)) = Hl h ((i : ℤ) + j * r - r * y) := by
  have hir := hI i hi
  by_cases hjy : j < y
  · have h0 : Hl h ((i : ℤ) + j * r - r * y) = 0 := by
      simp only [Hl]; rw [if_pos]
      have : (j + 1) * r ≤ y * r := Nat.mul_le_mul_right r hjy
      push_cast; nlinarith
    rw [h0]
    refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun l _ => ?_
    by_cases hl : y ≤ l
    · have : Hl h ((i : ℤ) + j * r - (c + l * r)) = 0 := by
        simp only [Hl]; rw [if_pos]
        have : (j + 1) * r ≤ l * r := Nat.mul_le_mul_right r (by omega)
        push_cast; nlinarith [Int.natCast_nonneg c]
      rw [this, mul_zero]
    · rw [if_neg hl, zero_mul]
  · obtain ⟨j', rfl⟩ : ∃ j', j = y + j' := ⟨j - y, by omega⟩
    have hrow' := hrow j' (by omega) i hi
    rw [chartR_eq hr hir, sub_eq_zero] at hrow'
    have e1 : ∀ c ∈ C, ∑ l ∈ range M, (if y ≤ l then g c (l - y) else 0) *
        Hl h ((i : ℤ) + ((y + j' : ℕ) : ℤ) * r - (c + l * r)) =
        ∑ l' ∈ range (j' + 1), g c l' * Hl h ((i : ℤ) + j' * r - (c + l' * r)) := by
      intro c _
      have hM : M = y + (M - y) := by omega
      rw [hM, Finset.sum_range_add]
      have hz : ∑ l ∈ range y, (if y ≤ l then g c (l - y) else 0) *
          Hl h ((i : ℤ) + ((y + j' : ℕ) : ℤ) * r - (c + l * r)) = 0 :=
        Finset.sum_eq_zero fun l hl => by
          rw [if_neg (by have := Finset.mem_range.mp hl; omega), zero_mul]
      rw [hz, zero_add]
      have hM2 : M - y = (j' + 1) + (M - y - (j' + 1)) := by omega
      rw [hM2, Finset.sum_range_add]
      have hz2 : ∑ l ∈ range (M - y - (j' + 1)), (if y ≤ y + (j' + 1 + l) then
          g c (y + (j' + 1 + l) - y) else 0) *
          Hl h ((i : ℤ) + ((y + j' : ℕ) : ℤ) * r - (c + ((y + (j' + 1 + l) : ℕ) : ℤ) * r)) = 0 :=
        Finset.sum_eq_zero fun l _ => by
          have : Hl h ((i : ℤ) + ((y + j' : ℕ) : ℤ) * r - (c + ((y + (j' + 1 + l) : ℕ) : ℤ) * r))
              = 0 := by
            simp only [Hl]; rw [if_pos]
            push_cast
            have : (0 : ℤ) ≤ c := Int.natCast_nonneg c
            have : (i : ℤ) < r := by exact_mod_cast hir
            have : (1 : ℤ) ≤ (1 + l : ℕ) := by push_cast; omega
            nlinarith
          rw [this, mul_zero]
      rw [hz2, add_zero]
      refine Finset.sum_congr rfl fun l' _ => ?_
      rw [if_pos (by omega), show y + l' - y = l' by omega]
      congr 2
      push_cast; ring
    rw [Finset.sum_congr rfl e1]
    have : Hl h ((i : ℤ) + ((y + j' : ℕ) : ℤ) * r - r * y) = Hl h ((i : ℤ) + j' * r) := by
      congr 1; push_cast; ring
    rw [this, hrow']

/-- **The left solution** `ℓ(i, j) = g_{r - i, x - 1 - j}` of `ℓ N = (h_{rx - c - lr})`, for
`I = r - C`. -/
theorem native_left {r : ℕ} (hr : 0 < r) {I C : Finset ℕ} {h : ℕ → F} {g : ℕ → ℕ → F}
    {M : ℕ} (hI : ∀ i ∈ I, 0 < i ∧ i < r) (hC : ∀ c ∈ C, 0 < c ∧ c < r)
    (hCI : ∀ c ∈ C, r - c ∈ I) (hIC : ∀ i ∈ I, r - i ∈ C)
    (hrow : ∀ j < M, ∀ i ∈ I, chartR r C h g (i + j * r) = 0) {x : ℕ} (hx : x ≤ M) {c₀ l : ℕ}
    (hc₀ : c₀ ∈ C) (hl : l < M) :
    ∑ i ∈ I, ∑ j ∈ range M, (if j < x then g (r - i) (x - 1 - j) else 0) *
        Hl h ((i : ℤ) + j * r - (c₀ + l * r)) = Hl h ((r : ℤ) * x - (c₀ + l * r)) := by
  have hA : ∑ i ∈ I, ∑ j ∈ range M, (if j < x then g (r - i) (x - 1 - j) else 0) *
        Hl h ((i : ℤ) + j * r - (c₀ + l * r)) =
      ∑ c ∈ C, ∑ j ∈ range M, (if j < x then g c (x - 1 - j) else 0) *
        Hl h (((r - c : ℕ) : ℤ) + j * r - (c₀ + l * r)) := by
    refine Finset.sum_nbij' (fun i => r - i) (fun c => r - c) ?_ ?_ ?_ ?_ ?_
    · exact fun i hi => hIC i hi
    · exact fun c hc => hCI c hc
    · intro i hi; have := hI i hi; omega
    · intro c hc; have := hC c hc; omega
    · intro i hi
      refine Finset.sum_congr rfl fun j _ => ?_
      have := hI i hi
      rw [show r - (r - i) = i by omega]
  rw [hA]
  have hB : ∀ c ∈ C, ∑ j ∈ range M, (if j < x then g c (x - 1 - j) else 0) *
        Hl h (((r - c : ℕ) : ℤ) + j * r - (c₀ + l * r)) =
      ∑ j' ∈ range x, g c j' * Hl h ((r : ℤ) * (x - l) - c₀ - (c + j' * r)) := by
    intro c hc
    have hcr := hC c hc
    have hM : M = x + (M - x) := by omega
    rw [hM, Finset.sum_range_add]
    have hz : ∑ j ∈ range (M - x), (if x + j < x then g c (x - 1 - (x + j)) else 0) *
        Hl h (((r - c : ℕ) : ℤ) + ((x + j : ℕ) : ℤ) * r - (c₀ + l * r)) = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [if_neg (by omega), zero_mul]
    rw [hz, add_zero, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j' hj' => ?_
    have hj'x := Finset.mem_range.mp hj'
    rw [if_pos (by omega), show x - 1 - (x - 1 - j') = j' by omega]
    congr 2
    have : ((x - 1 - j' : ℕ) : ℤ) = (x : ℤ) - 1 - j' := by omega
    have h2 : ((r - c : ℕ) : ℤ) = (r : ℤ) - c := by omega
    rw [this, h2]; ring
  rw [Finset.sum_congr rfl hB]
  have hE : (r : ℤ) * x - (c₀ + l * r) = (r : ℤ) * (x - l) - c₀ := by ring
  rw [hE]
  have hc₀r := hC c₀ hc₀
  by_cases hlx : l < x
  · have hi₀ := hCI c₀ hc₀
    have hrow' := hrow (x - l - 1) (by omega) (r - c₀) hi₀
    rw [chartR_eq hr (by omega), sub_eq_zero] at hrow'
    have hEeq : (((r - c₀ : ℕ) : ℤ) + ((x - l - 1 : ℕ) : ℤ) * r) = (r : ℤ) * (x - l) - c₀ := by
      have h1 : ((r - c₀ : ℕ) : ℤ) = (r : ℤ) - c₀ := by omega
      have h2 : ((x - l - 1 : ℕ) : ℤ) = (x : ℤ) - l - 1 := by omega
      rw [h1, h2]; ring
    rw [hEeq] at hrow'
    rw [hrow']
    refine Finset.sum_congr rfl fun c hc => ?_
    have hcr := hC c hc
    have hsplit := Finset.sum_range_add (fun j' : ℕ => g c j' *
      Hl h ((r : ℤ) * (x - l) - c₀ - (c + j' * r))) (x - l - 1 + 1) l
    rw [show x - l - 1 + 1 + l = x by omega] at hsplit
    rw [hsplit]
    have hz : ∑ k ∈ range l, g c (x - l - 1 + 1 + k) *
        Hl h ((r : ℤ) * (x - l) - c₀ - (c + ((x - l - 1 + 1 + k : ℕ) : ℤ) * r)) = 0 :=
      Finset.sum_eq_zero fun k _ => by
        have : Hl h ((r : ℤ) * (x - l) - c₀ - (c + ((x - l - 1 + 1 + k : ℕ) : ℤ) * r)) = 0 := by
          simp only [Hl]; rw [if_pos]
          have h1 : ((x - l - 1 + 1 + k : ℕ) : ℤ) = (x : ℤ) - l + k := by omega
          rw [h1]
          have : (0 : ℤ) ≤ k * r := by positivity
          nlinarith [Int.natCast_nonneg c, Int.natCast_nonneg c₀]
        rw [this, mul_zero]
    rw [hz, add_zero]
  · have h0 : Hl h ((r : ℤ) * (x - l) - c₀) = 0 := by
      simp only [Hl]; rw [if_pos]
      have : (r : ℤ) * (x - l) ≤ 0 := by
        have : (x : ℤ) - l ≤ 0 := by omega
        nlinarith
      have : (0 : ℤ) < c₀ := by exact_mod_cast hc₀r.1
      linarith
    rw [h0]
    refine Finset.sum_eq_zero fun c hc => Finset.sum_eq_zero fun j' hj' => ?_
    have : Hl h ((r : ℤ) * (x - l) - c₀ - (c + j' * r)) = 0 := by
      simp only [Hl]; rw [if_pos]
      have : (r : ℤ) * (x - l) ≤ 0 := by
        have : (x : ℤ) - l ≤ 0 := by omega
        nlinarith
      have : (0 : ℤ) ≤ j' * r := by positivity
      nlinarith [Int.natCast_nonneg c, Int.natCast_nonneg c₀, hc₀r.1]
    rw [this, mul_zero]

end SkewRibbonRecognition
