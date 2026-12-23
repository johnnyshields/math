-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/BlockToeplitz.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/BlockToeplitz.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/BlockToeplitz.lean (dependency closure of the cell admission)
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import SkewRibbonRecognition.Comparison.ReturnedChart

/-!
# Block Toeplitz sections of a power-series matrix

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:source-chart` and the response series before
`ph:finite-block`): the finite source matrix on the period blocks is the lower block Toeplitz
section of the fixed symbol `D(u) = (ℋ_{b-c}(u))`, and its inverse is the section of `D(u)⁻¹`.
This is how the inverse of the finite fixed block becomes the power-series inverse in the response
series `L = ℋ_{s - C₀} D⁻¹` and `Θ_d`.

* `toeplitzSection N D`: the matrix on `Fin N × ι` with block `(j, k)` the coefficient `D_{j-k}` of
  `u^{j-k}` for `k ≤ j`, and zero above the diagonal.
* `toeplitzSection_mul`, `toeplitzSection_one`: the section is multiplicative.
* `toeplitzSection_inv`: when `det D` is a unit, `T_N(D)⁻¹ = T_N(D⁻¹)`.
* `toeplitzSection_fixedBlock`: for an alphabet vanishing at negative indices and row and column
  values with `b - c < r`, the section of the fixed symbol is the Jacobi--Trudi matrix
  `(h_{(j r + b) - (k r + c)})` on the block indices.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries Matrix

variable {K : Type*} [CommRing K] {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
  [DecidableEq ι] [DecidableEq κ]

/-- The lower block Toeplitz section `T_N(D)` of a power-series matrix. -/
noncomputable def toeplitzSection (N : ℕ) (D : Matrix ι κ K⟦X⟧) :
    Matrix (Fin N × ι) (Fin N × κ) K :=
  Matrix.of fun p q => if q.1 ≤ p.1 then coeff (p.1.val - q.1.val) (D p.2 q.2) else 0

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem toeplitzSection_apply (N : ℕ) (D : Matrix ι κ K⟦X⟧) (j k : Fin N) (b : ι) (c : κ) :
    toeplitzSection N D (j, b) (k, c) = if k ≤ j then coeff (j.val - k.val) (D b c) else 0 :=
  rfl

/-- The convolution of two lower triangular Toeplitz rows. -/
theorem sum_toeplitz (N : ℕ) (j k : Fin N) (φ ψ : K⟦X⟧) :
    ∑ m : Fin N, (if m ≤ j then coeff (j.val - m.val) φ else 0) *
        (if k ≤ m then coeff (m.val - k.val) ψ else 0)
      = if k ≤ j then coeff (j.val - k.val) (φ * ψ) else 0 := by
  let g : ℕ → K := fun m => if k.val ≤ m ∧ m ≤ j.val then
    coeff (j.val - m) φ * coeff (m - k.val) ψ else 0
  have hterm : ∀ m : Fin N, (if m ≤ j then coeff (j.val - m.val) φ else 0) *
      (if k ≤ m then coeff (m.val - k.val) ψ else 0) = g m.val := by
    intro m
    simp only [g, Fin.le_def]
    by_cases h1 : m.val ≤ j.val <;> by_cases h2 : k.val ≤ m.val <;> simp [h1, h2]
  simp only [hterm]
  rw [Fin.sum_univ_eq_sum_range g N]
  have hj := j.isLt
  have hsub : Finset.Ico k.val (j.val + 1) ⊆ Finset.range N := by
    intro m hm; simp only [Finset.mem_Ico, Finset.mem_range] at hm ⊢; omega
  rw [← Finset.sum_subset hsub (fun m _ hm => by
    simp only [Finset.mem_Ico, not_and_or, not_le, not_lt] at hm
    simp only [g]; rw [ite_eq_right (by omega)])]
  rw [Finset.sum_Ico_eq_sum_range]
  split_ifs with hkj
  · rw [Fin.le_def] at hkj
    rw [coeff_mul, ← Finset.Nat.sum_antidiagonal_swap,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr (by congr 1; omega) fun i hi => ?_
    simp only [Finset.mem_range] at hi
    simp only [g, Prod.swap_prod_mk]
    rw [ite_eq_left ⟨by omega, by omega⟩, show j.val - (k.val + i) = j.val - k.val - i by omega,
      show k.val + i - k.val = i by omega]
  · rw [Fin.le_def] at hkj
    have : j.val + 1 - k.val = 0 := by omega
    rw [this, Finset.sum_range_zero]

omit [Fintype ι] [Fintype ν] [DecidableEq ι] [DecidableEq κ] in
/-- **The section is multiplicative.** -/
theorem toeplitzSection_mul (N : ℕ) (D : Matrix ι κ K⟦X⟧) (E : Matrix κ ν K⟦X⟧) :
    toeplitzSection N (D * E) = toeplitzSection N D * toeplitzSection N E := by
  ext ⟨j, b⟩ ⟨k, c⟩
  rw [mul_apply, Fintype.sum_prod_type_right]
  simp only [toeplitzSection_apply]
  have : ∀ e : κ, ∑ m : Fin N, (if m ≤ j then coeff (j.val - m.val) (D b e) else 0) *
      (if k ≤ m then coeff (m.val - k.val) (E e c) else 0)
        = if k ≤ j then coeff (j.val - k.val) (D b e * E e c) else 0 :=
    fun e => sum_toeplitz N j k _ _
  rw [Finset.sum_congr rfl fun e _ => this e]
  split_ifs <;> simp [mul_apply, map_sum]

omit [Fintype ι] in
theorem toeplitzSection_one (N : ℕ) :
    toeplitzSection N (1 : Matrix ι ι K⟦X⟧) = 1 := by
  ext ⟨j, b⟩ ⟨k, c⟩
  rw [toeplitzSection_apply, one_apply, one_apply]
  by_cases hbc : b = c
  · subst hbc
    simp only [ite_true, coeff_one]
    by_cases hjk : j = k
    · subst hjk; simp
    · have : (j, b) ≠ (k, b) := fun h => hjk (congrArg Prod.fst h)
      rw [ite_eq_right this]
      split_ifs with h1 h2
      · exact absurd (Fin.ext (by rw [Fin.le_def] at h1; omega)) hjk
      · rfl
      · rfl
  · have : (j, b) ≠ (k, c) := fun h => hbc (congrArg Prod.snd h)
    rw [ite_eq_right hbc, ite_eq_right this, map_zero, ite_self]

/-- **The inverse of the section is the section of the inverse.** -/
theorem toeplitzSection_inv (N : ℕ) (D : Matrix ι ι K⟦X⟧) (hD : IsUnit D.det) :
    (toeplitzSection N D)⁻¹ = toeplitzSection N D⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [← toeplitzSection_mul, Matrix.mul_nonsing_inv _ hD, toeplitzSection_one]

/-- **The section of the fixed symbol is the Jacobi--Trudi matrix on the block indices.** -/
theorem toeplitzSection_fixedBlock {k' : ℕ} (h : ℤ → K) (hneg : ∀ m, m < 0 → h m = 0) (N r : ℕ)
    (B₀ C₀ : Fin k' → ℤ) (hBC : ∀ b c, B₀ b - C₀ c < r) (j k : Fin N) (b c : Fin k') :
    toeplitzSection N (fixedBlock h r B₀ C₀) (j, b) (k, c)
      = h (((j : ℤ) * r + B₀ b) - ((k : ℤ) * r + C₀ c)) := by
  rw [toeplitzSection_apply]
  split_ifs with hkj
  · simp only [fixedBlock, of_apply, respSeries, coeff_mk]
    rw [Fin.le_def] at hkj
    congr 1
    push_cast [Nat.cast_sub hkj]
    ring
  · rw [Fin.le_def] at hkj
    refine (hneg _ ?_).symm
    have h1 : ((j : ℕ) : ℤ) + 1 ≤ (k : ℕ) := by exact_mod_cast (by omega : (j : ℕ) + 1 ≤ k)
    have h2 := hBC b c
    nlinarith

end SkewRibbonRecognition.Comparison
