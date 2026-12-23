-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedBaselineSolution.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedBaselineSolution.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedBaselineSolution.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MixedZReplacement
import SkewRibbonRecognition.Endpoints.MixedDenseChart
import Mathlib.Tactic.Linarith

/-!
# The baseline solve recovers the denominator coefficients

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:two-copy-equation`, `ph:source-chart`: if
the denominator `G` of a dense chart has `G_t = 1`, is supported on `{t}` and the baseline columns,
and the numerator vanishes at every row of `Z`, then the row equations of `G H = P` at the rows say
`B g + b_t = 0` for the baseline matrix `B = JT(X_Z, c_B)`.  Hence `g = -B⁻¹ b_t`, that is
`r₀ = B⁻¹ b_t = -(G_{c_B(j)})_j`, and in particular `f = (r₀)_α = -G_{2r+s} = R₂`.

* `eq_neg_inv_of_row_equations`: the linear-algebra step.
* `solution_of_dense_chart`: the dense chart satisfies it.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix Polynomial SkewRibbonRecognition.Endpoints

section Linear

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If `B g + b = 0` for an invertible `B` then `g = -B⁻¹ b`. -/
theorem eq_neg_inv_of_row_equations (B : Matrix ι ι K) (hB : IsUnit B.det) (b g : ι → K)
    (h : B *ᵥ g + b = 0) : g = -(B⁻¹ *ᵥ b) := by
  have h1 : B *ᵥ g = -b := by
    funext i; have := congrFun h i; simp only [Pi.add_apply, Pi.zero_apply] at this
    simp only [Pi.neg_apply]; exact eq_neg_of_add_eq_zero_left this
  have := congrArg (fun v => B⁻¹ *ᵥ v) h1
  simp only [mulVec_mulVec, nonsing_inv_mul _ hB, one_mulVec, mulVec_neg] at this
  exact this

end Linear

section Dense

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The dense chart satisfies the baseline equations.** -/
theorem solution_of_dense_chart (P G : K[X]) (hG : G.coeff 0 ≠ 0) (ξ cB : ι → ℤ) (t : ℤ)
    (hcB : Function.Injective cB) (ht : ∀ j, cB j ≠ t) (hcB0 : ∀ j, 0 ≤ cB j) (ht0 : 0 ≤ t)
    (hξ0 : ∀ i, 0 ≤ ξ i) (hGt : G.coeff t.toNat = 1)
    (hsupp : ∀ y : ℕ, G.coeff y ≠ 0 → (y : ℤ) = t ∨ ∃ j, cB j = y)
    (hP : ∀ i, P.coeff (ξ i).toNat = 0)
    (hB : IsUnit (jtLab (denseAlphabet P G) ξ cB).det) :
    (fun j => G.coeff (cB j).toNat) =
      -((jtLab (denseAlphabet P G) ξ cB)⁻¹ *ᵥ fun i => denseAlphabet P G (ξ i - t)) := by
  classical
  refine eq_neg_inv_of_row_equations _ hB _ _ ?_
  funext i
  simp only [Pi.add_apply, Pi.zero_apply, mulVec, dotProduct, jtLab, of_apply]
  have hrow := dense_row_equation P G hG (ξ i).toNat
  rw [hP i] at hrow
  set k := (ξ i).toNat with hk
  have hkz : (k : ℤ) = ξ i := Int.toNat_of_nonneg (hξ0 i)
  set S : Finset ℕ := insert t.toNat (Finset.univ.image fun j => (cB j).toNat) with hS
  set U : Finset ℕ := Finset.range (k + 1) ∪ S with hU
  have h1 : ∑ y ∈ Finset.range (k + 1), G.coeff y * denseAlphabet P G ((k : ℤ) - y) =
      ∑ y ∈ U, G.coeff y * denseAlphabet P G ((k : ℤ) - y) := by
    refine Finset.sum_subset Finset.subset_union_left fun y hy hyn => ?_
    have : k < y := by
      rcases Finset.mem_union.mp hy with h | h
      · exact absurd h hyn
      · by_contra hle; exact hyn (Finset.mem_range.mpr (by omega))
    unfold denseAlphabet
    rw [if_pos (by omega), mul_zero]
  have h2 : ∑ y ∈ S, G.coeff y * denseAlphabet P G ((k : ℤ) - y) =
      ∑ y ∈ U, G.coeff y * denseAlphabet P G ((k : ℤ) - y) := by
    refine Finset.sum_subset Finset.subset_union_right fun y hy hyn => ?_
    have : G.coeff y = 0 := by
      by_contra hne
      refine hyn ?_
      rcases hsupp y hne with h | ⟨j, hj⟩
      · rw [hS]; exact Finset.mem_insert.mpr (Or.inl (by omega))
      · rw [hS]; exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, by omega⟩)
    rw [this, zero_mul]
  have htS : t.toNat ∉ Finset.univ.image fun j => (cB j).toNat := by
    intro h
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp h
    exact ht j (by have := hcB0 j; omega)
  have hinj : Function.Injective fun j => (cB j).toNat := fun a b hab => hcB (by
    have := hcB0 a; have := hcB0 b; simp only at hab; omega)
  rw [h1, ← h2, hS, Finset.sum_insert htS, Finset.sum_image (fun a _ b _ hab => hinj hab), hGt] at hrow
  rw [← hrow]
  have e1 : ∀ j, G.coeff (cB j).toNat * denseAlphabet P G ((k : ℤ) - ((cB j).toNat : ℕ)) =
      denseAlphabet P G (ξ i - cB j) * G.coeff (cB j).toNat := fun j => by
    rw [hkz, show (((cB j).toNat : ℕ) : ℤ) = cB j from Int.toNat_of_nonneg (hcB0 j), mul_comm]
  rw [Finset.sum_congr rfl fun j _ => e1 j, hkz, show ((t.toNat : ℕ) : ℤ) = t from Int.toNat_of_nonneg ht0,
    one_mul, add_comm]

/-- **`f = R₂`**: the `α`-component of `r₀ = B⁻¹ b_t` is minus the coefficient of `G` at `c_B(α)`. -/
theorem inv_mulVec_apply_eq_neg_coeff (P G : K[X]) (hG : G.coeff 0 ≠ 0) (ξ cB : ι → ℤ) (t : ℤ)
    (hcB : Function.Injective cB) (ht : ∀ j, cB j ≠ t) (hcB0 : ∀ j, 0 ≤ cB j) (ht0 : 0 ≤ t)
    (hξ0 : ∀ i, 0 ≤ ξ i) (hGt : G.coeff t.toNat = 1)
    (hsupp : ∀ y : ℕ, G.coeff y ≠ 0 → (y : ℤ) = t ∨ ∃ j, cB j = y)
    (hP : ∀ i, P.coeff (ξ i).toNat = 0)
    (hB : IsUnit (jtLab (denseAlphabet P G) ξ cB).det) (α : ι) :
    ((jtLab (denseAlphabet P G) ξ cB)⁻¹ *ᵥ fun i => denseAlphabet P G (ξ i - t)) α =
      -G.coeff (cB α).toNat := by
  have := congrFun (solution_of_dense_chart P G hG ξ cB t hcB ht hcB0 ht0 hξ0 hGt hsupp hP hB) α
  simp only [Pi.neg_apply] at this
  rw [this, neg_neg]

end Dense

end SkewRibbonRecognition
