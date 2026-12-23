-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/Filter/SourceSolutions.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/Filter/SourceSolutions.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/Filter/SourceSolutions.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.Filter.HighBridge

/-!
# The physical base and return solutions of the source

Formalizes `shields-2026-skew-ribbon-period.tex`, section "The complete scalar and its second
channel" (`sec:response`, `eq:base-residuals`, `eq:source-truncations`): the data `u⁰`, `ρ`, `v⁰`,
`ζ` consumed by `srcRL_nu_truncation` exist, and the two kernel conditions follow from the
balance of the two return windows.

* `kernel_trivial_of_card`: a block of an invertible matrix that vanishes off its columns and has
  as many rows as columns has trivial kernel.
* `srcU_base`, `srcU_return`, `srcV_base`, `srcV_return`: the source solutions `srcU`, `srcV`
  themselves solve the base and return systems, since the rows below a threshold see only the
  columns below it.
* `hkerR_of_card`, `hkerL_of_card`: the kernel conditions of `srcRL_nu_truncation`, from the
  equality of the number of rows and columns of the return window.
* `srcRL_nu_truncation_of_card`: `eq:source-truncations` for `R_S L_S` in `ν` form with every
  solution and kernel hypothesis discharged.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open SkewGluing HahnSeries Matrix Finset

section Kernel

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] (M : Matrix ι ι K)

/-- **A square block of an invertible matrix has trivial kernel.**  If the rows `P` vanish off the
columns `Q`, and there are as many rows `P` as columns `Q`, the block `(P, Q)` has trivial
kernel. -/
theorem kernel_trivial_of_card (hM : M.det ≠ 0) (P Q : ι → Prop) [DecidablePred P]
    [DecidablePred Q] (hz : ∀ i j, P i → ¬ Q j → M i j = 0)
    (hcard : Fintype.card {i // P i} = Fintype.card {j // Q j})
    (y : ι → K) (hy : ∀ i, P i → ∑ j ∈ univ.filter Q, M i j * y j = 0) :
    ∀ j, Q j → y j = 0 := by
  classical
  let e : {i // P i} ≃ {j // Q j} := Fintype.equivOfCardEq hcard
  refine kernel_trivial_of_det M P Q e ?_ y hy
  intro hd
  obtain ⟨x, hx0, hx⟩ := (Matrix.exists_vecMul_eq_zero_iff).mpr hd
  let x' : ι → K := fun i => if h : P i then x ⟨i, h⟩ else 0
  have h1 : x' ᵥ* M = 0 := by
    funext j
    simp only [vecMul, dotProduct, Pi.zero_apply]
    by_cases hj : Q j
    · have hb := congrFun hx (e.symm ⟨j, hj⟩)
      simp only [vecMul, dotProduct, of_apply, Pi.zero_apply, Equiv.apply_symm_apply] at hb
      rw [← hb]
      have hf : ∑ i, x' i * M i j = ∑ i ∈ univ.filter P, x' i * M i j := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : P i
        · simp [hi]
        · simp [x', hi]
      rw [hf, Finset.sum_subtype (univ.filter P) (p := P) (fun i => by simp)
        (fun i => x' i * M i j)]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [x', a.2]
    · refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hi : P i
      · rw [hz i j hi hj, mul_zero]
      · simp [x', hi]
  have h2 := eq_zero_of_vecMul_eq_zero hM h1
  apply hx0
  funext a
  have := congrFun h2 a
  simpa [x', a.2] using this

end Kernel

section Solutions

variable {n : ℕ} (I C : Fin n → ℤ) (N : ℤ)

/-- The source solution solves the base system of the rows and columns below `a`. -/
theorem srcU_base (hκ : (jtMatrix I C).det ≠ 0) (a : ℤ) (i : Fin n) (hi : I i < a) :
    ∑ j ∈ univ.filter (fun j => C j < a), srcMat I C i j * srcU I C j = srcB I i :=
  block_restrict (srcMat I C) (srcMat_mulVec_srcU I C hκ) (fun i => I i < a) (fun j => C j < a)
    (fun i j hi hj => srcMat_lower_zero I C a i j hi hj) i hi

/-- The source solution solves the return system on `[a, m]` against the base residual. -/
theorem srcU_return (hκ : (jtMatrix I C).det ≠ 0) (a m : ℤ) (i : Fin n) (h1 : a ≤ I i)
    (h2 : I i ≤ m) :
    ∑ j ∈ univ.filter (fun j => C j ≤ m ∧ ¬ C j < a), srcMat I C i j * srcU I C j =
      srcB I i - ∑ j ∈ univ.filter (fun j => C j < a), srcMat I C i j * srcU I C j := by
  have h := block_restrict (srcMat I C) (srcMat_mulVec_srcU I C hκ) (fun i => I i ≤ m)
    (fun j => C j ≤ m) (fun i j hi hj => srcMat_lower_zero I C (m + 1) i j (by omega)
      (by omega)) i h2
  have e1 : univ.filter (fun j => C j ≤ m ∧ C j < a) = univ.filter (fun j => C j < a) := by
    ext j; simp only [mem_filter, mem_univ, true_and]
    exact ⟨And.right, fun h => ⟨by omega, h⟩⟩
  have hs := Finset.sum_filter_add_sum_filter_not (univ.filter fun j => C j ≤ m)
    (fun j => C j < a) (fun j => srcMat I C i j * srcU I C j)
  rw [Finset.filter_filter, Finset.filter_filter, e1] at hs
  rw [← h, ← hs]
  ring


/-- The source solution solves the left base system of the rows and columns above `N - a`. -/
theorem srcV_base (hκ : (jtMatrix I C).det ≠ 0) (a : ℤ) (j : Fin n) (hj : N - a < C j) :
    ∑ i ∈ univ.filter (fun i => N - a < I i), srcMat I C i j * srcV I C N i = srcW C N j := by
  have h := block_restrict (srcMat I C)ᵀ (srcMat_transpose_mulVec_srcV I C N hκ)
    (fun j => N - a < C j) (fun i => N - a < I i)
    (fun j i hj hi => by
      rw [transpose_apply, srcMat_apply, hh_of_neg (by omega), map_zero]) j hj
  simpa only [transpose_apply] using h

/-- The source solution solves the left return system on `[N - m, N - a]`. -/
theorem srcV_return (hκ : (jtMatrix I C).det ≠ 0) (a m : ℤ) (j : Fin n) (h1 : N - m ≤ C j)
    (h2 : C j ≤ N - a) :
    ∑ i ∈ univ.filter (fun i => N - m ≤ I i ∧ ¬ N - a < I i),
        srcMat I C i j * srcV I C N i =
      srcW C N j - ∑ i ∈ univ.filter (fun i => N - a < I i), srcMat I C i j * srcV I C N i := by
  have h := block_restrict (srcMat I C)ᵀ (srcMat_transpose_mulVec_srcV I C N hκ)
    (fun j => N - m ≤ C j) (fun i => N - m ≤ I i)
    (fun j i hj hi => by
      rw [transpose_apply, srcMat_apply, hh_of_neg (by omega), map_zero]) j h1
  simp only [transpose_apply] at h
  have e1 : univ.filter (fun i => N - m ≤ I i ∧ N - a < I i) =
      univ.filter (fun i => N - a < I i) := by
    ext i; simp only [mem_filter, mem_univ, true_and]
    exact ⟨And.right, fun h => ⟨by omega, h⟩⟩
  have hs := Finset.sum_filter_add_sum_filter_not (univ.filter fun i => N - m ≤ I i)
    (fun i => N - a < I i) (fun i => srcMat I C i j * srcV I C N i)
  rw [Finset.filter_filter, Finset.filter_filter, e1] at hs
  rw [← h, ← hs]
  ring

/-- **The kernel condition of the right return window**, from the equality of the number of rows
and columns of the window `I i ≤ m`, `C j ≤ m`. -/
theorem hkerR_of_card (hκ : (jtMatrix I C).det ≠ 0) (m : ℤ)
    (hcard : Fintype.card {i // I i ≤ m} = Fintype.card {j // C j ≤ m}) :
    ∀ y : Fin n → LamK, (∀ i, I i ≤ m →
      ∑ j ∈ univ.filter (fun j => C j ≤ m), srcMat I C i j * y j = 0) →
      ∀ j, C j ≤ m → y j = 0 := fun y hy =>
  kernel_trivial_of_card (srcMat I C) (srcMat_unit I C hκ).ne_zero (fun i => I i ≤ m) (fun j => C j ≤ m)
    (fun i j hi hj => srcMat_lower_zero I C (m + 1) i j (by omega) (by omega)) hcard y hy

/-- **The kernel condition of the left return window**, from the equality of the number of rows
and columns of the window `N - m ≤ I i`, `N - m ≤ C j`. -/
theorem hkerL_of_card (hκ : (jtMatrix I C).det ≠ 0) (m : ℤ)
    (hcard : Fintype.card {i // N - m ≤ I i} = Fintype.card {j // N - m ≤ C j}) :
    ∀ y : Fin n → LamK, (∀ j, N - m ≤ C j →
      ∑ i ∈ univ.filter (fun i => N - m ≤ I i), srcMat I C i j * y i = 0) →
      ∀ i, N - m ≤ I i → y i = 0 := fun y hy =>
  kernel_trivial_of_card (srcMat I C)ᵀ (by
      rw [Matrix.det_transpose]; exact (srcMat_unit I C hκ).ne_zero) (fun j => N - m ≤ C j) (fun i => N - m ≤ I i)
    (fun j i hj hi => by
      rw [transpose_apply, srcMat_apply, hh_of_neg (by omega), map_zero]) hcard.symm y
    (fun j hj => by simpa only [transpose_apply] using hy j hj)

/-- **`eq:source-truncations` for `R_S L_S` in `ν` form, with every solution and kernel
hypothesis discharged**: the base and return data are the source solutions `srcU`, `srcV`
themselves, and the kernel conditions follow from the balance of the two return windows. -/
theorem srcRL_nu_truncation_of_card (hκ : (jtMatrix I C).det ≠ 0) (hI : ∀ i, I i ≤ N)
    (a m : ℤ) (ha : 0 ≤ a) (ham : a ≤ m + 1) (hm2 : m < 2 * a)
    (hcardR : Fintype.card {i // I i ≤ m} = Fintype.card {j // C j ≤ m})
    (hcardL : Fintype.card {i // N - m ≤ I i} = Fintype.card {j // N - m ≤ C j})
    (k : ℕ) (hk : (k : ℤ) ≤ m) :
    (nuProduct I C N).coeff k =
      (let R₀ := 1 - ∑ j ∈ Finset.univ.filter (fun j => C j < a),
          Polynomial.C (nuScaleK (srcU I C j)) * Polynomial.X ^ (C j).toNat
       let Rt := ∑ j ∈ Finset.univ.filter (fun j => C j ≤ m ∧ ¬ C j < a),
          Polynomial.C (nuScaleK (srcU I C j)) * Polynomial.X ^ (C j).toNat
       let L₀ := 1 - ∑ i ∈ Finset.univ.filter (fun i => N - a < I i),
          Polynomial.C (nuScaleK (srcV I C N i)) * Polynomial.X ^ (N - I i).toNat
       let Lt := ∑ i ∈ Finset.univ.filter (fun i => N - m ≤ I i ∧ ¬ N - a < I i),
          Polynomial.C (nuScaleK (srcV I C N i)) * Polynomial.X ^ (N - I i).toNat
       R₀ * L₀ - Rt * L₀ - R₀ * Lt).coeff k :=
  srcRL_nu_truncation I C N hκ hI a m ha ham hm2 (hkerR_of_card I C hκ m hcardR)
    (srcU I C) (srcU I C) (fun i hi => srcU_base I C hκ a i hi)
    (fun i h1 h2 => srcU_return I C hκ a m i h1 h2) (hkerL_of_card I C N hκ m hcardL)
    (srcV I C N) (srcV I C N) (fun j hj => srcV_base I C N hκ a j hj)
    (fun j h1 h2 => srcV_return I C N hκ a m j h1 h2) k hk

end Solutions

end SkewRibbonPeriod.Response
