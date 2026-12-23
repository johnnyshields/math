/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# An invertible lower cap matrix has nonnegative suffix balance

If \(M\) is invertible and vanishes when the row position is below the column position, then for
every \(k\) there are at least as many rows at or above \(k\) as columns at or above \(k\): the
columns at or above \(k\) have all their support on those rows, and are independent.
-/

namespace SkewRestorationBash

open scoped Matrix

theorem sum_ite_subtype' {α K : Type*} [Fintype α] [AddCommMonoid K] (P : α → Prop)
    [DecidablePred P] (g : α → K) :
    ∑ a, (if P a then g a else 0) = ∑ x : {a // P a}, g x.val := by
  classical
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype (Finset.univ.filter P) (by simp) g

theorem suffix_balance_nonneg {I C K : Type*} [Fintype I] [Fintype C]
    [DecidableEq C] [Field K] (M : Matrix I C K) (N : Matrix C I K) (h2 : N * M = 1)
    (ρ : I → ℤ) (γ : C → ℤ) (hz : ∀ i j, ρ i < γ j → M i j = 0) (k : ℤ) :
    Fintype.card {j // k ≤ γ j} ≤ Fintype.card {i // k ≤ ρ i} := by
  classical
  let f : ({j // k ≤ γ j} → K) →ₗ[K] ({i // k ≤ ρ i} → K) :=
    Matrix.mulVecLin (M.submatrix (fun i : {i // k ≤ ρ i} => i.val)
      (fun j : {j // k ≤ γ j} => j.val))
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hx' : M.submatrix (fun i : {i // k ≤ ρ i} => i.val)
        (fun j : {j // k ≤ γ j} => j.val) *ᵥ x = 0 := hx
    let ext : C → K := fun j => if h : k ≤ γ j then x ⟨j, h⟩ else 0
    have hM : M *ᵥ ext = 0 := by
      funext r
      by_cases hr : k ≤ ρ r
      · have h0 := congrFun hx' ⟨r, hr⟩
        simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Pi.zero_apply] at h0 ⊢
        have e : ∑ a, M r a * ext a = ∑ a, (if k ≤ γ a then M r a * ext a else 0) :=
          Finset.sum_congr rfl fun a _ => by
            by_cases ha : k ≤ γ a
            · simp [ha]
            · simp [ha, ext]
        rw [e, sum_ite_subtype']
        rw [← h0]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [ext, j.property]
      · simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases hj : k ≤ γ j
        · rw [hz r j (by omega), zero_mul]
        · simp [ext, hj]
    have hext : ext = 0 := by
      have := congrArg (fun v => N *ᵥ v) hM
      simpa [Matrix.mulVec_mulVec, h2] using this
    funext j
    have := congrFun hext j.val
    simpa [ext, j.property] using this
  have := LinearMap.finrank_le_finrank_of_injective hinj
  simpa [Module.finrank_fintype_fun_eq_card] using this

end SkewRestorationBash
