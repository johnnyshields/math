/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/ZeroBlock.lean (spanning ribbon head inclusions)
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# A zero block forces a singular matrix

Formalizes the standard fact used for "feasible sorted minors" in
`shields-2026-skew-restoration-clock.tex`, «Collective generation on the pitch cycle»
(`sec:shifts`, `lem:order-two`): a square matrix with an `(a+1) × (m-a)` zero block (rows `≤ a`,
columns `≥ a`) has determinant zero.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open Matrix

theorem det_eq_zero_of_zero_block {K : Type*} [Field K] {m : ℕ} (N : Matrix (Fin m) (Fin m) K)
    (a : Fin m) (hz : ∀ u v : Fin m, u ≤ a → a ≤ v → N u v = 0) : N.det = 0 := by
  classical
  let f : ({u : Fin m // u ≤ a} → K) →ₗ[K] ({v : Fin m // v < a} → K) :=
    (Matrix.vecMulLinear (N.submatrix (Subtype.val : {u : Fin m // u ≤ a} → Fin m)
      (Subtype.val : {v : Fin m // v < a} → Fin m)))
  have h1 : Fintype.card {v : Fin m // v < a} = a := by
    rw [Fintype.card_congr (Equiv.subtypeEquivRight (q := fun x => x ∈ Finset.Iio a)
      (fun x => Finset.mem_Iio.symm)), Fintype.card_coe]
    exact Fin.card_Iio a
  have h2 : Fintype.card {u : Fin m // u ≤ a} = a + 1 := by
    rw [Fintype.card_congr (Equiv.subtypeEquivRight (q := fun x => x ∈ Finset.Iic a)
      (fun x => Finset.mem_Iic.symm)), Fintype.card_coe]
    exact Fin.card_Iic a
  have hcard : Module.finrank K ({v : Fin m // v < a} → K) <
      Module.finrank K ({u : Fin m // u ≤ a} → K) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, h1, h2]
    omega
  have hker := f.ker_ne_bot_of_finrank_lt hcard
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  rw [LinearMap.mem_ker] at hy
  let y' : Fin m → K := fun u => if h : u ≤ a then y ⟨u, h⟩ else 0
  have hy'ne : y' ≠ 0 := by
    intro h
    apply hy0
    funext u
    have := congrFun h u.1
    simpa [y', u.2] using this
  have hvec : y' ᵥ* N = 0 := by
    funext v
    simp only [vecMul, dotProduct, Pi.zero_apply]
    by_cases hv : v < a
    · have := congrFun hy ⟨v, hv⟩
      simp only [f, vecMulLinear_apply, vecMul, dotProduct, Pi.zero_apply, submatrix_apply] at this
      rw [← this]
      have h1 : ∑ u : Fin m, y' u * N u v = ∑ u ∈ Finset.univ.filter (· ≤ a), y' u * N u v := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun u _ hu => ?_
        have : ¬ u ≤ a := by simpa using hu
        simp [y', this]
      rw [h1, Finset.sum_subtype (Finset.univ.filter (· ≤ a)) (p := (· ≤ a)) (fun x => by simp)]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp [y', u.2]
    · refine Finset.sum_eq_zero fun u _ => ?_
      by_cases hu : u ≤ a
      · rw [hz u v hu (not_lt.mp hv), mul_zero]
      · simp [y', hu]
  exact Matrix.exists_vecMul_eq_zero_iff.mp ⟨y', hy'ne, hvec⟩

end SkewRestorationClock.Domino
