/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.Statements

/-!
# Non-vacuity of the statements of `sec:cell`

Instances over `ℚ` of the hypothesis structures `FreeRun` and `StartVariation` (the zero
deviations, respectively the zero heads with the zero derivation), showing that their fields are
consistent, and the conclusion of `lem_free_stop` on the first.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open PowerSeries Matrix SkewRestorationClock.Operators

theorem rm_zero_left {K : Type*} [Field K] {w : ℕ} (b : Fin (w + 1) → K) :
    rm (0 : Fin (w + 1) → K) b = 0 := by
  have : ofVec w (0 : Fin (w + 1) → K) = 0 := by
    ext n
    by_cases h : n < w + 1
    · simp [coeff_ofVec_of_lt _ h]
    · simp [coeff_ofVec_of_not_lt _ h]
  have h2 : mulMat w (0 : K⟦X⟧) = 0 := by
    ext i j
    simp [mulMat_apply]
  simp [rm, this, h2]

/-- A `FreeRun` over `ℚ` with `w = 2`, `d = 1`, `c = 1`, `k = 2`, `r = 1`, and zero deviations. -/
noncomputable def freeRunExample : FreeRun ℚ 2 1 1 2 where
  D := Matrix.of ![![0, 0, 0], ![0, 0, -1], ![0, 0, 0]]
  X := fun _ => 0
  r := 1
  rj := fun _ => 0
  hcd := rfl
  hc := le_rfl
  hk := by norm_num
  hr := one_ne_zero
  pivot_low := by
    intro i hi
    have : i = 0 := Fin.ext (by simpa using hi)
    subst this
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, mono]
  pivot_val := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, mono]
  zero_Du := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, mono]
  zero_Xu := by simp
  order_X := by
    intro j _ _ i _
    simp
  rj_zero := fun _ => rfl
  edge := by
    intro j _ _
    simp only [freeEdge, Matrix.zero_mulVec, rm_zero_left, smul_zero, add_zero,
      Matrix.mulVec_zero, sub_self]
    exact inKe_zero
  stop := by simp

example : (freeRunExample.X 1 *ᵥ mono 2 2) ⟨1, by omega⟩ = 0 := lem_free_stop freeRunExample

/-- The zero heads on `R` for `W = 1`. -/
noncomputable def zeroHeads (w : ℕ) : EndHeads ℚ w (1 : ℚ⟦X⟧) where
  A := fun _ => 0
  T := fun _ => 0
  turn := fun σ => by simp [adj]
  paired := fun x _ => by simpa using inKe_zero

/-- A `StartVariation` for the zero heads, the zero derivation, `ℓ = 0` and `b = 0`. -/
noncomputable def startVariationExample (w : ℕ) (u : Fin (w + 1) → ℚ) :
    StartVariation (zeroHeads w) u where
  D := 0
  χ := 1
  ℓ := 0
  b := fun _ => 0
  χ_ne := one_ne_zero
  fix_χ := by simp
  fix_u := fun i => by simp
  fix_A := fun σ i j => by simp
  fix_T := fun σ i j => by simp
  fix_ρ := fun i => by simp
  fix_G := fun i j => by simp
  dot_b := fun σ => by
    funext i
    simp [dv, zeroHeads, EndHeads.Δ, readRow, rowOf]
  sum_AQ := fun x => by
    simpa [zeroHeads, EndHeads.Δ] using inKe_zero
  const := fun x _ => by
    have : ∀ v : Fin (w + 1) → ℚ, dv (0 : Derivation ℤ ℚ ℚ) v = 0 := fun v => by
      funext i; simp [dv]
    rw [this]
    exact inKe_zero

end SkewRestorationClock.Cell
