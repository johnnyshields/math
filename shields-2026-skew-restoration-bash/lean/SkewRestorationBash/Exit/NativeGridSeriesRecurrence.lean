/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.NativeGridSeries

/-!
# The native-word recurrence for the actual series of an exterior

The series `U = ∑ u_j x^j` of an exterior (`gridU`) has the label kernels `C^λ` as the kernels
acting on its earlier coefficients (by construction of `gridU`), and it is the series of the
actual weak coframe of the exterior: the coefficient of any weak coframe at the grid seat `j p` is
`u_j` (`weakCoframe_grid_coeff`), given that the board equations have a unique solution.  The
recurrence of `native_recurrence` then holds for the actual series, with `C^Φ` and `C^M` the
kernels of the two labels of a native word.

Sorry-free.
-/

namespace SkewRestorationBash

namespace Recurrence

open PowerSeries

variable {F : Type*} [Field F]

/-- The kernel of a label as a power series in the grid variable, with zero constant term. -/
noncomputable def kernSeries (p : ℕ) (h γ : ℕ → F) (b : Band) : PowerSeries F :=
  PowerSeries.mk fun n => if n = 0 then 0 else kern p h γ b n

/-- The actual series of the exterior. -/
noncomputable def gridSeries (p : ℕ) (h γ : ℕ → F) (lab : ℕ → Band) : PowerSeries F :=
  PowerSeries.mk (gridU p h γ lab)

theorem kernSeries_const (p : ℕ) (h γ : ℕ → F) (b : Band) :
    constantCoeff (kernSeries p h γ b) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [kernSeries]

/-- The coefficients of the series obey the kernel of the label at each grid. -/
theorem gridSeries_recurrence (p : ℕ) (h γ : ℕ → F) (lab : ℕ → Band) (j : ℕ) (hj : 1 ≤ j) :
    coeff j (gridSeries p h γ lab) = ∑ i ∈ Finset.range j,
      coeff (j - i) (kernSeries p h γ (lab j)) * coeff i (gridSeries p h γ lab) := by
  obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  simp only [gridSeries, coeff_mk, kernSeries]
  rw [gridU_succ]
  refine Finset.sum_congr rfl fun i hi => ?_
  have := Finset.mem_range.mp hi
  rw [if_neg (by omega)]

/-- **The native-word recurrence for the actual series.**  For the labels `Φ` and `M` and a native
word `ε`, the exterior whose band `j` carries the label of `ε_j` has the series obeying
`v₀ = 1`, `v_j = ε_j ∑_{i<j} Γ_{j-i} v_i` for `V = (1 - C^M) U` and `Γ = (1 - C^M)⁻¹ (C^Φ - C^M)`. -/
theorem grid_series_native_recurrence (p : ℕ) (h γ : ℕ → F) (labΦ labM : Band) (w : ℕ → Bool) :
    let lab : ℕ → Band := fun j => if w j then labΦ else labM
    let CΦ := kernSeries p h γ labΦ
    let CM := kernSeries p h γ labM
    let U := gridSeries p h γ lab
    coeff 0 ((1 - CM) * U) = 1 ∧
      ∀ j, 1 ≤ j → coeff j ((1 - CM) * U) =
        (if w j then 1 else 0) * ∑ i ∈ Finset.range j,
          coeff (j - i) (PowerSeries.inv (1 - CM) * (CΦ - CM)) * coeff i ((1 - CM) * U) := by
  intro lab CΦ CM U
  have hΦ := kernSeries_const p h γ labΦ
  have hM := kernSeries_const p h γ labM
  have h1 : constantCoeff (1 - CM) ≠ 0 := by simp [CM, hM]
  have hA : PowerSeries.inv (1 - CM) * (1 - CM) = 1 := PowerSeries.inv_mul_cancel _ h1
  refine native_recurrence CΦ CM (PowerSeries.inv (1 - CM)) U w hΦ hM hA ?_ ?_
  · simp [U, gridSeries, gridU]
  · intro j hj
    rw [gridSeries_recurrence p h γ lab j hj]
    simp only [lab]
    split_ifs <;> rfl

section Coframe

variable {p k : ℕ} {I C : Finset ℕ} {lab : ℕ → Band} {h γ : ℕ → F}
  (hp : 0 < p) (hI : ∀ x ∈ I, x < p) (hC : ∀ x ∈ C, 0 < x ∧ x < p)
  (hγ : IsWeakCoframe h (extRows p I (fun _ => Band.absent) k)
    (extCols p C (fun _ => Band.absent) k) (k * p) γ)
  (hlab : ∀ j, 1 ≤ j → j < k → (lab j).Valid p I C)
  (hγq : ∀ q ∈ C, γ q ≠ 0) (hρq : ∀ q, q < p → q ∉ I → rhoOf h γ q ≠ 0) (hk : 0 < k)
  (huniq : ∀ G G' : ℕ → F, IsWeakCoframe h (extRows p I lab k) (extCols p C lab k) (k * p) G →
    IsWeakCoframe h (extRows p I lab k) (extCols p C lab k) (k * p) G' →
      ∀ c, c < k * p → G c = G' c)

include hp hI hC hγ hlab hγq hρq hk huniq

/-- **The actual coframe is the module series.**  Every weak coframe `G` of the exterior is
`γ · U(z^p)` below `k p`, and its coefficient at the grid seat `j p` is `u_j`. -/
theorem weakCoframe_eq_series (G : ℕ → F)
    (hG : IsWeakCoframe h (extRows p I lab k) (extCols p C lab k) (k * p) G) (c : ℕ)
    (hc : c < k * p) : G c = extSeries p k (gridU p h γ lab) γ c :=
  huniq G _ hG (extSeries_isWeakCoframe hp hI hC hγ hlab hγq hρq hk) c hc

theorem weakCoframe_grid_coeff (G : ℕ → F)
    (hG : IsWeakCoframe h (extRows p I lab k) (extCols p C lab k) (k * p) G) {j : ℕ} (hj : j < k) :
    G (j * p) = gridU p h γ lab j := by
  have hc : j * p < k * p := Nat.mul_lt_mul_of_pos_right hj hp
  rw [weakCoframe_eq_series hp hI hC hγ hlab hγq hρq hk huniq G hG _ hc]
  have := extSeries_eq (p := p) (k := k) (gridU p h γ lab) γ (j := j) (x := 0) hj hp
  rw [Nat.add_zero] at this
  rw [this, Finset.sum_range_succ]
  have h0 : ∑ m ∈ Finset.range j, gridU p h γ lab m * γ ((j - m) * p + 0) = 0 := by
    apply Finset.sum_eq_zero
    intro m hm
    have hm' := Finset.mem_range.mp hm
    have := gamma_zero hp hI hC hγ hlab hγq hρq hk (a := j - m) (x := 0) (by omega) hp
      (fun h0 => by have := hC 0 h0; omega) (by omega)
    rw [this, mul_zero]
  rw [h0, zero_add, Nat.sub_self, zero_mul, Nat.add_zero, hγ.zero, mul_one]

end Coframe

end Recurrence

end SkewRestorationBash
