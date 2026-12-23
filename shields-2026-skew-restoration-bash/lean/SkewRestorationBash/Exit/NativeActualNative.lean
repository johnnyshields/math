/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.NativeExtRealize

/-!
# The native recurrence for the actual coefficients

For a connected parent `H` whose band labels at the grids `1 ≤ j < k` are native, that is
`Φ` or `M` according to a word `ε`, the coefficients of `V = (1 - C^M) U` with `U` the grid series of
the actual forward coframe obey `v₀ = 1` and `v_j = ε_j ∑_{i<j} Γ_{j-i} v_i` for `1 ≤ j < k`, where
`Γ = (1 - C^M)⁻¹ (C^Φ - C^M)` (`actual_native_recurrence`; `a7kernels:recurrence`).

Sorry-free.
-/

namespace SkewRestorationBash

namespace Recurrence

open SkewGluing SkewRibbonPeriod SkewRibbonPeriod.Response SkewAreaInduction PeriodBand BandUnion PowerSeries

theorem gridU_congr (p : ℕ) (h γ : ℕ → LamK) (lab lab' : ℕ → Band) :
    ∀ j, (∀ m, 1 ≤ m → m ≤ j → lab m = lab' m) → gridU p h γ lab j = gridU p h γ lab' j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hlab
    cases j with
    | zero => simp [gridU]
    | succ j =>
      rw [gridU_succ, gridU_succ]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr' := Finset.mem_range.mp hr
      rw [ih r (by omega) (fun m hm1 hmr => hlab m hm1 (by omega)), hlab (j + 1) (by omega) le_rfl]

/-- **The native-word recurrence for the actual coefficients** (`a7kernels:recurrence`). -/
theorem actual_native_recurrence {p k : ℕ} (hp : 0 < p) {H : Diagram} (hD : IsConnectedSkew H)
    (hadm : BandsAdmitted p H k) (hk : 0 < k) {N0 : ℕ}
    (hN : (cellProfile H).2.xi 0 = ((N0 + 1 : ℕ) : ℤ)) (hkN : k * p ≤ N0 + 1)
    (labΦ labM : Band) (w : ℕ → Bool)
    (hnat : ∀ j, 1 ≤ j → j < k → labelOf p H j = if w j then labΦ else labM) :
    coeff 0 ((1 - kernSeries p iotaLetters (actualBase hp hadm hk) labM) * actualGrid p H) = 1 ∧
      ∀ j, 1 ≤ j → j < k →
        coeff j ((1 - kernSeries p iotaLetters (actualBase hp hadm hk) labM) * actualGrid p H) =
          (if w j then 1 else 0) * ∑ i ∈ Finset.range j,
            coeff (j - i) (PowerSeries.inv (1 - kernSeries p iotaLetters (actualBase hp hadm hk) labM) *
              (kernSeries p iotaLetters (actualBase hp hadm hk) labΦ -
                kernSeries p iotaLetters (actualBase hp hadm hk) labM)) *
              coeff i ((1 - kernSeries p iotaLetters (actualBase hp hadm hk) labM) *
                actualGrid p H) := by
  set γ := actualBase hp hadm hk with hγ
  set CΦ := kernSeries p iotaLetters γ labΦ
  set CM := kernSeries p iotaLetters γ labM
  set lab' : ℕ → Band := fun j => if w j then labΦ else labM with hlab'
  set U' := gridSeries p iotaLetters γ lab' with hU'
  have hnative := grid_series_native_recurrence p iotaLetters γ labΦ labM w
  simp only at hnative
  have hCM0 : constantCoeff CM = 0 := kernSeries_const _ _ _ _
  -- the coefficients of the actual grid series agree with those of `U'` below `k`
  have hu : ∀ i, i < k → coeff i (actualGrid p H) = coeff i U' := by
    intro i hi
    have e1 : coeff i (actualGrid p H) =
        gridU p iotaLetters γ (labelOf p H) i := by
      simp only [actualGrid, coeff_mk]
      exact actual_u_eq_gridU hp hD hadm hk hN hkN hi
    rw [e1]
    simp only [hU', gridSeries, coeff_mk]
    refine gridU_congr p _ _ _ _ i fun m hm1 hmi => ?_
    rw [hnat m hm1 (by omega)]
  have hv : ∀ j, j < k → coeff j ((1 - CM) * actualGrid p H) = coeff j ((1 - CM) * U') := by
    intro j hj
    rw [sub_mul, one_mul, sub_mul, one_mul, map_sub, map_sub, coeff_mul_range _ _ hCM0 j,
      coeff_mul_range _ _ hCM0 j, hu j hj]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hu i (by have := Finset.mem_range.mp hi; omega)]
  have hn0 : coeff 0 ((1 - CM) * U') = 1 := hnative.1
  have hnr : ∀ j, 1 ≤ j → coeff j ((1 - CM) * U') = (if w j then (1 : LamK) else 0) *
      ∑ i ∈ Finset.range j, coeff (j - i) (PowerSeries.inv (1 - CM) * (CΦ - CM)) *
        coeff i ((1 - CM) * U') := fun j hj => hnative.2 j hj
  refine ⟨?_, fun j hj1 hjk => ?_⟩
  · rw [hv 0 hk]; exact hn0
  · rw [hv j hjk, hnr j hj1]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hv i (by have := Finset.mem_range.mp hi; omega)]

end Recurrence

end SkewRestorationBash
