/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Grid.Extension

/-!
# A witness for the hypotheses of `lem:extension`

The smallest instance in which every hypothesis of `lem_extension_core` holds with a nontrivial
pitch: `p = 2`, `a = 1`, `l = 0`, `w = 1`, phases `s = t = 0`, heat series `H = 1`, the empty
selection of the degree-three square over `ℚ` (so `L = 0`, `U = 1`) and the trial `uT = 1`.  The
head `J_1 = [2, 3]` is neutral (`Y_c = X_c = ∅`): its first port, the `U` coefficient at `2`, is a
hole and its second port, the `V` coefficient at `2`, is not; the remaining hole at `3` persists
under the shifts by `2`.  The coarse series are `c = lc = 1` with `a₀ = b₀ = 1`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewRestorationClock.Operators PowerSeries Matrix Finset

/-- The empty selection of the degree-three square of `H = 1` has the zero padded inverse. -/
theorem witness_paddedInverse :
    IsPaddedInverse (mulMat 3 (1 : ℚ⟦X⟧)) (0 : Matrix (Fin 4) (Fin 4) ℚ) ∅ ∅ where
  row_eq_zero _ _ _ := rfl
  col_eq_zero _ _ _ := rfl
  left _ hc := absurd hc (Finset.notMem_empty _)
  right _ hi := absurd hi (Finset.notMem_empty _)

/-- The trial strip data of the witness. -/
theorem witness_shape :
    StripShape (1 : ℚ⟦X⟧) (1 : ℚ⟦X⟧) (holeAt (m := 3) ∅ ∅) 2 0 0 1 0 1 false true ∅ ∅
      (1 : ℚ⟦X⟧) (1 : ℚ⟦X⟧) 1 1 where
  port₁ b _ := by
    simp [gain, coeff_one]
  port₂ b _ := by
    simp [gain, coeff_one]
  hole₁ j hj := by
    have : j = 0 := by omega
    subst this
    simp [holeAt]
  hole₂ j hj := by
    have : j = 0 := by omega
    subst this
    simp [holeAt]
  fixed τ k hk1 hk2 hh h1 h2 i hi := by
    cases τ
    · have hk3 : k = 3 := by
        by_contra hne
        have : k = 2 := by omega
        exact h1 0 le_rfl ⟨rfl, by simp [this]⟩
      subst hk3
      have : i ≤ 1 := by omega
      interval_cases i <;> simp [gain, coeff_one]
    · obtain ⟨h, hI⟩ := hh
      exact absurd hI (Finset.notMem_empty _)

theorem witness_unitU : unitU 3 (0 : Matrix (Fin 4) (Fin 4) ℚ) (1 : ℚ⟦X⟧) = 1 := by
  ext n
  simp only [unitU, Matrix.zero_mulVec, map_sub]
  by_cases hn : n < 4
  · rw [coeff_ofVec_of_lt _ hn]; simp
  · rw [coeff_ofVec_of_not_lt _ hn]; simp

/-- **The hypotheses of `lem_extension_core` are satisfiable** with `p = 2`: the witness instance
satisfies all of them, and the conclusion is the ratio `1` gridded through degree `3`. -/
theorem witness_extension :
    GriddedBelow 2 ((1 + 0) * 2 + 1 + 1) ((unitU 3 (0 : Matrix (Fin 4) (Fin 4) ℚ) (1 : ℚ⟦X⟧)) *
      (1 : ℚ⟦X⟧)⁻¹) := by
  refine lem_extension_core (H := (1 : ℚ⟦X⟧)) (C := ∅) (I := ∅) (L := 0) (by norm_num)
    (a := 1) (l := 0) (w := 1) (s := 0) (t := 0) (by norm_num) (by norm_num) (by norm_num)
    witness_paddedInverse (Finset.notMem_empty _) (by norm_num) ?_ (by simp)
    (Yc := ∅) (Xc := ∅) (c := 1) (lc := 1) (a₀ := 1) (b₀ := 1) rfl ?_ (by simp) witness_shape ?_
  · intro k l hk hl
    simp [Operators.ext]
  · intro z z' _
    exact Subsingleton.elim _ _
  · intro k hk hd
    rw [witness_unitU]
    simp only [inv_one, mul_one, coeff_one]
    have hk' : k ≠ 0 := fun h => hd (h ▸ dvd_zero 2)
    simp [hk']

end SkewRestorationClock.Grid
