/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-ribbon-clock/lean/SkewRibbonClock/Core/Mcoef.lean (the mixed-derivative route to the repetition and descent steps; reused unchanged)
import SkewRibbonClock.Core.Setting

/-!
# Calculus of mixed coefficients

Formalizes `shields-2026-skew-ribbon-clock.tex`, section `sec:support` (the mixed derivative at
zero of a product and of a multiple of a coordinate).

`mcoef P I` is the coefficient of the squarefree monomial `∏_{i ∈ I} v_i`.  It is additive, and
satisfies the Leibniz rule over the splittings of `I` (`mcoef_mul`) and the rule for a
coordinate factor (`mcoef_X_mul`).  Sorry-free.
-/

namespace SkewRibbonClock

open SkewRibbonCoarsenings MvPolynomial Finset

theorem mcoef_add (P Q : VRing) (I : Finset ℕ) : mcoef (P + Q) I = mcoef P I + mcoef Q I :=
  coeff_add' P Q _

theorem mcoef_sum {ι : Type*} (s : Finset ι) (f : ι → VRing) (I : Finset ℕ) :
    mcoef (∑ i ∈ s, f i) I = ∑ i ∈ s, mcoef (f i) I := by
  unfold mcoef
  exact coeff_sum s f _

theorem mcoef_zero (I : Finset ℕ) : mcoef (0 : VRing) I = 0 := by
  simp [mcoef]

theorem mcoef_C_mul (c : ℤ) (P : VRing) (I : Finset ℕ) : mcoef (C c * P) I = c * mcoef P I := by
  unfold mcoef
  exact coeff_C_mul _ _ _

/-- A coordinate factor: `∂_{v_j}` followed by evaluation at zero. -/
theorem mcoef_X_mul (j : ℕ) (P : VRing) (I : Finset ℕ) :
    mcoef (X j * P) I = if j ∈ I then mcoef P (I.erase j) else 0 := by
  unfold mcoef
  rw [coeff_X_mul']
  by_cases hj : j ∈ I
  · rw [if_pos (mem_support_sqf.mpr hj), if_pos hj, sqf_sub_single hj]
  · rw [if_neg (fun h => hj (mem_support_sqf.mp h)), if_neg hj]

theorem sqf_union_sdiff {I J : Finset ℕ} (h : J ⊆ I) : sqf J + sqf (I \ J) = sqf I := by
  ext x
  rw [Finsupp.add_apply, sqf_apply, sqf_apply, sqf_apply]
  by_cases hxJ : x ∈ J
  · simp [hxJ, h hxJ]
  · by_cases hxI : x ∈ I <;> simp [hxJ, hxI]

theorem sqf_le_one (I : Finset ℕ) (x : ℕ) : sqf I x ≤ 1 := by
  rw [sqf_apply]; split_ifs <;> simp

/-- The Leibniz rule for mixed coefficients: the coefficient of `∏_{i ∈ I} v_i` in a product is
the sum over the splittings `I = J ⊔ (I ∖ J)` of the product of the coefficients. -/
theorem mcoef_mul (P Q : VRing) (I : Finset ℕ) :
    mcoef (P * Q) I = ∑ J ∈ I.powerset, mcoef P J * mcoef Q (I \ J) := by
  unfold mcoef
  rw [coeff_mul]
  refine Finset.sum_nbij' (fun x => x.1.support) (fun J => (sqf J, sqf (I \ J))) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [Finset.mem_powerset]
    intro i hi
    have h1 : x.1 i ≤ sqf I i := by
      rw [← hx]; simp
    have h2 : 0 < x.1 i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    have h3 : 0 < sqf I i := lt_of_lt_of_le h2 h1
    exact mem_support_sqf.mp (Finsupp.mem_support_iff.mpr h3.ne')
  · intro J hJ
    rw [Finset.mem_powerset] at hJ
    rw [Finset.HasAntidiagonal.mem_antidiagonal]
    exact sqf_union_sdiff hJ
  · intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have h1 : x.1 = sqf x.1.support := by
      ext i
      rw [sqf_apply]
      have hle : x.1 i ≤ sqf I i := by rw [← hx]; simp
      have hle1 := sqf_le_one I i
      by_cases hi : i ∈ x.1.support
      · rw [if_pos hi]
        have := Finsupp.mem_support_iff.mp hi
        omega
      · rw [if_neg hi]
        simpa using hi
    have h2 : x.2 = sqf (I \ x.1.support) := by
      have hsub : x.1.support ⊆ I := by
        intro i hi
        have h1' : x.1 i ≤ sqf I i := by rw [← hx]; simp
        have h2' : 0 < x.1 i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
        exact mem_support_sqf.mp (Finsupp.mem_support_iff.mpr (lt_of_lt_of_le h2' h1').ne')
      have h3 := sqf_union_sdiff hsub
      rw [← h1] at h3
      rw [← hx] at h3
      exact (add_left_cancel h3).symm
    exact Prod.ext h1.symm h2.symm
  · intro J hJ
    ext i
    exact mem_support_sqf
  · intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have h1 : x.1 = sqf x.1.support := by
      ext i
      rw [sqf_apply]
      have hle : x.1 i ≤ sqf I i := by rw [← hx]; simp
      have hle1 := sqf_le_one I i
      by_cases hi : i ∈ x.1.support
      · rw [if_pos hi]
        have := Finsupp.mem_support_iff.mp hi
        omega
      · rw [if_neg hi]
        simpa using hi
    have hsub : x.1.support ⊆ I := by
      intro i hi
      have h1' : x.1 i ≤ sqf I i := by rw [← hx]; simp
      have h2' : 0 < x.1 i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
      exact mem_support_sqf.mp (Finsupp.mem_support_iff.mpr (lt_of_lt_of_le h2' h1').ne')
    have h3 := sqf_union_sdiff hsub
    rw [← h1, ← hx] at h3
    have h2 : x.2 = sqf (I \ x.1.support) := (add_left_cancel h3).symm
    rw [← h1, ← h2]

end SkewRibbonClock
