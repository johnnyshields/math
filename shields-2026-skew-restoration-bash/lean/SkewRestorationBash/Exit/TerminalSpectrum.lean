/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# The rank-one step of the terminal spectrum (`a12terminal:spectrum`)

The local coframe difference of a candidate terminal board is a vector of linear forms in the
independent coordinates of the effective input, each divisible by the nonzero linear form
`r V`.  A linear form divisible by a nonzero linear form is a constant multiple of it, so the
difference matrix is a column times the row `r` (`a12terminal:rank-one`).
-/

namespace SkewRestorationBash

open MvPolynomial

/-- The coefficient of the variable `X j` in a linear form. -/
theorem coeff_linearForm {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F] (M : ι → F)
    (j : ι) : (∑ i, C (M i) * (X i : MvPolynomial ι F)).coeff (Finsupp.single j 1) = M j := by
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, Finsupp.single_left_inj one_ne_zero]
  simp

/-- **Rank one.**  If each linear form `Σ_j M_{kj} X_j` is divisible by the nonzero linear form
`Σ_j r_j X_j` in the polynomial ring, then `M_{kj} = a_k r_j`. -/
theorem linearForm_divisible_rank_one {ι κ F : Type*} [Fintype ι] [DecidableEq ι] [Field F]
    (M : κ → ι → F) (r : ι → F) (hr : r ≠ 0) (p : κ → MvPolynomial ι F)
    (h : ∀ k, ∑ j, C (M k j) * (X j : MvPolynomial ι F) =
      p k * ∑ j, C (r j) * (X j : MvPolynomial ι F)) :
    ∃ a : κ → F, ∀ k j, M k j = a k * r j := by
  classical
  have hℓ0 : (∑ j, C (r j) * (X j : MvPolynomial ι F)) ≠ 0 := by
    obtain ⟨j, hj⟩ : ∃ j, r j ≠ 0 := by
      by_contra hn
      push Not at hn
      exact hr (funext hn)
    intro hz
    have := coeff_linearForm (F := F) r j
    rw [hz, AddMonoidAlgebra.coeff_zero] at this
    exact hj this.symm
  have hℓdeg : (∑ j, C (r j) * (X j : MvPolynomial ι F)).totalDegree = 1 := by
    apply le_antisymm
    · apply totalDegree_finsetSum_le
      intro j _
      calc (C (r j) * (X j : MvPolynomial ι F)).totalDegree
          ≤ (C (r j) : MvPolynomial ι F).totalDegree + (X j : MvPolynomial ι F).totalDegree :=
            totalDegree_mul _ _
        _ ≤ 0 + 1 := by
            gcongr
            · exact (totalDegree_C _).le
            · exact (totalDegree_X j).le
        _ = 1 := by norm_num
    · obtain ⟨j, hj⟩ : ∃ j, r j ≠ 0 := by
        by_contra hn
        push Not at hn
        exact hr (funext hn)
      have hc : (∑ i, C (r i) * (X i : MvPolynomial ι F)).coeff (Finsupp.single j 1) ≠ 0 := by
        rw [coeff_linearForm]; exact hj
      have := le_totalDegree (mem_support_iff.mpr hc)
      simpa using this
  refine ⟨fun k => if p k = 0 then 0 else (p k).coeff 0, fun k j => ?_⟩
  have hk := h k
  by_cases hp : p k = 0
  · rw [hp, zero_mul] at hk
    have := coeff_linearForm (M k) j
    rw [hk, AddMonoidAlgebra.coeff_zero] at this
    simp [hp, this.symm]
  · have hdeg : (p k).totalDegree = 0 := by
      have h1 : (∑ j, C (M k j) * (X j : MvPolynomial ι F)).totalDegree ≤ 1 := by
        apply totalDegree_finsetSum_le
        intro j _
        calc (C (M k j) * (X j : MvPolynomial ι F)).totalDegree
            ≤ (C (M k j) : MvPolynomial ι F).totalDegree +
              (X j : MvPolynomial ι F).totalDegree := totalDegree_mul _ _
          _ ≤ 0 + 1 := by
              gcongr
              · exact (totalDegree_C _).le
              · exact (totalDegree_X j).le
          _ = 1 := by norm_num
      rw [hk, totalDegree_mul_of_isDomain hp hℓ0, hℓdeg] at h1
      omega
    have hpC : p k = C ((p k).coeff 0) := by
      exact totalDegree_eq_zero_iff_eq_C.mp hdeg
    have h3 := coeff_linearForm (M k) j
    rw [hk, hpC, C_mul'] at h3
    have h2 : M k j = (p k).coeff 0 * r j := by
      rw [← h3]
      simp only [MvPolynomial.coeff_smul, smul_eq_mul, coeff_linearForm]
    simp [hp, h2]

end SkewRestorationBash
