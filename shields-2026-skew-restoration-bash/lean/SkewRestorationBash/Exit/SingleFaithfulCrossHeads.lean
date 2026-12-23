/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SingleFaithfulBridge
import SkewRestorationBash.Exit.SingleFaithfulAssemble

/-!
# The cross product of two heads lies below their span

For heads of span `v`, write `D_i = s_{B_i}` and `a_i = ∂_{h_v} D_i`.  The raw `h_v` occurs in `D_i`
to degree one with coefficient `a_i`, which does not involve `h_v`, so `a₀ D₁ - a₁ D₀` does not
involve `h_v` either, and no raw above `v` occurs in any of these polynomials.
-/

namespace SkewRestorationBash

namespace Bridge

open SkewGluing SkewRibbonPeriod.Response MvPolynomial Hprod

/-- Over `ℚ`, a polynomial with vanishing derivative in a variable does not involve it. -/
theorem notMem_vars_of_pderiv_eq_zero {σ : Type*} [DecidableEq σ] {X : MvPolynomial σ ℚ} {n : σ}
    (h : pderiv n X = 0) : n ∉ X.vars := by
  intro hn
  obtain ⟨m, hm, hmn⟩ := (MvPolynomial.mem_vars n).mp hn
  have hle : Finsupp.single n 1 ≤ m := Finsupp.single_le_iff.mpr (by
    have := Finsupp.mem_support_iff.mp hmn; omega)
  have hcoeff := MvPolynomial.coeff_pderiv (i := n) X (m - Finsupp.single n 1)
  rw [h, tsub_add_cancel_of_le hle] at hcoeff
  have h1 : X.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  have hz : X.coeff m * (((m - Finsupp.single n 1 : σ →₀ ℕ) n : ℚ) + 1) = 0 := by
    rw [← hcoeff]; simp
  have h2 : (((m - Finsupp.single n 1 : σ →₀ ℕ) n : ℚ) + 1) ≠ 0 := by positivity
  exact mul_ne_zero h1 h2 hz

/-- The cross product of two heads of one span does not involve any raw `h_d` with `d ≥ v`. -/
theorem cross_degreeOf_zero {a₀ a₁ D₀ D₁ : Lambda} (v : ℕ+) (d : ℕ+) (hdv : (v : ℕ) ≤ d)
    (hD₀ : D₀.vars ⊆ rawsBelow (v + 1)) (hD₁ : D₁.vars ⊆ rawsBelow (v + 1))
    (ha₀ : a₀.vars ⊆ rawsBelow v) (ha₁ : a₁.vars ⊆ rawsBelow v)
    (hd₀ : pderiv v D₀ = a₀) (hd₁ : pderiv v D₁ = a₁) :
    (a₀ * D₁ - a₁ * D₀).degreeOf d = 0 := by
  have hzero₀ : pderiv v a₀ = 0 :=
    pderiv_eq_zero_of_notMem_vars fun h => notMem_rawsBelow v v le_rfl (ha₀ h)
  have hzero₁ : pderiv v a₁ = 0 :=
    pderiv_eq_zero_of_notMem_vars fun h => notMem_rawsBelow v v le_rfl (ha₁ h)
  have hX : pderiv v (a₀ * D₁ - a₁ * D₀) = 0 := by
    rw [map_sub, Derivation.leibniz, Derivation.leibniz, hd₀, hd₁, hzero₀, hzero₁]
    simp only [smul_eq_mul, mul_zero, add_zero]
    ring
  have hsub : (a₀ * D₁ - a₁ * D₀).vars ⊆ rawsBelow ((v : ℕ) + 1) := by
    have hs : ∀ {p q : Lambda}, p.vars ⊆ rawsBelow ((v : ℕ) + 1) → q.vars ⊆ rawsBelow ((v : ℕ) + 1) →
        (p * q).vars ⊆ rawsBelow ((v : ℕ) + 1) := fun hp hq =>
      (MvPolynomial.vars_mul _ _).trans (Finset.union_subset hp hq)
    have hle : rawsBelow (v : ℕ) ⊆ rawsBelow ((v : ℕ) + 1) := by
      intro x hx
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image.mpr ⟨n, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1, by
        have := (Finset.mem_Icc.mp hn).2; omega⟩, rfl⟩
    refine Finset.Subset.trans (MvPolynomial.vars_sub_subset (a₀ * D₁)) (Finset.union_subset ?_ ?_)
    · exact hs (ha₀.trans hle) hD₁
    · exact hs (ha₁.trans hle) hD₀
  by_cases hd : d = v
  · subst hd
    exact Faithful.degreeOf_eq_zero_of_notMem_vars (notMem_vars_of_pderiv_eq_zero hX)
  · refine Faithful.degreeOf_eq_zero_of_notMem_vars fun hm => ?_
    exact notMem_rawsBelow d ((v : ℕ) + 1) (by
      have := PNat.coe_injective.ne hd; omega) (hsub hm)

end Bridge

end SkewRestorationBash
