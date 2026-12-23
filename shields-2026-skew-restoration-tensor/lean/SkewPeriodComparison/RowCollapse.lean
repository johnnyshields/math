-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/RowCollapse.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/RowCollapse.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/RowCollapse.lean (dependency closure of the cell admission)
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Row collapse of a weighted polynomial

Formalizes `shields-2026-skew-period-comparison.tex`, «Residue exclusions and smaller ribbon
probes» (`sec:older-cells`, `lem:row-collapse`, the degree clause).
A polynomial `R` in variables `M_j` of weight `j`, homogeneous of weight `n`, specializes under
`M_j ↦ f ^ j v ^ (j - 1)` to `f ^ n Q_R(v)` with `deg Q_R ≤ n - 1`, and the coefficient of
`v ^ (n - 1)` is the coefficient of the length-one monomial `M_n`; the two-row identities of the
lemma are not covered here.

Sorry-free.
-/

namespace SkewPeriodComparison

open MvPolynomial Polynomial Finsupp

variable {K : Type*} [CommRing K]

/-- The weight `j` of the variable `M_j`. -/
abbrev rowWeight : ℕ+ → ℕ := fun j => (j : ℕ)

/-- The exponent `j - 1` of `v` in the image of `M_j`. -/
abbrev rowShift : ℕ+ → ℕ := fun j => (j : ℕ) - 1

/-- The polynomial `Q_R` of `lem:row-collapse`: the image of `R` under `M_j ↦ X ^ (j - 1)`. -/
noncomputable def rowCollapse (R : MvPolynomial ℕ+ K) : K[X] :=
  MvPolynomial.aeval (fun j : ℕ+ => (Polynomial.X : K[X]) ^ ((j : ℕ) - 1)) R

/-- The weight of a monomial is its ordinary length plus its `v`-exponent. -/
theorem weight_eq_degree_add_shift (d : ℕ+ →₀ ℕ) :
    weight rowWeight d = degree d + weight rowShift d := by
  simp only [weight_apply, degree_apply, Finsupp.sum, smul_eq_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero j.ne_zero
  simp only [rowWeight, rowShift, hm, Nat.succ_sub_one, Nat.succ_eq_add_one]
  ring

/-- A monomial `d` specializes to `f ^ (weight d) * v ^ (weight d - |d|)`. -/
theorem prod_rowSpecialize {S : Type*} [CommSemiring S] (f v : S) (d : ℕ+ →₀ ℕ) :
    (d.prod fun j k => (f ^ (j : ℕ) * v ^ ((j : ℕ) - 1)) ^ k) =
      f ^ weight rowWeight d * v ^ weight rowShift d := by
  simp only [Finsupp.prod, weight_apply, Finsupp.sum, smul_eq_mul, mul_pow, ← pow_mul,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, rowWeight, rowShift]
  congr 2 <;> exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem rowCollapse_eq_sum (R : MvPolynomial ℕ+ K) :
    rowCollapse R = ∑ d ∈ R.support, Polynomial.monomial (weight rowShift d) (R.coeff d) := by
  conv_lhs => rw [rowCollapse, R.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  have h := prod_rowSpecialize (1 : K[X]) Polynomial.X d
  simp only [one_pow, one_mul] at h
  rw [MvPolynomial.aeval_monomial, h, Polynomial.algebraMap_eq,
    Polynomial.C_mul_X_pow_eq_monomial]

variable {R : MvPolynomial ℕ+ K} {n : ℕ+}

/-- A monomial of positive weight `n` has `v`-exponent `n - |d|` with `1 ≤ |d| ≤ n`. -/
theorem shift_eq_of_weight {d : ℕ+ →₀ ℕ} (hd : weight rowWeight d = n) :
    weight rowShift d = (n : ℕ) - degree d ∧ 1 ≤ degree d ∧ degree d ≤ (n : ℕ) := by
  have h := weight_eq_degree_add_shift d
  refine ⟨by omega, Nat.one_le_iff_ne_zero.mpr fun h0 => ?_, by omega⟩
  rw [degree_eq_zero_iff] at h0
  subst h0
  simp only [map_zero] at hd
  exact n.ne_zero hd.symm

/-- `lem:row-collapse`: under `M_j ↦ f ^ j v ^ (j - 1)` the residue of `R` is `f ^ n Q_R(v)`. -/
theorem rowCollapse_specialize (hR : R.IsWeightedHomogeneous rowWeight (n : ℕ))
    {S : Type*} [CommRing S] [Algebra K S] (f v : S) :
    MvPolynomial.aeval (fun j : ℕ+ => f ^ (j : ℕ) * v ^ ((j : ℕ) - 1)) R =
      f ^ (n : ℕ) * Polynomial.aeval v (rowCollapse R) := by
  conv_lhs => rw [R.as_sum]
  rw [rowCollapse_eq_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [MvPolynomial.aeval_monomial, prod_rowSpecialize, Polynomial.aeval_monomial,
    hR (MvPolynomial.mem_support_iff.mp hd)]
  ring

/-- `lem:row-collapse`: `deg Q_R ≤ n - 1`. -/
theorem rowCollapse_natDegree_le (hR : R.IsWeightedHomogeneous rowWeight (n : ℕ)) :
    (rowCollapse R).natDegree ≤ (n : ℕ) - 1 := by
  rw [rowCollapse_eq_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  obtain ⟨h1, h2, -⟩ := shift_eq_of_weight (hR (MvPolynomial.mem_support_iff.mp hd))
  exact (Polynomial.natDegree_monomial_le _).trans (by omega)

/-- Only `M_n` has length one: the `v ^ (n - 1)` coefficient of `Q_R` is `[M_n] R`. -/
theorem rowCollapse_coeff_top (hR : R.IsWeightedHomogeneous rowWeight (n : ℕ)) :
    (rowCollapse R).coeff ((n : ℕ) - 1) = R.coeff (Finsupp.single n 1) := by
  rw [rowCollapse_eq_sum, Polynomial.finsetSum_coeff]
  have key : ∀ d ∈ R.support,
      (Polynomial.monomial (weight rowShift d) (R.coeff d)).coeff ((n : ℕ) - 1) =
        if d = Finsupp.single n 1 then R.coeff d else 0 := by
    intro d hd
    have hw := hR (MvPolynomial.mem_support_iff.mp hd)
    obtain ⟨h1, h2, h3⟩ := shift_eq_of_weight hw
    rw [Polynomial.coeff_monomial]
    by_cases hs : d = Finsupp.single n 1
    · subst hs
      simp [h1]
    · simp only [hs, ↓reduceIte, ite_eq_right_iff]
      intro he
      exfalso
      have hdeg : degree d = 1 := by omega
      have hmem : d ∈ {d : ℕ+ →₀ ℕ | d.degree = 1} := hdeg
      rw [← range_single_one] at hmem
      obtain ⟨a, rfl⟩ := hmem
      rw [weight_single, smul_eq_mul, one_mul] at hw
      exact hs (by rw [show a = n from PNat.coe_injective hw])
  rw [Finset.sum_congr rfl key, Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · exact (MvPolynomial.notMem_support_iff.mp hm).symm

/-- `lem:row-collapse`: if `[M_n] R ≠ 0` then `deg Q_R = n - 1`. -/
theorem rowCollapse_natDegree (hR : R.IsWeightedHomogeneous rowWeight (n : ℕ))
    (hc : R.coeff (Finsupp.single n 1) ≠ 0) :
    (rowCollapse R).natDegree = (n : ℕ) - 1 :=
  le_antisymm (rowCollapse_natDegree_le hR)
    (Polynomial.le_natDegree_of_ne_zero (by rwa [rowCollapse_coeff_top hR]))

end SkewPeriodComparison
