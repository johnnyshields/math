/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Degree and shape under a grading

Formalizes `shields-2026-skew-period-comparison.tex`, «Residue exclusions and smaller ribbon
probes» (`sec:older-cells`, `lem:graded-degree`, `lem:grading-shape`), in the case where `Q` and
the specialized element are polynomials.
If a nonconstant `Q` composed with a nonconstant `v` is a monomial `c X ^ d`, then `deg Q ∣ d`,
and every root of `Q` in an algebraic closure is `v(0)`, so `Q = c' (X - v(0)) ^ deg Q`; no
hypothesis on the characteristic is needed.

Sorry-free.
-/

namespace SkewPeriodComparison

open Polynomial

variable {K : Type*} [Field K]

/-- `lem:graded-degree`, polynomial case: the degree of `Q` divides the weight `d`. -/
theorem graded_degree_dvd {Q v : K[X]} {c : K} {d : ℕ}
    (hcd : Q.comp v = C c * X ^ d) (hc : c ≠ 0) :
    Q.natDegree ∣ d := by
  have h := congrArg natDegree hcd
  rw [natDegree_comp, natDegree_C_mul_X_pow d c hc] at h
  exact ⟨v.natDegree, h.symm⟩

/-- `lem:grading-shape`, polynomial case, explicit form: `Q` is its leading coefficient times
a power of the single linear factor `X - v(0)`. -/
theorem grading_shape_eq {Q v : K[X]} {c : K} {d : ℕ}
    (hv : 0 < v.natDegree) (hcd : Q.comp v = C c * X ^ d) (hc : c ≠ 0) :
    Q = C Q.leadingCoeff * (X - C (v.eval 0)) ^ Q.natDegree := by
  set L := AlgebraicClosure K
  set φ := algebraMap K L
  have hinj : Function.Injective φ := φ.injective
  have hcomp : (Q.map φ).comp (v.map φ) = C (φ c) * X ^ d := by
    rw [← map_comp, hcd]; simp
  have hroot : ∀ β ∈ (Q.map φ).roots, β = φ (v.eval 0) := by
    intro β hβ
    have hdeg : (v.map φ - C β).degree ≠ 0 := by
      rw [degree_sub_C (by
        rw [degree_map]; exact natDegree_pos_iff_degree_pos.mp hv)]
      rw [degree_map]
      intro h0
      have := natDegree_pos_iff_degree_pos.mp hv
      rw [h0] at this
      exact lt_irrefl _ this
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_root _ hdeg
    have hvt : (v.map φ).eval t = β := by
      simpa [IsRoot, sub_eq_zero] using ht
    have h0 : ((Q.map φ).comp (v.map φ)).eval t = 0 := by
      rw [eval_comp, hvt]; exact (mem_roots'.mp hβ).2
    rw [hcomp] at h0
    have htd : t ^ d = 0 := by simpa [hc] using h0
    have ht0 : t = 0 := by
      by_contra hne
      exact pow_ne_zero d hne htd
    rw [← hvt, ht0, eval_map, eval₂_at_zero, coeff_zero_eq_eval_zero]
  have hcard : Multiset.card (Q.map φ).roots = (Q.map φ).natDegree :=
    IsAlgClosed.card_roots_eq_natDegree
  have hrep : (Q.map φ).roots = Multiset.replicate Q.natDegree (φ (v.eval 0)) := by
    rw [Multiset.eq_replicate]
    exact ⟨by rw [hcard, natDegree_map], hroot⟩
  have hmap := C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
  rw [hrep, Multiset.map_replicate, Multiset.prod_replicate, leadingCoeff_map] at hmap
  apply map_injective φ hinj
  rw [← hmap]
  simp

/-- `lem:grading-shape`, polynomial case: `Q = c' (X - α) ^ deg Q` for some `c'` and `α`. -/
theorem grading_shape {Q v : K[X]} {c : K} {d : ℕ}
    (hv : 0 < v.natDegree) (hcd : Q.comp v = C c * X ^ d) (hc : c ≠ 0) :
    ∃ c' α : K, Q = C c' * (X - C α) ^ Q.natDegree :=
  ⟨_, _, grading_shape_eq hv hcd hc⟩

/-- A polynomial with two distinct roots in `K` admits no specialization `v` of positive
degree making `Q(v)` a nonzero monomial. -/
theorem not_two_distinct_roots {Q : K[X]} {α β : K} (hαβ : α ≠ β)
    (hα : Q.IsRoot α) (hβ : Q.IsRoot β) :
    ¬ ∃ (v : K[X]) (c : K) (d : ℕ),
      0 < v.natDegree ∧ c ≠ 0 ∧ Q.comp v = C c * X ^ d := by
  rintro ⟨v, c, d, hv, hc, hcd⟩
  have hQ : Q ≠ 0 := by
    rintro rfl
    simp [hc] at hcd
  have hshape := grading_shape_eq hv hcd hc
  have key : ∀ γ : K, Q.IsRoot γ → γ = v.eval 0 := by
    intro γ hγ
    have h := hγ.eq_zero
    rw [hshape] at h
    simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X, mul_eq_zero,
      leadingCoeff_eq_zero, hQ, false_or] at h
    by_contra hne
    exact pow_ne_zero _ (sub_ne_zero.mpr hne) h
  exact hαβ ((key α hα).trans (key β hβ).symm)

end SkewPeriodComparison
