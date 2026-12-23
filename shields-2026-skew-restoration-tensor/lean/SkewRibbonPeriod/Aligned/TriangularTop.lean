-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/TriangularTop.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/TriangularTop.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/TriangularTop.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Faithful.PivotSubstitution

/-!
# Degree in the top pivot under a triangular substitution

Supports `prop:full-image` in `shields-2026-skew-ribbon-period.tex` (`app:aligned`): the leading
selected-monomial coefficient of `Φ(P)` is a nonzero coefficient of `P` times a product of the
nonzero pivot coefficients.

Let `y_j` have degree one in the pivot `h_{jp+w}` and degree zero in every larger generator.  For a
nonzero polynomial `P` whose top generator is `h_{R'}` (degree `d ≥ 1` in it, none above), the
image `P(y)` has degree `d` in the pivot `h_{R'p+w}` and degree zero in every larger pivot.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing MvPolynomial

variable {p : ℕ+} {w : ℕ} {y : ℕ+ → Lambda}

/-- The degree of an image in a variable `k` is bounded monomial by monomial. -/
theorem degreeOf_aeval_le (y : ℕ+ → Lambda) (k : ℕ+) (n : ℕ) (f : Lambda)
    (h : ∀ m ∈ f.support, ∑ j ∈ m.support, m j * degreeOf k (y j) ≤ n) :
    degreeOf k (aeval y f) ≤ n := by
  classical
  conv_lhs => rw [f.as_sum]
  rw [map_sum]
  refine le_trans (degreeOf_sum_le k _ _) (Finset.sup_le fun m hm => ?_)
  rw [aeval_monomial]
  refine le_trans (degreeOf_C_mul_le _ _ _) ?_
  refine le_trans (degreeOf_prod_le k _ _) (le_trans ?_ (h m hm))
  exact Finset.sum_le_sum fun j _ => degreeOf_pow_le k (y j) (m j)

/-- **The top-pivot degree of the image** (upper bound): with `y_j` free of every pivot above
`pv j`, `deg_{pv R'} P(y) ≤ deg_{R'} P` when `P` involves no generator above `R'`. -/
theorem degreeOf_aeval_top_le (hdiag : ∀ j, degreeOf (pv p w j) (y j) = 1)
    (hoff : ∀ j k, pv p w j < k → degreeOf k (y j) = 0) (R' : ℕ+) (f : Lambda)
    (hf : ∀ j, R' < j → degreeOf j f = 0) :
    degreeOf (pv p w R') (aeval y f) ≤ degreeOf R' f := by
  refine degreeOf_aeval_le y _ _ f fun m hm => ?_
  have hsum : ∀ j ∈ m.support, m j * degreeOf (pv p w R') (y j) ≤ if j = R' then m R' else 0 := by
    intro j hj
    have hj' : j ≤ R' := by
      by_contra hlt
      push Not at hlt
      have := monomial_le_degreeOf j hm
      rw [hf j hlt] at this
      exact absurd (Finsupp.mem_support_iff.mp hj) (by omega)
    by_cases he : j = R'
    · subst he; simp [hdiag]
    · rw [if_neg he]
      have hlt : j < R' := lt_of_le_of_ne hj' he
      have hpv : pv p w j < pv p w R' := by
        have : ((pv p w j : ℕ+) : ℕ) < ((pv p w R' : ℕ+) : ℕ) := by
          simp only [pv_coe]
          have := p.pos
          have h2 : (j : ℕ) < R' := hlt
          nlinarith
        exact this
      rw [hoff j _ hpv]; simp
  refine le_trans (Finset.sum_le_sum hsum) ?_
  rw [Finset.sum_ite_eq' m.support R']
  split_ifs
  · exact monomial_le_degreeOf R' hm
  · exact Nat.zero_le _

/-- Larger pivots do not occur in the image. -/
theorem degreeOf_aeval_above (hoff : ∀ j k, pv p w j < k → degreeOf k (y j) = 0) (R' : ℕ+)
    (f : Lambda) (hf : ∀ j, R' < j → degreeOf j f = 0) (j' : ℕ+) (hj' : R' < j') :
    degreeOf (pv p w j') (aeval y f) = 0 := by
  have := degreeOf_aeval_le y (pv p w j') 0 f fun m hm => ?_
  · exact Nat.le_zero.mp this
  · refine le_of_eq (Finset.sum_eq_zero fun j hj => ?_)
    have hjR : j ≤ R' := by
      by_contra hlt
      push Not at hlt
      have := monomial_le_degreeOf j hm
      rw [hf j hlt] at this
      exact absurd (Finsupp.mem_support_iff.mp hj) (by omega)
    have hpv : pv p w j < pv p w j' := by
      have : ((pv p w j : ℕ+) : ℕ) < ((pv p w j' : ℕ+) : ℕ) := by
        simp only [pv_coe]
        have := p.pos
        have h2 : (j : ℕ) < j' := lt_of_le_of_lt hjR hj'
        nlinarith
      exact this
    rw [hoff j _ hpv]; simp

/-- The leading part of `P` in the variable `k`: the sum of the monomials of exponent `d` at `k`,
with that power of `k` removed. -/
noncomputable def leadPart (P : Lambda) (k : ℕ+) (d : ℕ) : Lambda :=
  ∑ m ∈ P.support.filter (fun m => m k = d), monomial (m - Finsupp.single k d) (P.coeff m)

/-- The remainder of `P` in the variable `k`: the monomials whose exponent at `k` is not `d`. -/
noncomputable def lowPart (P : Lambda) (k : ℕ+) (d : ℕ) : Lambda :=
  ∑ m ∈ P.support.filter (fun m => m k ≠ d), monomial m (P.coeff m)

theorem leadPart_add_lowPart (P : Lambda) (k : ℕ+) (d : ℕ) :
    leadPart P k d * X k ^ d + lowPart P k d = P := by
  classical
  unfold leadPart lowPart
  rw [Finset.sum_mul]
  have h1 : ∀ m ∈ P.support.filter (fun m => m k = d),
      monomial (m - Finsupp.single k d) (P.coeff m) * (X k ^ d : Lambda) =
        monomial m (P.coeff m) := by
    intro m hm
    have hmk := (Finset.mem_filter.mp hm).2
    rw [X_pow_eq_monomial, monomial_mul, mul_one]
    have hle : Finsupp.single k d ≤ m := by rw [Finsupp.single_le_iff]; exact hmk.ge
    rw [tsub_add_cancel_of_le hle]
  rw [Finset.sum_congr rfl h1, Finset.sum_filter_add_sum_filter_not]
  exact P.as_sum.symm

theorem degreeOf_leadPart_self (P : Lambda) (k : ℕ+) (d : ℕ) :
    degreeOf k (leadPart P k d) = 0 := by
  classical
  unfold leadPart
  refine Nat.le_zero.mp (le_trans (degreeOf_sum_le k _ _) (Finset.sup_le fun m hm => ?_))
  have hmk := (Finset.mem_filter.mp hm).2
  have hc : P.coeff m ≠ 0 := by
    have := (Finset.mem_filter.mp hm).1
    exact mem_support_iff.mp this
  rw [degreeOf_monomial_eq _ _ hc]
  simp [hmk]

theorem degreeOf_leadPart_other (P : Lambda) (k : ℕ+) (d : ℕ) (j : ℕ+)
    (hj : degreeOf j P = 0) : degreeOf j (leadPart P k d) = 0 := by
  classical
  unfold leadPart
  refine Nat.le_zero.mp (le_trans (degreeOf_sum_le j _ _) (Finset.sup_le fun m hm => ?_))
  have hm' := (Finset.mem_filter.mp hm).1
  have hc : P.coeff m ≠ 0 := mem_support_iff.mp hm'
  rw [degreeOf_monomial_eq _ _ hc]
  have := monomial_le_degreeOf j hm'
  rw [hj] at this
  have h0 : m j = 0 := Nat.le_zero.mp this
  simp [h0]

theorem degreeOf_lowPart_lt (P : Lambda) (k : ℕ+) {d : ℕ} (hd : degreeOf k P = d) (hd1 : 0 < d) :
    degreeOf k (lowPart P k d) < d := by
  classical
  unfold lowPart
  have hle : degreeOf k (∑ m ∈ P.support.filter (fun m => m k ≠ d), monomial m (P.coeff m)) ≤
      d - 1 := by
    refine le_trans (degreeOf_sum_le k _ _) (Finset.sup_le fun m hm => ?_)
    have hm' := (Finset.mem_filter.mp hm).1
    have hne := (Finset.mem_filter.mp hm).2
    have hc : P.coeff m ≠ 0 := mem_support_iff.mp hm'
    rw [degreeOf_monomial_eq _ _ hc]
    have := monomial_le_degreeOf k hm'
    rw [hd] at this
    omega
  omega

theorem degreeOf_lowPart_other (P : Lambda) (k : ℕ+) (d : ℕ) (j : ℕ+)
    (hj : degreeOf j P = 0) : degreeOf j (lowPart P k d) = 0 := by
  classical
  unfold lowPart
  refine Nat.le_zero.mp (le_trans (degreeOf_sum_le j _ _) (Finset.sup_le fun m hm => ?_))
  have hm' := (Finset.mem_filter.mp hm).1
  have hc : P.coeff m ≠ 0 := mem_support_iff.mp hm'
  rw [degreeOf_monomial_eq _ _ hc]
  have := monomial_le_degreeOf j hm'
  rw [hj] at this
  exact this

theorem leadPart_ne_zero (P : Lambda) (k : ℕ+) (hP : P ≠ 0) :
    leadPart P k (degreeOf k P) ≠ 0 := by
  classical
  obtain ⟨m0, hm0, hmax⟩ : ∃ m ∈ P.support, m k = degreeOf k P := by
    have hne : P.support.Nonempty := support_nonempty.mpr hP
    obtain ⟨m, hm, h⟩ := Finset.exists_mem_eq_sup _ hne (fun m : ℕ+ →₀ ℕ => m k)
    exact ⟨m, hm, by rw [degreeOf_eq_sup, h]⟩
  intro h0
  have hcoef := congrArg (fun f => f.coeff (m0 - Finsupp.single k (degreeOf k P))) h0
  simp only [leadPart, coeff_sum, coeff_monomial, MvPolynomial.coeff_zero] at hcoef
  rw [Finset.sum_eq_single m0] at hcoef
  · rw [if_pos rfl] at hcoef
    exact mem_support_iff.mp hm0 hcoef
  · intro m hm hne
    rw [if_neg]
    intro heq
    apply hne
    have hmk := (Finset.mem_filter.mp hm).2
    have h1 : m = m0 := by
      have e1 : m = (m - Finsupp.single k (degreeOf k P)) + Finsupp.single k (degreeOf k P) :=
        (tsub_add_cancel_of_le (by rw [Finsupp.single_le_iff]; exact hmk.ge)).symm
      have e2 : m0 = (m0 - Finsupp.single k (degreeOf k P)) + Finsupp.single k (degreeOf k P) :=
        (tsub_add_cancel_of_le (by rw [Finsupp.single_le_iff]; exact hmax.ge)).symm
      rw [e1, e2, heq]
    exact h1
  · intro hn
    exact absurd (Finset.mem_filter.mpr ⟨hm0, hmax⟩) hn

/-- **The top-pivot degree of a triangular image.**  If `y_j` has degree one in `h_{jp+w}` and
degree zero in every larger generator, and `P ≠ 0` has top generator `h_{R'}` (degree `d ≥ 1`, no
larger generator), then `P(y)` has degree `d` in the pivot `h_{R'p+w}` and none in a larger pivot. -/
theorem degreeOf_aeval_top (hdiag : ∀ j, degreeOf (pv p w j) (y j) = 1)
    (hoff : ∀ j k, pv p w j < k → degreeOf k (y j) = 0) {P : Lambda} (hP : P ≠ 0) {R' : ℕ+}
    (hd1 : 1 ≤ degreeOf R' P) (hab : ∀ j, R' < j → degreeOf j P = 0) :
    degreeOf (pv p w R') (aeval y P) = degreeOf R' P ∧
      ∀ j, R' < j → degreeOf (pv p w j) (aeval y P) = 0 := by
  refine ⟨?_, fun j hj => degreeOf_aeval_above hoff R' P hab j hj⟩
  set d := degreeOf R' P with hd
  have hinj : Function.Injective (aeval y : Lambda → Lambda) := by
    rw [← pivotSub_comp_pivotEmb (p := p) (w := w) (y := y)]
    exact (pivotSub_injective hdiag hoff).comp pivotEmb_injective
  have hsplit := leadPart_add_lowPart P R' d
  have hc0 := leadPart_ne_zero P R' hP
  have hcR := degreeOf_leadPart_self P R' d
  have hcab : ∀ j, R' < j → degreeOf j (leadPart P R' d) = 0 := fun j hj =>
    degreeOf_leadPart_other P R' d j (hab j hj)
  have hrab : ∀ j, R' < j → degreeOf j (lowPart P R' d) = 0 := fun j hj =>
    degreeOf_lowPart_other P R' d j (hab j hj)
  have hrlt := degreeOf_lowPart_lt P R' hd.symm hd1
  have hAc : aeval y (leadPart P R' d) ≠ 0 := by
    intro h
    exact hc0 (hinj (by rw [h, map_zero]))
  have hAc_deg : degreeOf (pv p w R') (aeval y (leadPart P R' d)) = 0 := by
    have := degreeOf_aeval_top_le hdiag hoff R' _ hcab
    rw [hcR] at this
    exact Nat.le_zero.mp this
  have hy0 : y R' ≠ 0 := by
    intro h
    have := hdiag R'
    rw [h, degreeOf_zero] at this
    exact absurd this (by omega)
  have hypow : degreeOf (pv p w R') (y R' ^ d) = d := by
    rw [degreeOf_pow_eq _ _ _ hy0, hdiag, mul_one]
  have hprod : degreeOf (pv p w R') (aeval y (leadPart P R' d) * y R' ^ d) = d := by
    rw [degreeOf_mul_eq hAc (pow_ne_zero _ hy0), hAc_deg, hypow, zero_add]
  have hrle : degreeOf (pv p w R') (aeval y (lowPart P R' d)) < d :=
    lt_of_le_of_lt (degreeOf_aeval_top_le hdiag hoff R' _ hrab) hrlt
  have himg : aeval y P = aeval y (leadPart P R' d) * y R' ^ d + aeval y (lowPart P R' d) := by
    conv_lhs => rw [← hsplit]
    rw [map_add, map_mul, map_pow, aeval_X]
  rw [himg, degreeOf_add_eq_of_degreeOf_lt (by rw [hprod]; exact hrle), hprod]

end SkewRibbonPeriod
