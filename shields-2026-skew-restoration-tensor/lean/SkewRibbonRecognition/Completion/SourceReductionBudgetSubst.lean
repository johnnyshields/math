-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionBudgetSubst.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionBudgetSubst.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionBudgetSubst.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionWeightDet
import SkewRibbonRecognition.Completion.SourceReductionWeightTop

/-!
# Leading forms commute with substitution

`shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`, "Moving pivots and their
weighted budget"): the homogeneous top part of weight `k` of a polynomial of weight at most `k`
evaluated at coordinates `q i` of weight at most `w i` is the same polynomial's top part evaluated
at the top parts of the coordinates (`ztop_aeval_alg`).  This is what turns the equation
`G_k = A f_k` into the homogeneous equation for `Z_k = Top_k z_k`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial Finsupp

section subst

variable {σ τ : Type*} {R R' : Type*} [CommRing R] [CommRing R'] [Algebra R R']

theorem ztop_eq_zero_of_zdeg_lt {w : σ → ℕ} {k K0 : ℤ} {p : MvPolynomial σ R} (h : ZDeg w k p)
    (hlt : k < K0) : ztop w K0 p = 0 := by
  ext d
  rw [coeff_ztop]
  split_ifs with hd
  · by_cases hc : p.coeff d = 0
    · simp [hc]
    · have := h d (MvPolynomial.mem_support_iff.2 hc)
      omega
  · simp

theorem ZDeg.pow_nat {w : σ → ℕ} {k : ℤ} {p : MvPolynomial σ R} (hp : ZDeg w k p) (n : ℕ) :
    ZDeg w (k * n) (p ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, mul_zero]
    exact ZDeg.of_wdeg (by rw [← map_one (MvPolynomial.C (σ := σ) (R := R))]; exact WDeg.const 1)
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, mul_add, mul_one]
    exact ih.mul hp

theorem ztop_pow {w : σ → ℕ} {k : ℤ} {p : MvPolynomial σ R} (hp : ZDeg w k p) (n : ℕ) :
    ztop w (k * n) (p ^ n) = (ztop w k p) ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, mul_zero, ztop_one, if_pos rfl, pow_zero]
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, mul_add, mul_one, ztop_mul (hp.pow_nat n) hp, ih, pow_succ]

theorem ztop_C {w : σ → ℕ} (c : R) : ztop w 0 (MvPolynomial.C c : MvPolynomial σ R) = MvPolynomial.C c :=
  by
  classical
  ext d
  rw [coeff_ztop]
  split_ifs with h
  · rfl
  · rw [MvPolynomial.coeff_C]
    split_ifs with h1
    · subst h1; simp at h
    · rfl

/-- **Leading forms commute with substitution.** -/
theorem ztop_aeval_alg {w : σ → ℕ} {wτ : τ → ℕ} {K0 : ℕ} {p : MvPolynomial σ R}
    (hp : WDeg w K0 p) (q : σ → MvPolynomial τ R') (hq : ∀ i, WDeg wτ (w i) (q i)) :
    ztop wτ K0 (MvPolynomial.aeval q p) =
      MvPolynomial.aeval (fun i => ztop wτ (w i) (q i)) (ztop w K0 p) := by
  classical
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  simp only [map_sum, ztop_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdw : Finsupp.weight w d ≤ K0 := hp d hd
  have hmono : ztop w K0 (MvPolynomial.monomial d (p.coeff d)) =
      if Finsupp.weight w d = K0 then MvPolynomial.monomial d (p.coeff d) else 0 := by
    ext e
    rw [coeff_ztop, MvPolynomial.coeff_monomial]
    by_cases he : d = e
    · subst he; by_cases h : Finsupp.weight w d = K0 <;> simp [h]
    · split_ifs <;> simp [he]
  have hprod : ∀ i ∈ d.support, ZDeg wτ ((w i : ℤ) * d i) (q i ^ d i) :=
    fun i _ => (ZDeg.of_wdeg (hq i)).pow_nat (d i)
  have hsumw : ∑ i ∈ d.support, ((w i : ℤ) * d i) = Finsupp.weight w d := by
    rw [Finsupp.weight_apply, Finsupp.sum]
    push_cast
    exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]
  have hwhole : ZDeg wτ (Finsupp.weight w d) (∏ i ∈ d.support, q i ^ d i) := by
    have := ZDeg.prod d.support (fun i => q i ^ d i) (fun i => (w i : ℤ) * d i) hprod
    rw [hsumw] at this
    exact this
  rw [hmono, MvPolynomial.aeval_monomial]
  by_cases h : Finsupp.weight w d = K0
  · rw [if_pos h, MvPolynomial.aeval_monomial]
    have hC : algebraMap R (MvPolynomial τ R') (p.coeff d) =
        MvPolynomial.C (algebraMap R R' (p.coeff d)) := by
      rw [IsScalarTower.algebraMap_apply R R' (MvPolynomial τ R'), MvPolynomial.algebraMap_eq]
    have h0 : ZDeg wτ 0 (algebraMap R (MvPolynomial τ R') (p.coeff d)) := by
      rw [hC]; exact ZDeg.of_wdeg (WDeg.const _)
    have := ztop_mul h0 hwhole
    rw [zero_add] at this
    have hK : ((K0 : ℕ) : ℤ) = (Finsupp.weight w d : ℤ) := by rw [h]
    simp only [Finsupp.prod]
    rw [hK, this, hC, ztop_C]
    congr 1
    rw [← hsumw, ztop_prod _ _ _ hprod]
    refine Finset.prod_congr rfl fun i _ => ?_
    exact ztop_pow (ZDeg.of_wdeg (hq i)) (d i)
  · rw [if_neg h, map_zero]
    have hC : algebraMap R (MvPolynomial τ R') (p.coeff d) =
        MvPolynomial.C (algebraMap R R' (p.coeff d)) := by
      rw [IsScalarTower.algebraMap_apply R R' (MvPolynomial τ R'), MvPolynomial.algebraMap_eq]
    have h0 : ZDeg wτ 0 (algebraMap R (MvPolynomial τ R') (p.coeff d)) := by
      rw [hC]; exact ZDeg.of_wdeg (WDeg.const _)
    have := h0.mul hwhole
    rw [zero_add] at this
    refine ztop_eq_zero_of_zdeg_lt this ?_
    have : (Finsupp.weight w d : ℤ) < K0 := by omega
    exact this

end subst

end SkewRibbonRecognition
