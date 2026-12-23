-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionGoodSubst.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionGoodSubst.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionGoodSubst.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionBudgetLocal
import SkewRibbonRecognition.Completion.SourceReductionBudgetEq

/-!
# Substituting the leading pivots into a polynomial of the moments

`shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`, "The normalized mask
budget"): "The first bound in `rt:principal-pivot-budget` gives each weight-`(q+d)` coefficient the
factor `A^{|ν|} C^{-(q+d)}`."  If the leading forms `Z_k` of the pivot coordinates are good
(`GoodAt`) and `P` is a polynomial in the letters `h_n` all of whose monomials have pivot weight
`2 K`, then `P` evaluated at the leading coordinates `qTop` is good of budget `K`
(`good_aeval_qTop`): the spectator letters evaluate to elements of `O`, the pivot letters `h_{r(k+1)+v}`
to the good polynomials `Z_k`, and any other letter of positive weight to zero.  The coefficients of
`P` are arbitrary rationals; no relation between `A` and `C` is used.

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial Finsupp SkewGluing SkewRibbonRecognition.Comparison

section goodsubst

variable {r v : ℤ} {M : ℕ} (hr : 0 < r) (hv0 : 0 ≤ v) (hv : v < r)

include hr hv0 hv in
/-- **Budget of a substituted homogeneous polynomial of the moments.** -/
theorem good_aeval_qTop [CharZero (FractionRing Lambda)] {O : Subring (FractionRing Lambda)}
    {A C : FractionRing Lambda} (hQ : ∀ x : ℚ, (x : FractionRing Lambda) ∈ O)
    (hsp : ∀ n : ℕ+, pivW r v n = 0 →
      algebraMap Lambda (FractionRing Lambda) (MvPolynomial.X n) ∈ O)
    (q : Fin M → MvPolynomial (Fin M) (FractionRing Lambda))
    (hZ : ∀ k : Fin M, GoodAt O A C ((k : ℕ) + 1)
      (MvPolynomial.rename (fun i : Fin M => (i : ℕ) + 1)
        (ztop (wPiv (M := M)) (wPiv k) (q k))))
    (K : ℕ) (P : Lambda) (hP : ∀ d ∈ P.support, Finsupp.weight (pivW r v) d = 2 * K) :
    GoodAt O A C K (MvPolynomial.rename (fun i : Fin M => (i : ℕ) + 1)
      (MvPolynomial.aeval (qTop (r := r) (v := v) q) P)) := by
  classical
  rw [P.as_sum, map_sum, map_sum]
  refine GoodAt.sum _ _ fun d hd => ?_
  rw [MvPolynomial.aeval_monomial, map_mul]
  have hc : MvPolynomial.rename (fun i : Fin M => (i : ℕ) + 1)
      (algebraMap ℚ (MvPolynomial (Fin M) (FractionRing Lambda)) (P.coeff d)) =
      MvPolynomial.C ((P.coeff d : ℚ) : FractionRing Lambda) := by
    rw [MvPolynomial.algebraMap_apply, MvPolynomial.rename_C, eq_ratCast]
  rw [hc]
  by_cases hbad : ∃ n ∈ d.support, pivW r v n ≠ 0 ∧ ¬ ∃ k : Fin M, pivIdx r v k = n
  · obtain ⟨n, hn, hn0, hnp⟩ := hbad
    have h0 : qTop (r := r) (v := v) q n = 0 := qTop_pos hr hv0 hv q hn0 (fun j hj => hnp ⟨j, hj⟩)
    have : (MvPolynomial.rename (fun i : Fin M => (i : ℕ) + 1)
        (d.prod fun i k => qTop (r := r) (v := v) q i ^ k)) = 0 := by
      rw [Finsupp.prod, map_prod]
      refine Finset.prod_eq_zero hn ?_
      rw [map_pow, h0, map_zero]
      exact zero_pow (Finsupp.mem_support_iff.1 hn)
    rw [this, mul_zero]
    exact GoodAt.zero O A C K
  · push Not at hbad
    let wt : ℕ+ → ℕ := fun n => if h : ∃ k : Fin M, pivIdx r v k = n then (h.choose : ℕ) + 1 else 0
    let g : ℕ+ → MvPolynomial ℕ (FractionRing Lambda) := fun n =>
      MvPolynomial.rename (fun i : Fin M => (i : ℕ) + 1) (qTop (r := r) (v := v) q n)
    have hg : ∀ n ∈ d.support, GoodAt O A C (wt n) (g n) := by
      intro n hn
      by_cases h : ∃ k : Fin M, pivIdx r v k = n
      · obtain ⟨k, hk⟩ := h
        have hex : ∃ k : Fin M, pivIdx r v k = n := ⟨k, hk⟩
        have hch : hex.choose = k := pivIdx_injective hr hv0 M (hex.choose_spec.trans hk.symm)
        have : wt n = (k : ℕ) + 1 := by
          simp only [wt, dif_pos hex, hch]
        rw [this]
        have e : g n = MvPolynomial.rename (fun i : Fin M => (i : ℕ) + 1)
            (ztop (wPiv (M := M)) (wPiv k) (q k)) := by
          simp only [g]; rw [← hk, qTop_piv hr hv0 hv q k]
        rw [e]; exact hZ k
      · have hz : pivW r v n = 0 := by
          by_contra hne
          exact h (hbad n hn hne)
        have : wt n = 0 := by simp only [wt, dif_neg h]
        rw [this]
        simp only [g]
        rw [qTop_zero hr hv0 hv q hz, MvPolynomial.rename_C]
        exact GoodAt.const (hsp n hz)
    have hprod := GoodAt.prod wt g d.support (fun n => d n) hg
    have hK : ∑ n ∈ d.support, d n * wt n = K := by
      have h2 : ∑ n ∈ d.support, d n * pivW r v n = 2 * K := by
        have := hP d hd
        rw [Finsupp.weight_apply, Finsupp.sum] at this
        rw [← this]
        exact Finset.sum_congr rfl fun n _ => by simp [mul_comm]
      have h3 : ∀ n ∈ d.support, pivW r v n = 2 * wt n := by
        intro n hn
        by_cases h : ∃ k : Fin M, pivIdx r v k = n
        · obtain ⟨k, hk⟩ := h
          have hex : ∃ k : Fin M, pivIdx r v k = n := ⟨k, hk⟩
          have hch : hex.choose = k := pivIdx_injective hr hv0 M (hex.choose_spec.trans hk.symm)
          have : wt n = (k : ℕ) + 1 := by simp only [wt, dif_pos hex, hch]
          rw [this, ← hk, pivW_pivIdx hr hv0 hv]
          unfold wPiv; rfl
        · have hz : pivW r v n = 0 := by
            by_contra hne
            exact h (hbad n hn hne)
          have : wt n = 0 := by simp only [wt, dif_neg h]
          rw [this, hz]
      have h4 : ∑ n ∈ d.support, d n * pivW r v n = 2 * ∑ n ∈ d.support, d n * wt n := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun n hn => by rw [h3 n hn]; ring
      omega
    rw [hK] at hprod
    have e : MvPolynomial.rename (fun i : Fin M => (i : ℕ) + 1)
        (d.prod fun i k => qTop (r := r) (v := v) q i ^ k) = ∏ n ∈ d.support, g n ^ d n := by
      rw [Finsupp.prod, map_prod]
      exact Finset.prod_congr rfl fun n _ => by simp [g, map_pow]
    rw [e]
    exact hprod.const_mul (hQ _)

end goodsubst

end SkewRibbonRecognition
