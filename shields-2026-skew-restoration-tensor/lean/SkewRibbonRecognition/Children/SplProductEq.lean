-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/SplProductEq.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/SplProductEq.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/SplProductEq.lean (dependency closure of the cell admission)
import Mathlib
import SkewRibbonRecognition.Completion.MatrixPowersAlgebra

/-!
# The product equation of `ph:matrix-powers`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:matrix-powers`: for polynomials
\(G,C,G',C'\) of degree \(<M\) and a coefficient sequence \(h\) (the series \(\bar H^p\)), put
\(A=[\bar H^pC]_{<M}\), \(A'=[\bar H^pC']_{<M}\) (`tprod`).  The equation \(GA=G'A'\) follows from

* below \(M\): the coefficients of \(GC\) agree with those of \(G'C'\) below \(M\) (the class
  invariant `κ² coeff_t(GC) = ∑_{ξ_r-ζ_c=M-t} 𝒜(M,ζ_c)𝒜(ξ_r,0)`), since \(A\equiv\bar H^pC\)
  modulo \(z^M\) (`coeff_mul_tprod_low`);
* degrees \(M+a-1\), \(1\le a\le M-1\): the cutoff sums (`coeff_mul_tprod_top`), the finite
  multiplication identification of the outside curl;
* the product has degree at most \(2M-2\).

With the sum equation, `matrixPowers_dichotomy` gives the dichotomy (`product_dichotomy`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open Polynomial Finset

variable {K : Type*} [Field K]

/-- The truncation `[H C]_{<M}` of the product of the series with coefficients `h` and `C`. -/
noncomputable def tprod (M : ℕ) (h : ℕ → K) (C : K[X]) : K[X] :=
  ∑ j ∈ range M, Polynomial.C (∑ y ∈ antidiagonal j, h y.1 * C.coeff y.2) * X ^ j

theorem coeff_tprod (M : ℕ) (h : ℕ → K) (C : K[X]) (j : ℕ) :
    (tprod M h C).coeff j =
      if j < M then ∑ y ∈ antidiagonal j, h y.1 * C.coeff y.2 else 0 := by
  unfold tprod
  rw [Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  split_ifs with hj
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro hb; exact absurd (mem_range.mpr hj) hb
  · exact Finset.sum_eq_zero fun b hb => by
      have := mem_range.mp hb
      rw [if_neg (by omega)]

theorem tprod_coeff_eq_zero (M : ℕ) (h : ℕ → K) (C : K[X]) {j : ℕ} (hj : M ≤ j) :
    (tprod M h C).coeff j = 0 := by
  rw [coeff_tprod, if_neg (by omega)]

/-- The polynomial truncation of the series with coefficients `h`. -/
noncomputable def htrunc (M : ℕ) (h : ℕ → K) : K[X] :=
  ∑ k ∈ range M, Polynomial.C (h k) * X ^ k

theorem coeff_htrunc (M : ℕ) (h : ℕ → K) {k : ℕ} (hk : k < M) : (htrunc M h).coeff k = h k := by
  unfold htrunc
  rw [Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single k]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · intro hb; exact absurd (mem_range.mpr hk) hb

/-- `[H C]_{<M}` agrees with `H_{<M} C` below `M`. -/
theorem coeff_tprod_eq_mul (M : ℕ) (h : ℕ → K) (C : K[X]) {j : ℕ} (hj : j < M) :
    (tprod M h C).coeff j = (htrunc M h * C).coeff j := by
  rw [coeff_tprod, if_pos hj, Polynomial.coeff_mul]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [coeff_htrunc M h (by have := mem_antidiagonal.mp hy; omega)]

/-- Below `M`, `G · [H C]_{<M}` agrees with `H_{<M} (G C)` coefficientwise. -/
theorem coeff_mul_tprod_low (M : ℕ) (h : ℕ → K) (G C : K[X]) {t : ℕ} (ht : t < M) :
    (G * tprod M h C).coeff t = (htrunc M h * (G * C)).coeff t := by
  have e : (htrunc M h * (G * C)) = G * (htrunc M h * C) := by ring
  rw [e, Polynomial.coeff_mul, Polynomial.coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [coeff_tprod_eq_mul M h C (by have := mem_antidiagonal.mp hx; omega)]

/-- Degrees `M + a - 1`: only the terms `G_E`, `a ≤ E < M` contribute. -/
theorem coeff_mul_tprod_top (M : ℕ) (h : ℕ → K) (G C : K[X]) (hG : ∀ k, M ≤ k → G.coeff k = 0)
    {a : ℕ} (ha : 1 ≤ a) :
    (G * tprod M h C).coeff (M + a - 1) =
      ∑ E ∈ Ico a M, G.coeff E * ∑ y ∈ antidiagonal (M + a - 1 - E), h y.1 * C.coeff y.2 := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only
  symm
  refine Finset.sum_subset_zero_on_sdiff (fun E hE => ?_) (fun E hE => ?_) (fun E hE => ?_)
  · simp only [Finset.mem_Ico, mem_range] at hE ⊢
    omega
  · simp only [Finset.mem_sdiff, Finset.mem_Ico, mem_range, not_and, not_lt] at hE
    by_cases hEM : M ≤ E
    · rw [hG E hEM, zero_mul]
    · have : E < a := by
        by_contra hc; exact absurd (hE.2 (by omega)) (by omega)
      rw [tprod_coeff_eq_zero M h C (by omega), mul_zero]
  · simp only [Finset.mem_Ico] at hE
    rw [coeff_tprod, if_pos (by omega)]

/-- Beyond degree `2M - 2` the product `G [H C]_{<M}` has no coefficients. -/
theorem coeff_mul_tprod_high (M : ℕ) (h : ℕ → K) (G C : K[X]) (hG : ∀ k, M ≤ k → G.coeff k = 0)
    {n : ℕ} (hn : 2 * M - 1 ≤ n) (hM : 1 ≤ M) : (G * tprod M h C).coeff n = 0 := by
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  have := mem_antidiagonal.mp hx
  by_cases h1 : M ≤ x.1
  · rw [hG _ h1, zero_mul]
  · rw [tprod_coeff_eq_zero M h C (by omega), mul_zero]

/-- **The product equation.**  The coefficients of `G C` and `G' C'` agree below `M`, and the
cutoff sums agree in the degrees `M, …, 2M - 2`; then `G [H C]_{<M} = G' [H C']_{<M}`. -/
theorem product_eq (M : ℕ) (hM : 1 ≤ M) (h : ℕ → K) (G C G' C' : K[X])
    (hG : ∀ k, M ≤ k → G.coeff k = 0) (hG' : ∀ k, M ≤ k → G'.coeff k = 0)
    (hGC : ∀ t, t < M → (G * C).coeff t = (G' * C').coeff t)
    (hcurl : ∀ a, 1 ≤ a → a ≤ M - 1 →
      ∑ E ∈ Ico a M, G.coeff E * ∑ y ∈ antidiagonal (M + a - 1 - E), h y.1 * C.coeff y.2 =
      ∑ E ∈ Ico a M, G'.coeff E * ∑ y ∈ antidiagonal (M + a - 1 - E), h y.1 * C'.coeff y.2) :
    G * tprod M h C = G' * tprod M h C' := by
  ext n
  by_cases hn : n < M
  · rw [coeff_mul_tprod_low M h G C hn, coeff_mul_tprod_low M h G' C' hn,
      Polynomial.coeff_mul, Polynomial.coeff_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [hGC x.2 (by have := mem_antidiagonal.mp hx; omega)]
  · by_cases hn2 : 2 * M - 1 ≤ n
    · rw [coeff_mul_tprod_high M h G C hG hn2 hM, coeff_mul_tprod_high M h G' C' hG' hn2 hM]
    · have e : n = M + (n - M + 1) - 1 := by omega
      rw [e, coeff_mul_tprod_top M h G C hG (by omega), coeff_mul_tprod_top M h G' C' hG' (by omega)]
      exact hcurl _ (by omega) (by omega)

/-- **The sum equation as a polynomial identity.**  The degree-`m` equations
`g_m + ∑_{k<m} h_k c_{m-k} = 0`, `1 ≤ m ≤ M - 1` (the output of `sum_equation_of_boundary`, with
`g = G - G'`, `c = C - C'`), together with equal constant terms of `G, G'` and `C, C'`, give
`G + [H C]_{<M} = G' + [H C']_{<M}`. -/
theorem sum_poly_eq (M : ℕ) (h : ℕ → K) (G C G' C' : K[X])
    (hG : ∀ k, M ≤ k → G.coeff k = 0) (hG' : ∀ k, M ≤ k → G'.coeff k = 0)
    (hG0 : G.coeff 0 = G'.coeff 0) (hC0 : C.coeff 0 = C'.coeff 0)
    (hsum : ∀ m, 1 ≤ m → m ≤ M - 1 →
      (G.coeff m - G'.coeff m) + ∑ k ∈ range m, h k * (C.coeff (m - k) - C'.coeff (m - k)) = 0) :
    G + tprod M h C = G' + tprod M h C' := by
  ext m
  rw [Polynomial.coeff_add, Polynomial.coeff_add]
  by_cases hm : M ≤ m
  · rw [hG m hm, hG' m hm, tprod_coeff_eq_zero M h C hm, tprod_coeff_eq_zero M h C' hm]
  · rw [coeff_tprod, coeff_tprod, if_pos (by omega), if_pos (by omega)]
    rcases Nat.eq_zero_or_pos m with rfl | hm1
    · simp [hG0, hC0]
    · have := hsum m hm1 (by omega)
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
        Finset.sum_range_succ]
      simp only [Nat.sub_self, Nat.sub_zero] at *
      simp only [mul_sub, Finset.sum_sub_distrib] at this
      rw [hC0]
      linear_combination this

/-- **Sum and product give the dichotomy.** -/
theorem product_dichotomy (M : ℕ) (hM : 1 ≤ M) (h : ℕ → K) (G C G' C' : K[X])
    (hG : ∀ k, M ≤ k → G.coeff k = 0) (hG' : ∀ k, M ≤ k → G'.coeff k = 0)
    (hGC : ∀ t, t < M → (G * C).coeff t = (G' * C').coeff t)
    (hcurl : ∀ a, 1 ≤ a → a ≤ M - 1 →
      ∑ E ∈ Ico a M, G.coeff E * ∑ y ∈ antidiagonal (M + a - 1 - E), h y.1 * C.coeff y.2 =
      ∑ E ∈ Ico a M, G'.coeff E * ∑ y ∈ antidiagonal (M + a - 1 - E), h y.1 * C'.coeff y.2)
    (hsum : G + tprod M h C = G' + tprod M h C') :
    (G = G' ∧ tprod M h C = tprod M h C') ∨ (G = tprod M h C' ∧ tprod M h C = G') :=
  Completion.matrixPowers_dichotomy hsum (product_eq M hM h G C G' C' hG hG' hGC hcurl)

end SkewRibbonRecognition
