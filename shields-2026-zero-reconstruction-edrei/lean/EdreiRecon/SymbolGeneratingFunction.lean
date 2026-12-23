/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import EdreiRecon.SymbolLogDerivative
import EdreiRecon.InfiniteSymbol
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The coefficient sequence is the symbol's Taylor sequence

Formalizes `shields-2026-zero-reconstruction-edrei.tex`, §2.1 (`eq:SE-symbol`) as an *analytic*
identity rather than a formal one, which is the second half of `thm:spectral-image`(1) ⟹ (3).

`PolyaFrequency.seSeq` builds the coefficient sequence of a finite Schoenberg--Edrei symbol by
Cauchy-convolving one sequence per Euler factor, and `InfiniteSymbol.seSeqInf` takes the limit
of the truncations.  Both are combinatorial: nothing so far says that the resulting `d_k` are
the Taylor coefficients of `e^{γu} ∏(1+α_i u) / ∏(1-β_j u)`.  This file says it.

* `IsGF a u A` bundles what a generating-function argument has to carry: the series
  `∑ a_k u^k` converges to `A`, **and** it converges absolutely, which is what lets the next
  convolution be taken.  `IsGF.cauchy` is the Cauchy product, so each Euler factor multiplies
  the value.
* `isGF_seSeq` is the finite symbol: `∑_k d_k u^k = e^{γu} ∏(1+xu) / ∏(1-yu)` for lists of
  parameters, on any `u` with `‖yu‖ < 1` for each denominator parameter.
* `hasSum_seSeqInf` is the limit.  The truncated coefficients increase to `d_k` and are bounded
  by `seBound^k` (`InfiniteSymbol.seSeqTrunc_le_pow`), so on `‖u‖ < seBound⁻¹` the series are
  dominated uniformly in `N` and the limit passes through the sum.  The right-hand side is
  `seSymbol` because its two products are the limits of their partial products.

Together with `SymbolLogDerivative.logDeriv_seSymbol` this closes `thm:spectral-image`(1) ⟹ (3)
at infinitely many parameters: `seSymbol` is the generating function of `seSeqInf`, and its
logarithmic derivative is the kernel of `τ_μ`.

Sorry-free.
-/

open Filter Topology Finset

namespace EdreiRecon

/-! ## Generating functions that can be convolved -/

/-- The series `∑_k a_k u^k` converges to `A`, absolutely.  Absolute convergence is not
decoration: it is the hypothesis the Cauchy product needs, so it has to travel with the value
through every Euler factor. -/
def IsGF (a : ℕ → ℝ) (u : ℂ) (A : ℂ) : Prop :=
  HasSum (fun k => (a k : ℂ) * u ^ k) A ∧ Summable fun k => ‖(a k : ℂ) * u ^ k‖

theorem IsGF.hasSum {a : ℕ → ℝ} {u A : ℂ} (h : IsGF a u A) :
    HasSum (fun k => (a k : ℂ) * u ^ k) A := h.1

theorem IsGF.summable_norm {a : ℕ → ℝ} {u A : ℂ} (h : IsGF a u A) :
    Summable fun k => ‖(a k : ℂ) * u ^ k‖ := h.2

/-- **The Cauchy product.**  Convolving coefficient sequences multiplies generating functions,
and absolute convergence is preserved so the result can be convolved again. -/
theorem IsGF.cauchy {a b : ℕ → ℝ} {u A B : ℂ} (ha : IsGF a u A) (hb : IsGF b u B) :
    IsGF (convCoeff a b) u (A * B) := by
  set f : ℕ → ℂ := fun k => (b k : ℂ) * u ^ k with hf
  set g : ℕ → ℂ := fun k => (a k : ℂ) * u ^ k with hg
  have hfn : Summable fun k => ‖f k‖ := hb.summable_norm
  have hgn : Summable fun k => ‖g k‖ := ha.summable_norm
  have hterm : ∀ n : ℕ, ((convCoeff a b n : ℝ) : ℂ) * u ^ n
      = ∑ k ∈ range (n + 1), f k * g (n - k) := by
    intro n
    rw [convCoeff]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [hf, hg]
    simp only []
    rw [show u ^ n = u ^ m * u ^ (n - m) by rw [← pow_add]; congr 1; omega]
    ring
  have hfe : (fun n : ℕ => ((convCoeff a b n : ℝ) : ℂ) * u ^ n)
      = fun n => ∑ k ∈ range (n + 1), f k * g (n - k) := funext hterm
  constructor
  · have hsum : Summable fun n : ℕ => ∑ k ∈ range (n + 1), f k * g (n - k) :=
      summable_sum_mul_range_of_summable_norm' hfn hfn.of_norm hgn hgn.of_norm
    have hval : (∑' n, f n) * ∑' n, g n = ∑' n, ∑ k ∈ range (n + 1), f k * g (n - k) :=
      tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hfn hgn
    rw [hb.hasSum.tsum_eq, ha.hasSum.tsum_eq] at hval
    have hAB : A * B = ∑' n, ∑ k ∈ range (n + 1), f k * g (n - k) := by
      rw [mul_comm]; exact hval
    rw [hfe, hAB]
    exact hsum.hasSum
  · have hne : (fun n : ℕ => ‖((convCoeff a b n : ℝ) : ℂ) * u ^ n‖)
        = fun n => ‖∑ k ∈ range (n + 1), f k * g (n - k)‖ := by
      funext n; rw [hterm n]
    rw [hne]
    exact summable_norm_sum_mul_range_of_summable_norm hfn hgn

/-! ## The three Euler factors -/

/-- `1 + xu`: the sequence is `(1, x, 0, 0, …)`. -/
theorem isGF_rootSeq (x : ℝ) (u : ℂ) : IsGF (rootSeq x) u (1 + (x : ℂ) * u) := by
  have hzero : ∀ k ∉ ({0, 1} : Finset ℕ), ((rootSeq x k : ℝ) : ℂ) * u ^ k = 0 := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rw [rootSeq, ite_eq_right hk.1, ite_eq_right hk.2]
    simp
  constructor
  · have h : HasSum (fun k => ((rootSeq x k : ℝ) : ℂ) * u ^ k)
        (∑ k ∈ ({0, 1} : Finset ℕ), ((rootSeq x k : ℝ) : ℂ) * u ^ k) :=
      hasSum_sum_of_ne_finset_zero hzero
    have hval : ∑ k ∈ ({0, 1} : Finset ℕ), ((rootSeq x k : ℝ) : ℂ) * u ^ k
        = 1 + (x : ℂ) * u := by
      rw [Finset.sum_insert (by simp), Finset.sum_singleton]
      simp [rootSeq]
    rwa [hval] at h
  · refine summable_of_ne_finset_zero (s := ({0, 1} : Finset ℕ)) fun k hk => ?_
    rw [hzero k hk, norm_zero]

/-- `e^{γu}`: the sequence is `γ^k/k!`. -/
theorem isGF_expSeq (gam : ℝ) (u : ℂ) :
    IsGF (expSeq gam) u (Complex.exp ((gam : ℂ) * u)) := by
  have hterm : (fun k : ℕ => ((expSeq gam k : ℝ) : ℂ) * u ^ k)
      = fun k : ℕ => ((gam : ℂ) * u) ^ k / (k).factorial := by
    funext k
    rw [expSeq]
    push_cast
    rw [mul_pow]
    ring
  have hnorm : (fun k : ℕ => ‖((expSeq gam k : ℝ) : ℂ) * u ^ k‖)
      = fun k : ℕ => ‖(gam : ℂ) * u‖ ^ k / (k).factorial := by
    funext k
    rw [show ((expSeq gam k : ℝ) : ℂ) * u ^ k = ((gam : ℂ) * u) ^ k / (k).factorial from
      congrFun hterm k, norm_div, norm_pow]
    congr 1
    simp
  constructor
  · rw [hterm, Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  · rw [hnorm]
    exact Real.summable_pow_div_factorial _

/-- `(1 - yu)^{-1}`: the sequence is `y^k`, and the geometric series needs `‖yu‖ < 1`. -/
theorem isGF_geomSeq {y : ℝ} {u : ℂ} (hy : ‖(y : ℂ) * u‖ < 1) :
    IsGF (geomSeq y) u (1 - (y : ℂ) * u)⁻¹ := by
  have hterm : (fun k : ℕ => ((geomSeq y k : ℝ) : ℂ) * u ^ k)
      = fun k : ℕ => ((y : ℂ) * u) ^ k := by
    funext k
    rw [geomSeq]
    push_cast
    rw [mul_pow]
  have hnorm : (fun k : ℕ => ‖((geomSeq y k : ℝ) : ℂ) * u ^ k‖)
      = fun k : ℕ => ‖(y : ℂ) * u‖ ^ k := by
    funext k
    rw [congrFun hterm k, norm_pow]
  constructor
  · rw [hterm]; exact hasSum_geometric_of_norm_lt_one hy
  · rw [hnorm]; exact summable_geometric_of_lt_one (norm_nonneg _) hy

/-! ## The finite symbol -/

/-- **`eq:SE-symbol` at finitely many parameters, analytically.**  The coefficient sequence
`seSeq` really does sum to the symbol, on any disk where the denominator factors converge. -/
theorem isGF_seSeq (gam : ℝ) (num den : List ℝ) {u : ℂ}
    (hden : ∀ y ∈ den, ‖(y : ℂ) * u‖ < 1) :
    IsGF (seSeq gam num den) u
      (Complex.exp ((gam : ℂ) * u) * (num.map fun x : ℝ => 1 + (x : ℂ) * u).prod
        * ((den.map fun y : ℝ => 1 - (y : ℂ) * u).prod)⁻¹) := by
  induction num with
  | nil =>
      induction den with
      | nil =>
          have hbase : seSeq gam [] [] = convCoeff (expSeq gam) (rootSeq 0) := rfl
          have h := (isGF_expSeq gam u).cauchy (isGF_rootSeq 0 u)
          rw [← hbase] at h
          simpa using h
      | cons y ys ih =>
          have hy : ‖(y : ℂ) * u‖ < 1 := hden y (by simp)
          have hys : ∀ z ∈ ys, ‖(z : ℂ) * u‖ < 1 := fun z hz => hden z (by simp [hz])
          have h := (isGF_geomSeq hy).cauchy (ih hys)
          rw [← seSeq_cons_den] at h
          refine h.imp ?_ ?_ <;> intro hh <;>
            simpa [List.map_cons, List.prod_cons, mul_inv, mul_comm, mul_left_comm, mul_assoc]
              using hh
  | cons x xs ih =>
      have h := (isGF_rootSeq x u).cauchy ih
      rw [← seSeq_cons_num] at h
      refine h.imp ?_ ?_ <;> intro hh <;>
        simpa [List.map_cons, List.prod_cons, mul_comm, mul_left_comm, mul_assoc] using hh

/-! ## The limit

Under the paper's normalization `γ + Σα + Σβ = 1` the bound `seBound gam α β = 1 + γ + Σα + Σβ`
is exactly `2`, so `InfiniteSymbol.seSeqTrunc_le_pow` dominates every truncated coefficient by
`2^k` uniformly in the truncation, and the natural disk is `‖u‖ < 1/2` -- the same one
`SymbolLogDerivative` works on.  Tannery's theorem then carries `N → ∞` through the sum, and the
partial products converge to the two products `seSymbol` is built from. -/

section Limit

variable {gam : ℝ} {α β : ℕ → ℝ}

/-- The normalization makes the uniform bound exactly `2`. -/
theorem seBound_eq_two (hnorm : gam + (∑' i, α i) + ∑' j, β j = 1) :
    seBound gam α β = 2 := by
  rw [seBound, show 1 + gam + (∑' i, α i) + ∑' j, β j
    = 1 + (gam + (∑' i, α i) + ∑' j, β j) by ring, hnorm]
  norm_num

/-- The list of the first `N` parameters, as a product over `range N`. -/
theorem prod_paramList (α : ℕ → ℝ) (N : ℕ) (F : ℝ → ℂ) :
    ((paramList α N).map F).prod = ∏ i ∈ range N, F (α i) := by
  rw [paramList, List.map_reverse, List.prod_reverse]
  induction N with
  | zero => simp
  | succ N ih =>
      rw [List.range_succ, List.map_append, List.map_append, List.prod_append, ih,
        Finset.prod_range_succ]
      simp

/-- Each truncation is a generating function, with the partial products as its value. -/
theorem isGF_seSeqTrunc (hβ1 : ∀ j, β j ≤ 1) {u : ℂ} (hu : ‖u‖ < 1 / 2) (N : ℕ)
    (hβ : ∀ j, 0 ≤ β j) :
    IsGF (seSeqTrunc gam α β N) u
      (Complex.exp ((gam : ℂ) * u) * (∏ i ∈ range N, (1 + (α i : ℂ) * u))
        * (∏ j ∈ range N, (1 - (β j : ℂ) * u))⁻¹) := by
  have hden : ∀ y ∈ paramList β N, ‖(y : ℂ) * u‖ < 1 := by
    intro y hy
    obtain ⟨j, -, rfl⟩ := mem_paramList hy
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hβ j)]
    nlinarith [norm_nonneg u, hβ j, hβ1 j]
  have h := isGF_seSeq gam (paramList α N) (paramList β N) hden
  rwa [prod_paramList α N (fun x : ℝ => 1 + (x : ℂ) * u),
    prod_paramList β N (fun y : ℝ => 1 - (y : ℂ) * u)] at h

/-- The partial products converge to the two products `seSymbol` is built from. -/
theorem tendsto_partial_symbol (hα : ∀ i, |α i| ≤ 1) (hβ : ∀ j, |β j| ≤ 1)
    (hsα : Summable fun i => |α i|) (hsβ : Summable fun j => |β j|)
    {u : ℂ} (hu : ‖u‖ < 1 / 2) :
    Tendsto (fun N => Complex.exp ((gam : ℂ) * u) * (∏ i ∈ range N, (1 + (α i : ℂ) * u))
        * (∏ j ∈ range N, (1 - (β j : ℂ) * u))⁻¹) atTop (𝓝 (seSymbol gam α β u)) := by
  have hnum := (hasProd_seSymbolNumer hα hsα hu).tendsto_prod_nat
  have hden := (hasProd_seSymbolDenom hβ hsβ hu).tendsto_prod_nat
  have hne : Complex.exp (logProdTerm (fun j => -(β j)) u) ≠ 0 := Complex.exp_ne_zero _
  have h := ((tendsto_const_nhds (x := Complex.exp ((gam : ℂ) * u))).mul hnum).mul
    (hden.inv₀ hne)
  have hval : Complex.exp ((gam : ℂ) * u) * Complex.exp (logProdTerm α u)
      * (Complex.exp (logProdTerm (fun j => -(β j)) u))⁻¹ = seSymbol gam α β u := by
    rw [seSymbol, logSeSymbol, Complex.exp_sub, Complex.exp_add, div_eq_mul_inv]
  rwa [hval] at h

/-- **`eq:SE-symbol` at infinitely many parameters, analytically.**  The coefficient sequence
`seSeqInf` is the Taylor sequence of `seSymbol` on `‖u‖ < 1/2`. -/
theorem hasSum_seSeqInf (hgam : 0 ≤ gam) (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j)
    (hsα : Summable α) (hsβ : Summable β)
    (hnorm : gam + (∑' i, α i) + ∑' j, β j = 1) {u : ℂ} (hu : ‖u‖ < 1 / 2) :
    HasSum (fun k => (seSeqInf gam α β k : ℂ) * u ^ k) (seSymbol gam α β u) := by
  obtain ⟨hα1, hβ1⟩ := param_le_one hgam hα hβ hsα hsβ hnorm
  have hb2 : seBound gam α β = 2 := seBound_eq_two hnorm
  have hq : (2 : ℝ) * ‖u‖ < 1 := by linarith
  have hqnn : (0 : ℝ) ≤ 2 * ‖u‖ := by positivity
  have hbound : ∀ N k : ℕ, ‖(seSeqTrunc gam α β N k : ℂ) * u ^ k‖ ≤ ((2 : ℝ) * ‖u‖) ^ k := by
    intro N k
    have hnn := seSeqTrunc_nonneg hgam hα hβ N k
    have hle : seSeqTrunc gam α β N k ≤ (2 : ℝ) ^ k := by
      have := seSeqTrunc_le_pow hgam hα hβ hsα hsβ N k
      rwa [hb2] at this
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn, norm_pow, mul_pow]
    exact mul_le_mul_of_nonneg_right hle (pow_nonneg (norm_nonneg u) k)
  have hboundInf : ∀ k : ℕ, ‖(seSeqInf gam α β k : ℂ) * u ^ k‖ ≤ ((2 : ℝ) * ‖u‖) ^ k := by
    intro k
    have hle : seSeqInf gam α β k ≤ (2 : ℝ) ^ k := by
      refine ciSup_le fun N => ?_
      have := seSeqTrunc_le_pow hgam hα hβ hsα hsβ N k
      rwa [hb2] at this
    have hnn : 0 ≤ seSeqInf gam α β k :=
      le_ciSup_of_le (bddAbove_seSeqTrunc hgam hα hβ hsα hsβ k) 0
        (seSeqTrunc_nonneg hgam hα hβ 0 k)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn, norm_pow, mul_pow]
    exact mul_le_mul_of_nonneg_right hle (pow_nonneg (norm_nonneg u) k)
  have hgeom : Summable fun k : ℕ => ((2 : ℝ) * ‖u‖) ^ k := summable_geometric_of_lt_one hqnn hq
  have hsummable : Summable fun k => (seSeqInf gam α β k : ℂ) * u ^ k :=
    Summable.of_norm (hgeom.of_nonneg_of_le (fun _ => norm_nonneg _) hboundInf)
  have hptwise : ∀ k : ℕ, Tendsto (fun N => (seSeqTrunc gam α β N k : ℂ) * u ^ k) atTop
      (𝓝 ((seSeqInf gam α β k : ℂ) * u ^ k)) := fun k =>
    (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_seSeqTrunc hgam hα hβ hsα hsβ k)).mul tendsto_const_nhds
  have htan := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) hgeom hptwise
    (Eventually.of_forall hbound)
  have hVal : (fun N => ∑' k, (seSeqTrunc gam α β N k : ℂ) * u ^ k)
      = fun N => Complex.exp ((gam : ℂ) * u) * (∏ i ∈ range N, (1 + (α i : ℂ) * u))
        * (∏ j ∈ range N, (1 - (β j : ℂ) * u))⁻¹ :=
    funext fun N => (isGF_seSeqTrunc hβ1 hu N hβ).hasSum.tsum_eq
  rw [hVal] at htan
  have hαabs : ∀ i, |α i| ≤ 1 := fun i => by rw [abs_of_nonneg (hα i)]; exact hα1 i
  have hβabs : ∀ j, |β j| ≤ 1 := fun j => by rw [abs_of_nonneg (hβ j)]; exact hβ1 j
  have hlim := tendsto_partial_symbol (gam := gam) hαabs hβabs
    (by simpa [fun i => abs_of_nonneg (hα i)] using hsα)
    (by simpa [fun j => abs_of_nonneg (hβ j)] using hsβ) hu
  have heq : (∑' k, (seSeqInf gam α β k : ℂ) * u ^ k) = seSymbol gam α β u :=
    tendsto_nhds_unique htan hlim
  rw [← heq]
  exact hsummable.hasSum

/-- The symbol is `1` at the origin, which is `d_0 = 1` (`InfiniteSymbol.seSeqInf_zero`) read off
the other side of `hasSum_seSeqInf`. -/
theorem seSymbol_zero (gam : ℝ) (α β : ℕ → ℝ) : seSymbol gam α β 0 = 1 := by
  have h : logSeSymbol gam α β 0 = 0 := by
    rw [logSeSymbol, logProdTerm, logProdTerm]
    norm_num
  rw [seSymbol, h, Complex.exp_zero]

/-- **`thm:spectral-image`(1) ⟹ (3) at infinitely many parameters.**  The two halves joined:
the symbol of the coefficient sequence `d_k = seSeqInf` exists as an analytic function on
`‖u‖ < 1/2`, and its logarithmic derivative is the kernel of the parameter measure `τ_μ` at the
reflected point.

The first conjunct is what makes the second a statement about the *symbol of `d`* rather than
about a function that merely happens to be built from the same parameters. -/
theorem spectral_image_one_to_three (hgam : 0 ≤ gam) (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j)
    (hsα : Summable α) (hsβ : Summable β)
    (hnorm : gam + (∑' i, α i) + ∑' j, β j = 1) {u : ℂ} (hu : ‖u‖ < 1 / 2) :
    HasSum (fun k => (seSeqInf gam α β k : ℂ) * u ^ k) (seSymbol gam α β u)
      ∧ logDeriv (seSymbol gam α β) u = kernelMeasure (tauEdrei gam α β) (-u) :=
  ⟨hasSum_seSeqInf hgam hα hβ hsα hsβ hnorm hu,
    logDeriv_seSymbol hgam hα hβ hsα hsβ hnorm hu⟩

end Limit

end EdreiRecon
