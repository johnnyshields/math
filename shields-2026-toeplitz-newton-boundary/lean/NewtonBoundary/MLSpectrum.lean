/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Shields
-/
import NewtonBoundary.Hypergeometric
import NewtonBoundary.LaguerrePolya
import NewtonBoundary.MittagLeffler
import NewtonBoundary.MittagLefflerAsymptotic
import NewtonBoundary.MittagLefflerOrder
import NewtonBoundary.MittagLefflerProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# `thm:ML-spectrum`, assembled over its external inputs

Formalizes `shields-2026-toeplitz-newton-boundary.tex`, §3 (`subsec:Newton-ML`),
`thm:ML-spectrum`, as a theorem over the two results the paper cites rather than proves:
Hadamard's genus-zero factorization and the zero set of Popov--Sedletskii.

`MLSpectrumData m` is those inputs and nothing else:

* the zero sequence `w` with its positivity and ordering, and `prod` — the genus-zero product
  `eq:Phi-product` in the form the coefficient comparison consumes, pointwise in `λ`;
* `prodLU`, the same product locally uniformly, which is what a Laguerre--Pólya membership
  statement needs and what the pointwise form does not give;
* `exhaust`, that the `w j` are *all* the zeros, and `simple`, that each is simple — the clauses
  `thm:ML-spectrum` attributes to `\cite[Thm.~3.1.1]{PopovSedletskii2013Distribution}` beyond
  the positivity and reality proved here;

The index alignment — the paper's "that the zero so produced is the `j`-th one, with no index
shift, is part of the cited enumeration" — used to be a field here, at a fixed Rouché radius.
It is not: `SmallIndexBase.MLSpectrumData.align_holds_of_three_le` proves it for every `m ≥ 3`,
at `ρ_m = 1/(8\sin(π/m))`.

Everything else is proved:

* `Hypergeometric.Phi_eq_hyper0F` is `eq:Phi-hypergeom`, with no Gauss multiplication.
* `MLSpectrumData.zeros_real_pos` — every zero is real and positive.  This needs no
  Laguerre--Pólya argument once `exhaust` is available;
  `MittagLefflerOrder.Phi_zero_pos_of_product` reaches the same conclusion from the product
  alone, and the two routes are independent.
* `MLSpectrumData.tendsto_recEsymm` and `MLSpectrumData.summable_esymm` — the limits `e_j` of
  the truncated symmetric functions **exist** and their generating series converges, derived from
  the product rather than assumed.  `MittagLefflerProduct.Phi_sums` asks for both as hypotheses;
  the derivation is monotone-plus-bounded, the bound coming from the product at a *negative*
  argument, where every factor exceeds `1` and the partial products increase to `Φ_m`.
* `MLSpectrumData.Phi_sums` — `eq:Phi-sums`, now over `prod` alone.
* `SmallIndexBase.MLSpectrumData.zero_asymptotic` — `eq:ML-zero-asymptotic` at the *sharp*
  radius `mlRadius m j = O_m(e^{-ϰ_ms_j})`.  It lives there rather than here because it consumes
  the alignment, which is proved rather than assumed.
* `Phi_two_mul`, `Phi_two_ofReal` — the `m = 2` case `Φ_2(λ) = \sinc\sqrt λ`.
* `tendsto_prod_two` — a **non-vacuity check on the `prod` field**: at `m = 2` with
  `w_j = π^2(j+1)^2` that field is Euler's sine product, so its indexing, its quotient and its
  limit are the ones a known identity satisfies.

Sorry-free.
-/

open Filter Topology Metric Finset
open scoped Real

namespace NewtonBoundary

/-! ## The cited inputs -/

/-- The external inputs of `thm:ML-spectrum`: Hadamard's genus-zero product and the
Popov--Sedletskii enumeration.  Nothing here is proved in this development; everything else in
the theorem is derived from these fields. -/
structure MLSpectrumData (m : ℕ) where
  /-- The zeros of `Φ_m`, in increasing order. -/
  w : ℕ → ℝ
  /-- `2 ≤ m`, the range of `thm:ML-spectrum`. -/
  two_le : 2 ≤ m
  /-- Positivity of the zeros. -/
  pos : ∀ j, 0 < w j
  /-- The enumeration is increasing: `0 < w_{m,1} < w_{m,2} < ⋯`. -/
  mono : StrictMono w
  /-- **`eq:Phi-product`**, Hadamard's genus-zero factorization, pointwise in `λ`. -/
  prod : ∀ lam : ℂ, Tendsto (fun N => ∏ i ∈ range N, (1 - lam / ((w i : ℝ) : ℂ)))
    atTop (𝓝 (Phi m lam))
  /-- The same product locally uniformly, which is what the Laguerre--Pólya class asks for. -/
  prodLU : TendstoLocallyUniformly
    (fun N z => (partialProdPoly w N).eval z) (Phi m) atTop
  /-- The `w j` exhaust the zero set. -/
  exhaust : ∀ z : ℂ, Phi m z = 0 → ∃ j, z = ((w j : ℝ) : ℂ)
  /-- Each zero is simple. -/
  simple : ∀ j, ∃ d : ℂ, HasDerivAt (Phi m) d ((w j : ℝ) : ℂ) ∧ d ≠ 0

namespace MLSpectrumData

variable {m : ℕ}

theorem one_le (D : MLSpectrumData m) : 1 ≤ m := le_trans (by norm_num) D.two_le

/-- Each `w j` is a zero: the partial products past `j` carry a vanishing factor. -/
theorem Phi_eq_zero (D : MLSpectrumData m) (j : ℕ) : Phi m ((D.w j : ℝ) : ℂ) = 0 := by
  have hne : ((D.w j : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (D.pos j).ne'
  have hev : ∀ᶠ N : ℕ in atTop,
      (∏ i ∈ range N, (1 - ((D.w j : ℝ) : ℂ) / ((D.w i : ℝ) : ℂ))) = 0 := by
    filter_upwards [eventually_gt_atTop j] with N hN
    refine Finset.prod_eq_zero (Finset.mem_range.mpr hN) ?_
    rw [div_self hne, sub_self]
  have h0 : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 (Phi m ((D.w j : ℝ) : ℂ))) :=
    (D.prod ((D.w j : ℝ) : ℂ)).congr' hev
  exact tendsto_nhds_unique h0 tendsto_const_nhds

/-- **The zeros are real and positive.**  Immediate from `exhaust`: every zero is one of the
`w j`.  `MittagLefflerOrder.Phi_zero_pos_of_product` reaches the same conclusion without
`exhaust`, through the Laguerre--Pólya class. -/
theorem zeros_real_pos (D : MLSpectrumData m) {z : ℂ} (hz : Phi m z = 0) :
    z.im = 0 ∧ 0 < z.re := by
  obtain ⟨j, rfl⟩ := D.exhaust z hz
  exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; exact D.pos j⟩

/-- **`Φ_m` lies in the Laguerre--Pólya class**, from the locally uniform product. -/
theorem isLP (D : MLSpectrumData m) : IsLaguerrePolyaLimit (Phi m) :=
  isLaguerrePolyaLimit_Phi D.pos D.prodLU

/-! ## The truncated symmetric functions converge -/

/-- `Φ_m` at a real argument, as a real number. -/
private noncomputable def PhiR (m : ℕ) (x : ℝ) : ℝ :=
  (Nat.factorial (m - 1) : ℝ) * ∑' j : ℕ, (-x) ^ j / (Nat.factorial (m * j + m - 1) : ℝ)

private theorem Phi_ofReal_PhiR {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    Phi m ((x : ℝ) : ℂ) = ((PhiR m x : ℝ) : ℂ) := Phi_ofReal hm x

/-- The partial products of `eq:Phi-product` at a negative argument, as real numbers. -/
private noncomputable def realProd (D : MLSpectrumData m) (r : ℝ) (N : ℕ) : ℝ :=
  ∏ i ∈ range N, (1 + r / D.w i)

private theorem realProd_cast (D : MLSpectrumData m) (r : ℝ) (N : ℕ) :
    ((D.realProd r N : ℝ) : ℂ)
      = ∏ i ∈ range N, (1 - ((-r : ℝ) : ℂ) / ((D.w i : ℝ) : ℂ)) := by
  rw [realProd]
  push_cast
  exact Finset.prod_congr rfl fun i _ => by ring

private theorem tendsto_realProd (D : MLSpectrumData m) (r : ℝ) :
    Tendsto (D.realProd r) atTop (𝓝 (PhiR m (-r))) := by
  have hcx : Tendsto (fun N => ((D.realProd r N : ℝ) : ℂ)) atTop
      (𝓝 (((PhiR m (-r) : ℝ) : ℂ))) := by
    rw [← Phi_ofReal_PhiR D.one_le]
    exact (D.prod (((-r : ℝ) : ℂ))).congr fun N => (D.realProd_cast r N).symm
  have hre := (Complex.continuous_re.tendsto _).comp hcx
  refine hre.congr fun N => ?_
  simp

private theorem realProd_monotone (D : MLSpectrumData m) {r : ℝ} (hr : 0 ≤ r) :
    Monotone (D.realProd r) := by
  refine monotone_nat_of_le_succ fun N => ?_
  have hnn : 0 ≤ D.realProd r N :=
    Finset.prod_nonneg fun i _ => by
      have : 0 ≤ r / D.w i := div_nonneg hr (D.pos i).le
      linarith
  have hfac : (1 : ℝ) ≤ 1 + r / D.w N := by
    have : 0 ≤ r / D.w N := div_nonneg hr (D.pos N).le
    linarith
  calc D.realProd r N = D.realProd r N * 1 := (mul_one _).symm
    _ ≤ D.realProd r N * (1 + r / D.w N) := by nlinarith
    _ = D.realProd r (N + 1) := by rw [realProd, realProd, Finset.prod_range_succ]

private theorem realProd_le (D : MLSpectrumData m) {r : ℝ} (hr : 0 ≤ r) (N : ℕ) :
    D.realProd r N ≤ PhiR m (-r) :=
  (D.realProd_monotone hr).ge_of_tendsto (D.tendsto_realProd r) N

/-- The generating identity for the partial products, over `ℝ`. -/
private theorem realProd_eq_sum (D : MLSpectrumData m) (r : ℝ) (N : ℕ) :
    D.realProd r N = ∑ j ∈ range (N + 1), recEsymm D.w j N * r ^ j := by
  have hc : ((D.realProd r N : ℝ) : ℂ)
      = ((∑ j ∈ range (N + 1), recEsymm D.w j N * r ^ j : ℝ) : ℂ) := by
    rw [D.realProd_cast r N, prod_one_sub_div_eq]
    push_cast
    exact Finset.sum_congr rfl fun j _ => by ring
  exact_mod_cast hc

/-- Every truncated symmetric function is bounded, uniformly in the truncation: it is one term
of a sum of nonnegative terms which the partial product at `r = 1` dominates. -/
private theorem recEsymm_le (D : MLSpectrumData m) (j N : ℕ) : recEsymm D.w j N ≤ PhiR m (-1) := by
  have hle := D.realProd_le (r := 1) zero_le_one N
  rw [D.realProd_eq_sum 1 N] at hle
  rcases le_or_gt j N with hj | hj
  · have hmem : j ∈ range (N + 1) := Finset.mem_range.mpr (by omega)
    have hsum : recEsymm D.w j N * (1 : ℝ) ^ j
        ≤ ∑ i ∈ range (N + 1), recEsymm D.w i N * (1 : ℝ) ^ i :=
      Finset.single_le_sum
        (f := fun i => recEsymm D.w i N * (1 : ℝ) ^ i)
        (fun i _ => mul_nonneg (recEsymm_nonneg D.pos i N) (by positivity)) hmem
    rw [one_pow, mul_one] at hsum
    linarith
  · rw [recEsymm_eq_zero_of_lt hj]
    have hzero : (0 : ℝ) ≤ ∑ i ∈ range (N + 1), recEsymm D.w i N * (1 : ℝ) ^ i :=
      Finset.sum_nonneg fun i _ => mul_nonneg (recEsymm_nonneg D.pos i N) (by positivity)
    linarith

/-- The limits `e_j` of the truncated symmetric functions of the reciprocal zeros. -/
noncomputable def esymm (D : MLSpectrumData m) (j : ℕ) : ℝ := ⨆ N : ℕ, recEsymm D.w j N

/-- **The limits exist.**  `recEsymm` increases in the truncation and is bounded above by the
value of the product at `λ = -1`. -/
theorem tendsto_recEsymm (D : MLSpectrumData m) (j : ℕ) :
    Tendsto (fun N => recEsymm D.w j N) atTop (𝓝 (D.esymm j)) := by
  refine tendsto_atTop_ciSup (recEsymm_mono D.pos j) ⟨PhiR m (-1), ?_⟩
  rintro x ⟨N, rfl⟩
  exact D.recEsymm_le j N

theorem esymm_nonneg (D : MLSpectrumData m) (j : ℕ) : 0 ≤ D.esymm j :=
  ge_of_tendsto' (D.tendsto_recEsymm j) fun N => recEsymm_nonneg D.pos j N

theorem recEsymm_le_esymm (D : MLSpectrumData m) (j N : ℕ) : recEsymm D.w j N ≤ D.esymm j :=
  (recEsymm_mono D.pos j).ge_of_tendsto (D.tendsto_recEsymm j) N

/-- **The generating series of the limits converges**, for every nonnegative `r`: its partial
sums are bounded by the value of the product at `λ = -r`. -/
theorem summable_esymm (D : MLSpectrumData m) {r : ℝ} (hr : 0 ≤ r) :
    Summable fun j : ℕ => D.esymm j * r ^ j := by
  refine summable_of_sum_range_le (c := PhiR m (-r))
    (fun j => mul_nonneg (D.esymm_nonneg j) (by positivity)) ?_
  intro J
  have hlim : Tendsto (fun N => ∑ j ∈ range J, recEsymm D.w j N * r ^ j) atTop
      (𝓝 (∑ j ∈ range J, D.esymm j * r ^ j)) :=
    tendsto_finsetSum _ fun j _ => (D.tendsto_recEsymm j).mul_const (r ^ j)
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop J] with N hN
  have hsub : ∑ j ∈ range J, recEsymm D.w j N * r ^ j
      ≤ ∑ j ∈ range (N + 1), recEsymm D.w j N * r ^ j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      fun j _ _ => mul_nonneg (recEsymm_nonneg D.pos j N) (by positivity)
  have hle := D.realProd_le hr N
  rw [D.realProd_eq_sum r N] at hle
  linarith

/-- **`eq:Phi-sums`**, over the product alone: the existence of the limits `e_j` and the
convergence of their generating series are no longer hypotheses. -/
theorem Phi_sums (D : MLSpectrumData m) (j : ℕ) :
    D.esymm j = (Nat.factorial (m - 1) : ℝ) / (Nat.factorial (m * j + m - 1) : ℝ) :=
  NewtonBoundary.Phi_sums D.one_le D.pos D.tendsto_recEsymm
    (fun _r hr => D.summable_esymm hr) D.prod j

/-- **A uniform lower bound on every zero, from `eq:Phi-sums` alone.**  Each reciprocal zero is a
single positive term of `∑_j w_j^{-1} = Γ(m)/Γ(2m)`, so no zero can be smaller than the reciprocal
of that sum.

This is the one handle on the **initial segment** of the enumeration.  Every estimate in
`MittagLefflerAsymptotic` and `MittagLefflerGap` is asymptotic and silent below its threshold,
which is why the index alignment's finite count is not reachable from them; `eq:Phi-sums` is an
exact identity about the whole zero set at once and says something there.  Measured: the bound is
`(2m-1)!/(m-1)!`, against a first zero at about `(π(3/2-1/m)/\sin(π/m))^m` — at `m = 3`, `60`
against `75.9`, and past `m = 4` the bound already clears the first Rouché disc.
`scripts/check_ml_power_sums.py`. -/
theorem factorial_div_le_w (D : MLSpectrumData m) (j : ℕ) :
    (Nat.factorial (2 * m - 1) : ℝ) / (Nat.factorial (m - 1) : ℝ) ≤ D.w j := by
  -- the single term `w_j⁻¹` sits inside the truncation at `N = j+1`
  have hmem : ({j} : Finset ℕ) ∈ (Finset.range (j + 1)).powersetCard 1 := by
    rw [Finset.mem_powersetCard]
    refine ⟨?_, Finset.card_singleton j⟩
    simp
  have hterm : (D.w j)⁻¹ ≤ recEsymm D.w 1 (j + 1) := by
    rw [recEsymm]
    have hsingle : ∏ i ∈ ({j} : Finset ℕ), (D.w i)⁻¹ = (D.w j)⁻¹ := Finset.prod_singleton _ j
    rw [← hsingle]
    exact Finset.single_le_sum
      (f := fun t => ∏ i ∈ t, (D.w i)⁻¹)
      (fun t _ => Finset.prod_nonneg fun i _ => (inv_pos.mpr (D.pos i)).le) hmem
  have hle : (D.w j)⁻¹
      ≤ (Nat.factorial (m - 1) : ℝ) / (Nat.factorial (2 * m - 1) : ℝ) := by
    have h := hterm.trans (D.recEsymm_le_esymm 1 (j + 1))
    rwa [D.Phi_sums 1, show m * 1 + m - 1 = 2 * m - 1 by omega] at h
  have hApos : (0 : ℝ) < (Nat.factorial (m - 1) : ℝ) / (Nat.factorial (2 * m - 1) : ℝ) := by
    have h1 : (0 : ℝ) < (Nat.factorial (m - 1) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have h2 : (0 : ℝ) < (Nat.factorial (2 * m - 1) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    positivity
  have hpos : (0 : ℝ) < (D.w j)⁻¹ := inv_pos.mpr (D.pos j)
  have h2 := (inv_le_inv₀ hApos hpos).mpr hle
  rwa [inv_inv, inv_div] at h2

/-- **No zero below a level the factorial bound clears.**  The reduction `factorial_div_le_w`
feeds: any level whose `m`-th power is under `(2m-1)!/(m-1)!` lies below every zero.  With the
level taken to be the first Rouché disc's lower edge this is the paper's "the index `j = 0` is
carried by the two-term function alone", and what it then asks of arithmetic is
`(K(3/2-1/m) - a)^m < (2m-1)!/(m-1)!`. -/
theorem lt_w_of_pow_lt (D : MLSpectrumData m) {x : ℝ}
    (hlt : x ^ m < (Nat.factorial (2 * m - 1) : ℝ) / (Nat.factorial (m - 1) : ℝ)) (j : ℕ) :
    x ^ m < D.w j :=
  lt_of_lt_of_le hlt (D.factorial_div_le_w j)

/-- The same read on the `m`-th root, which is the coordinate the two-term zeros live in. -/
theorem lt_rpow_w_of_lt (D : MLSpectrumData m) {x : ℝ} (hx : 0 ≤ x)
    (hlt : x ^ m < (Nat.factorial (2 * m - 1) : ℝ) / (Nat.factorial (m - 1) : ℝ)) (j : ℕ) :
    x < D.w j ^ ((m : ℝ))⁻¹ := by
  have hm : m ≠ 0 := by have := D.two_le; omega
  have hxw : x ^ m < D.w j := D.lt_w_of_pow_lt hlt j
  have hroot : (x ^ m) ^ ((m : ℝ))⁻¹ < (D.w j) ^ ((m : ℝ))⁻¹ := by
    refine Real.rpow_lt_rpow (by positivity) hxw ?_
    have : (0 : ℝ) < m := by positivity
    positivity
  rwa [Real.pow_rpow_inv_natCast hx hm] at hroot

end MLSpectrumData

/-! ## The `m = 2` case, and a non-vacuity check on `prod` -/

/-- The complex sine series, in the alternating form.  Mathlib carries `Complex.hasSum_sinh`;
this is the same statement through `sinh(uI) = (sin u)I`. -/
private theorem hasSum_sin_complex (u : ℂ) :
    HasSum (fun n : ℕ => (-1 : ℂ) ^ n * u ^ (2 * n + 1) / (Nat.factorial (2 * n + 1) : ℂ))
      (Complex.sin u) := by
  have h := Complex.hasSum_sinh (u * Complex.I)
  rw [Complex.sinh_mul_I] at h
  have h2 := h.div_const Complex.I
  have hfun : (fun n : ℕ =>
      ((u * Complex.I) ^ (2 * n + 1) / (Nat.factorial (2 * n + 1) : ℂ)) / Complex.I)
      = fun n : ℕ => (-1 : ℂ) ^ n * u ^ (2 * n + 1) / (Nat.factorial (2 * n + 1) : ℂ) := by
    funext n
    have hfac : ((Nat.factorial (2 * n + 1) : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hI : (Complex.I) ^ (2 * n + 1) = (-1 : ℂ) ^ n * Complex.I := by
      rw [pow_succ, pow_mul, Complex.I_sq]
    rw [mul_pow, hI]
    field_simp
  rw [hfun] at h2
  rwa [mul_div_assoc, div_self Complex.I_ne_zero, mul_one] at h2

/-- `Φ_2(u^2)·u = \sin u`: the series of `eq:Phi-m` at `m = 2` is the sine series with one power
of `u` taken out. -/
theorem Phi_two_mul (u : ℂ) : Phi 2 (u ^ 2) * u = Complex.sin u := by
  have hs := (summable_phiSeries (m := 2) (by norm_num) (u ^ 2)).hasSum
  have hcongr : ∀ j : ℕ, (-(u ^ 2)) ^ j / (Nat.factorial (2 * j + 2 - 1) : ℂ) * u
      = (-1 : ℂ) ^ j * u ^ (2 * j + 1) / (Nat.factorial (2 * j + 1) : ℂ) := by
    intro j
    have hnn : 2 * j + 2 - 1 = 2 * j + 1 := by omega
    have hfac : ((Nat.factorial (2 * j + 1) : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hnn, neg_pow, ← pow_mul, pow_succ]
    field_simp
  have key : HasSum
      (fun j : ℕ => (-1 : ℂ) ^ j * u ^ (2 * j + 1) / (Nat.factorial (2 * j + 1) : ℂ))
      ((∑' j : ℕ, (-(u ^ 2)) ^ j / (Nat.factorial (2 * j + 2 - 1) : ℂ)) * u) := by
    have hmul := hs.mul_right u
    simpa only [hcongr] using hmul
  have huniq := key.unique (hasSum_sin_complex u)
  have hfac : ((Nat.factorial (2 - 1) : ℕ) : ℂ) = 1 := by norm_num
  rw [Phi, hfac, one_mul]
  exact huniq

/-- **`thm:ML-spectrum` at `m = 2`**: `Φ_2` is the real sinc profile of `MittagLeffler`. -/
theorem Phi_two_ofReal (lam : ℝ) : Phi 2 ((lam : ℝ) : ℂ) = ((Phi2 lam : ℝ) : ℂ) := by
  rw [Phi_ofReal (by norm_num) lam]
  congr 1
  rw [Phi2]
  have hidx : ∀ j : ℕ, 2 * j + 2 - 1 = 2 * j + 1 := fun j => by omega
  simp only [hidx]
  norm_num

/-- **A non-vacuity check on the `prod` field.**  At `m = 2` the product field of
`MLSpectrumData` is Euler's sine product with `w_j = π^2(j+1)^2`: the indexing, the quotient and
the limit are exactly the ones a known identity satisfies. -/
theorem tendsto_prod_two (lam : ℂ) :
    Tendsto (fun N => ∏ i ∈ range N,
        (1 - lam / (((Real.pi ^ 2 * ((i : ℝ) + 1) ^ 2 : ℝ)) : ℂ))) atTop (𝓝 (Phi 2 lam)) := by
  obtain ⟨u, hu⟩ : ∃ u : ℂ, u ^ 2 = lam := IsAlgClosed.exists_pow_nat_eq lam (by norm_num)
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  set z : ℂ := u / (Real.pi : ℂ) with hz
  have hfac : ∀ i : ℕ, (1 : ℂ) - z ^ 2 / ((i : ℂ) + 1) ^ 2
      = 1 - lam / (((Real.pi ^ 2 * ((i : ℝ) + 1) ^ 2 : ℝ)) : ℂ) := by
    intro i
    have hipos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have hi : ((i : ℂ) + 1) ≠ 0 := by
      have : (((i : ℝ) + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hipos.ne'
      push_cast at this
      exact this
    rw [hz, ← hu]
    push_cast
    field_simp
  have heuler := Complex.tendsto_euler_sin_prod z
  simp only [hfac] at heuler
  have hpz : (Real.pi : ℂ) * z = u := by
    rw [hz]; field_simp
  rw [hpz] at heuler
  rcases eq_or_ne u 0 with h0 | h0
  · have hlam : lam = 0 := by rw [← hu, h0]; ring
    have hone : ∀ N : ℕ, (∏ i ∈ range N,
        (1 - lam / (((Real.pi ^ 2 * ((i : ℝ) + 1) ^ 2 : ℝ)) : ℂ))) = 1 := by
      intro N
      refine Finset.prod_eq_one fun i _ => ?_
      rw [hlam, zero_div, sub_zero]
    have hPhi : Phi 2 lam = 1 := by
      rw [hlam, Phi]
      have hterm : ∀ j : ℕ, (-(0 : ℂ)) ^ j / (Nat.factorial (2 * j + 2 - 1) : ℂ)
          = if j = 0 then 1 else 0 := by
        intro j
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · norm_num
        · rw [ite_eq_right (by omega), neg_zero, zero_pow (by omega), zero_div]
      rw [tsum_congr hterm, tsum_ite_eq]
      norm_num
    simp only [hone, hPhi]
    exact tendsto_const_nhds
  · have hPhi : Phi 2 lam = Complex.sin u / u := by
      rw [← hu, eq_div_iff h0]
      exact Phi_two_mul u
    rw [hPhi]
    have hdiv := heuler.div_const u
    refine hdiv.congr fun N => ?_
    field_simp

end NewtonBoundary
