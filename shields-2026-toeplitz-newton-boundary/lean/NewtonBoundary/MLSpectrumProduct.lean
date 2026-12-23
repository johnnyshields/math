/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Shields
-/
import NewtonBoundary.MLSpectrum
import Shields.Analysis.Complex.CanonicalProduct
import Mathlib.Analysis.PSeries

/-!
# Three of `thm:ML-spectrum`'s cited inputs are consequences of the fourth

Formalizes `shields-2026-toeplitz-newton-boundary.tex`, `thm:ML-spectrum`.

`MLSpectrum.MLSpectrumData` carried five analytic fields taken from the literature: the
genus-zero product `eq:Phi-product` pointwise (`prod`), the same product locally uniformly
(`prodLU`), that the listed zeros exhaust the zero set (`exhaust`), that each zero is simple
(`simple`), and the Popov--Sedletskii index alignment.

Three of those five are not independent.  Once `prod` is available, `Φ_m` **is** the canonical
product of `Shields.canonicalProduct` over its own zeros, and that object carries the rest:

* `Shields.hasProdLocallyUniformlyOn_canonical` upgrades pointwise convergence to locally
  uniform, so `prodLU` is a theorem;
* `Shields.canonicalProduct_eq_zero_iff` says the product vanishes exactly on the range of its
  nodes, so `exhaust` is a theorem;
* `Shields.deriv_canonicalProduct_ne_zero` says the zeros of a canonical product on *distinct*
  nodes are simple, so `simple` is a theorem — the distinctness being `mono`.

The summability the canonical product needs, `∑ w_j^{-1} < ∞`, comes from the `growth` field
`w_j ≥ (cj)^m`, by comparison with a `p`-series.  That field replaced the alignment, which used
to supply the same growth by putting `w_j^{1/m}` within a fixed radius of a sequence linear in
`j`.  Growth is the weaker statement and it is not cited: `MLSeparation.exists_growth_of_zeros`
reads it off the zero set for `m ≥ 3`, and `MLZeroTwo` has the zeros outright at `m = 2`.

`MLProductData` is therefore the same theorem's hypothesis with the three redundant fields
removed, and `MLProductData.toData` rebuilds the full bundle.  What is left genuinely cited is
Hadamard's factorization of `E_{m,m}` — one statement, not five.  The indexing is no longer among
them: `SmallIndexBase.MLSpectrumData.align_holds_of_three_le` proves it.

Sorry-free.
-/

open Filter Topology Metric Finset

open scoped Real

namespace NewtonBoundary

/-- Local uniformity on every ball about the origin is local uniformity on `ℂ`. -/
theorem tendstoLocallyUniformly_of_ball {ι : Type*} {p : Filter ι} {F : ι → ℂ → ℂ} {f : ℂ → ℂ}
    (h : ∀ R : ℝ, TendstoLocallyUniformlyOn F f p (ball (0 : ℂ) R)) :
    TendstoLocallyUniformly F f p := by
  rw [← tendstoLocallyUniformlyOn_univ]
  intro u hu x _
  have hx : x ∈ ball (0 : ℂ) (‖x‖ + 1) := by
    simp only [mem_ball, dist_zero_right]; linarith
  obtain ⟨t, ht, hev⟩ := h (‖x‖ + 1) u hu x hx
  rw [isOpen_ball.nhdsWithin_eq hx] at ht
  exact ⟨t, by rw [nhdsWithin_univ]; exact ht, hev⟩

/-- The slope of `mlZero` is positive. -/
theorem slope_pos_of_two_le {m : ℕ} (hm : 2 ≤ m) : 0 < Real.pi / Real.sin (Real.pi / m) :=
  div_pos Real.pi_pos (sin_pi_div_pos hm)

/-- **The reduced input of `thm:ML-spectrum`.**  The genus-zero product and the
Popov--Sedletskii enumeration, and nothing else: local uniformity, exhaustion and simplicity
are dropped because `MLProductData.toData` proves them. -/
structure MLProductData (m : ℕ) where
  /-- The zeros of `Φ_m`, in increasing order. -/
  w : ℕ → ℝ
  /-- `2 ≤ m`, the range of `thm:ML-spectrum`. -/
  two_le : 2 ≤ m
  /-- Positivity of the zeros. -/
  pos : ∀ j, 0 < w j
  /-- The enumeration is increasing. -/
  mono : StrictMono w
  /-- **`eq:Phi-product`**, Hadamard's genus-zero factorization, pointwise in `λ`. -/
  prod : ∀ lam : ℂ, Tendsto (fun N => ∏ i ∈ range N, (1 - lam / ((w i : ℝ) : ℂ)))
    atTop (𝓝 (Phi m lam))
  /-- **Linear growth of the zeros**, `w_j ≥ (cj)^m`, which is what the canonical product's
  summability runs on.  This is not a citation: for `m ≥ 3` `MLSeparation.exists_growth_of_zeros`
  reads it off the zero set, the zeros being separated by their own Rouché discs, and at `m = 2`
  `MLZeroTwo` has the zeros outright. -/
  growth : ∃ c : ℝ, 0 < c ∧ ∀ j : ℕ, (c * (j : ℝ)) ^ m ≤ w j

namespace MLProductData

variable {m : ℕ} (D : MLProductData m)

/-- The nodes, as complex numbers. -/
noncomputable def node (j : ℕ) : ℂ := ((D.w j : ℝ) : ℂ)

theorem node_ne_zero (j : ℕ) : D.node j ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (D.pos j).ne'

theorem node_injective : Function.Injective D.node := fun _ _ hij =>
  D.mono.injective (Complex.ofReal_injective hij)

/-! ### Summability of the reciprocal zeros -/

/-- The zeros grow at least like `j^m`, so their reciprocals are summable — which is the
hypothesis `Shields.canonicalProduct` runs on. -/
theorem summable_inv : Summable fun j : ℕ => ‖D.node j‖⁻¹ := by
  obtain ⟨c, hc, hgrow⟩ := D.growth
  rw [← summable_nat_add_iff 1]
  have h0 : Summable fun j : ℕ => (1 : ℝ) / (j : ℝ) ^ m :=
    Real.summable_one_div_nat_pow.mpr (by have := D.two_le; omega)
  have hbound : Summable fun n : ℕ => (c ^ m)⁻¹ * (1 / (((n + 1 : ℕ) : ℝ)) ^ m) :=
    (h0.comp_injective (add_left_injective 1)).mul_left _
  refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_) hbound
  have hwpos : 0 < D.w (j + 1) := D.pos _
  have hnorm : ‖D.node (j + 1)‖ = D.w (j + 1) := by
    rw [node, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hwpos]
  have hjpos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
  have hge : (c * ((j + 1 : ℕ) : ℝ)) ^ m ≤ D.w (j + 1) := hgrow (j + 1)
  have hgepos : (0 : ℝ) < (c * ((j + 1 : ℕ) : ℝ)) ^ m := by positivity
  rw [hnorm]
  calc (D.w (j + 1))⁻¹ ≤ ((c * ((j + 1 : ℕ) : ℝ)) ^ m)⁻¹ := inv_anti₀ hgepos hge
    _ = (c ^ m)⁻¹ * (1 / ((j + 1 : ℕ) : ℝ) ^ m) := by rw [mul_pow]; field_simp

/-! ### The three redundant fields -/

/-- `Φ_m` **is** the canonical product over its zeros: the pointwise product `prod` and the
canonical product have the same partial products. -/
theorem Phi_eq_canonicalProduct (z : ℂ) : Phi m z = Shields.canonicalProduct D.node z := by
  have hmul : Multipliable fun n : ℕ => 1 - z / D.node n :=
    Shields.multipliable_canonical D.summable_inv z
  have h1 : Tendsto (fun N => ∏ i ∈ range N, (1 - z / D.node i)) atTop
      (𝓝 (Shields.canonicalProduct D.node z)) := hmul.hasProd.tendsto_prod_nat
  exact tendsto_nhds_unique (D.prod z) h1

theorem exhaust {z : ℂ} (hz : Phi m z = 0) : ∃ j, z = ((D.w j : ℝ) : ℂ) := by
  rw [D.Phi_eq_canonicalProduct z] at hz
  obtain ⟨j, hj⟩ :=
    (Shields.canonicalProduct_eq_zero_iff D.node_ne_zero D.summable_inv z).mp hz
  exact ⟨j, hj.symm⟩

theorem simple (j : ℕ) :
    ∃ d : ℂ, HasDerivAt (Phi m) d ((D.w j : ℝ) : ℂ) ∧ d ≠ 0 := by
  have hfun : Phi m = Shields.canonicalProduct D.node :=
    funext D.Phi_eq_canonicalProduct
  have hdiff : Differentiable ℂ (Phi m) := by
    rw [hfun]; exact Shields.differentiable_canonicalProduct D.summable_inv
  refine ⟨deriv (Phi m) ((D.w j : ℝ) : ℂ), (hdiff _).hasDerivAt, ?_⟩
  rw [hfun]
  exact Shields.deriv_canonicalProduct_ne_zero D.node_ne_zero D.node_injective D.summable_inv j

theorem prodLU :
    TendstoLocallyUniformly (fun N z => (partialProdPoly D.w N).eval z) (Phi m) atTop := by
  refine tendstoLocallyUniformly_of_ball fun R => ?_
  have hcan := Shields.hasProdLocallyUniformlyOn_canonical D.summable_inv (a := D.node) R
  rw [hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn] at hcan
  -- rewrite the target function and reindex along `Finset.range`
  intro u hu x hx
  obtain ⟨t, ht, hev⟩ := hcan u hu x hx
  refine ⟨t, ht, ?_⟩
  have hrange : Tendsto (Finset.range) atTop atTop := tendsto_finset_range
  filter_upwards [hrange.eventually hev] with N hN y hy
  have hEq : (partialProdPoly D.w N).eval y = ∏ n ∈ Finset.range N, (1 + -(y / D.node n)) := by
    rw [partialProdPoly, Polynomial.eval_map, Polynomial.eval₂_finsetProd]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hwi : ((D.w i : ℝ) : ℂ) ≠ 0 := D.node_ne_zero i
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_one, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, Polynomial.eval₂_X, map_inv₀, Complex.coe_algebraMap]
    rw [node, sub_eq_add_neg, div_eq_inv_mul]
  have hlim : Phi m y = Shields.canonicalProduct D.node y := D.Phi_eq_canonicalProduct y
  have hcan' : Shields.canonicalProduct D.node y = ∏' n, (1 + -(y / D.node n)) :=
    tprod_congr fun n => Shields.one_sub_div_eq D.node y n
  rw [hEq, hlim, hcan']
  exact hN y hy

/-! ### The full bundle, rebuilt -/

/-- **The reduced input rebuilds the full one.**  `prodLU`, `exhaust` and `simple` are theorems,
so `thm:ML-spectrum` rests on two cited statements rather than five. -/
def toData : MLSpectrumData m where
  w := D.w
  two_le := D.two_le
  pos := D.pos
  mono := D.mono
  prod := D.prod
  prodLU := D.prodLU
  exhaust := fun _ hz => D.exhaust hz
  simple := D.simple

@[simp] theorem toData_w : D.toData.w = D.w := rfl

end MLProductData

end NewtonBoundary
