/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import EdreiClass.PickEdrei
import EdreiClass.CanonicalProduct
import Shields.Analysis.Complex.EntirePick

/-!
# `eq:PickR` at an infinite family

`PickEdrei.edreiR` is indexed by `Fin a` and `Fin b`, and that — not a missing theorem — is what
confines `thm:Pick-Edrei` and its two rigidity lemmas to the finite-parameter symbol of
`eq:fAC`.  The paper states them for the whole Schoenberg--Edrei class, where the products may be
infinite and `∑ mᵢ/xᵢ + ∑ nⱼ/yⱼ < ∞` is a conclusion rather than a hypothesis.  This module builds
the infinite `R` and proves what is true of it before any of that summability is *derived*: with
the sum assumed, `R` converges off its poles, vanishes at the origin, and is a Pick function.

Two economies keep it short.

The zero and pole families are the **same** function.  `n z/(z + y) = -(n z/((-y) - z))`, so the
pole terms are `pickTerm` at `x = -y` with a sign, and one summand lemma serves both — including
the imaginary part, where the sign of the summand and the sign of `x` cancel to leave `+n y·Im z`.

The convergence is the Schoenberg--Edrei sum itself.  `z/(xᵢ - z)` is asymptotically `z/xᵢ`, so
`∑ mᵢ/xᵢ < ∞` is exactly what makes the series converge — and the reason is not that the paper's
coordinates avoid regularization but that they **are** it.  `pickTerm_eq_regularized` is the
identity `m z/(x - z) = (m x)(1/(x - z) - 1/x)`: the paper writes the constant `-c/λ` inside the
summand rather than beside it, with weight `c = m x`, the same `atomWeight` the finite
`PickRepresentation` uses.  What genuinely diverges is the **un**regularized `c/(λ - u)`, whose
terms tend to `c/λ = m`.  So `Shields.eq_affine_add_regularizedParts_of_pick` applies to
`edreiRInf` with no change of coordinates at all.

* `pickTerm`, `pickTerm_pole` — one summand, and the pole family as the same function.
* `pickTerm_im` — `Im(m z/(x - z)) = m x·Im z/‖x - z‖²`.
* `summable_pickTerm` — convergence off the poles, from `∑ mᵢ/|xᵢ| < ∞` alone.
* `edreiRInf`, `edreiRInf_zero`, `edreiRInf_im` — `eq:PickR` at the infinite family, its value at
  the origin, and its imaginary part as `Im z` times the positive weight of `eq:Rprime`.
* `edreiRInf_im_nonneg`, `edreiRInf_im_pos` — **the Pick property**, on the closed upper
  half-plane and strictly on the open one.
* `pickTerm_eq_regularized`, `hasSum_regularized_edreiRInf`, `exists_affine_entirePart_of_pick_inf`
  — the coordinate identity, the series in the shape the representation consumes, and the
  representation applied.
* `edreiProductInf`, `neg_mul_logDeriv_edreiProductInf`, `edreiProductInf_converse` — the
  factorization, its `R = -z f'/f`, and `thm:Pick-Edrei`'s converse half.

Both directions of `thm:Pick-Edrei` now run here, with the Schoenberg--Edrei summability as a
**hypothesis**: `edreiProductInf_converse` one way and `exists_eqOn_edreiProductInf_of_pick` the
other, the latter composing the representation (`exists_affine_entirePart_of_pick_inf`), the
vanishing of its constant (`eq_edreiRInf_of_pick` — every regularized summand is `0` at the origin,
and `R(0) = 0`), and the recovery (`eqOn_edreiProductInf_of_neg_mul_logDeriv`).
`lem:circular-rigidity` runs here too (`eq_or_conj_of_norm_eq`, with `eq_or_conj_of_eq` its
equal-value specialization), through the same `eq:angular-monotone` identity `RootCount` uses at
`eq:fAC` — the squared modulus of each factor depending on `z` only through `‖z‖` and `Re z` — with
`Shields.norm_canonicalProduct_eq_exp_tsum_of_ne` carrying it across the infinite product and
`tsum_lt_tsum` supplying strictness.  The parameters are only asked to be **nonnegative**, a
vanishing one contributing the constant factor `1`, so the nondegeneracy hypothesis stays in the
same disjunctive form the finite statement carries: one of `γ`, some `xᵢ`, some `yⱼ` positive.

What is *not* here, and is the paper's real content, is that the summability is a **conclusion**:
that a Schoenberg--Edrei symbol has such a family and that `∑ mᵢ/xᵢ + ∑ nⱼ/yⱼ` converges of its
own accord.  Every statement below takes it as given.

Sorry-free.
-/

open Filter Topology

namespace EdreiClass

namespace PickEdrei

/-- One summand of `eq:PickR`: `m z/(x - z)`.  Written so that the pole terms are the same
function at `x = -y` with a sign (`pickTerm_pole`), which is what lets one lemma serve both
families. -/
noncomputable def pickTerm (x : ℝ) (m : ℕ) (z : ℂ) : ℂ := (m : ℂ) * z / ((x : ℂ) - z)

/-- The pole family is the zero family reflected.  This is an identity, needing no hypothesis:
where the denominators vanish both sides are `0`. -/
theorem pickTerm_pole (y : ℝ) (n : ℕ) (z : ℂ) :
    (n : ℂ) * z / (z + (y : ℂ)) = -pickTerm (-y) n z := by
  rw [pickTerm, show ((-y : ℝ) : ℂ) - z = -(z + (y : ℂ)) by push_cast; ring, div_neg, neg_neg]

/-- **The imaginary part of a summand.**  `Im(m z/(x - z)) = m x·Im z/‖x - z‖²`, so a summand of
`eq:PickR` contributes `Im z` times a term of the weight `eq:Rprime`.  This is `im_mul_div_sub`
with the multiplicity cast, exactly as the finite `im_edreiR` uses it — the infinite family
changes the *summation*, not the summand. -/
theorem pickTerm_im (x : ℝ) (m : ℕ) (z : ℂ) :
    (pickTerm x m z).im = m * x * z.im / Complex.normSq ((x : ℂ) - z) := by
  have hc : ((m : ℕ) : ℂ) = (((m : ℕ) : ℝ) : ℂ) := by push_cast; ring
  rw [pickTerm, hc, im_mul_div_sub]

/-- **Convergence off the poles**, from the Schoenberg--Edrei sum alone.  `z/(xᵢ - z)` is
asymptotically `z/xᵢ`, so `∑ mᵢ/|xᵢ| < ∞` is exactly the right hypothesis and no regularization is
needed.

`|xᵢ| → ∞` is *not* assumed; it is a consequence.  The multiplicities are natural numbers, so
wherever `mᵢ ≥ 1` the summand dominates `1/|xᵢ|`, and a convergent series forces `1/|xᵢ| → 0`
there; wherever `mᵢ = 0` the term is `0` outright.  What cannot be dropped is `xᵢ ≠ 0`: at
`xᵢ = 0` the quotient `mᵢ/|xᵢ|` is `0` by Lean's division convention while the term itself is the
constant `-mᵢ`, so the hypothesis would be satisfied by a series that does not converge.

Stated in `|xᵢ|` rather than `xᵢ` so that the reflected pole family `-yⱼ` is an instance of the
same lemma, as `pickTerm_pole` makes it an instance of the same definition. -/
theorem summable_pickTerm {x : ℕ → ℝ} {m : ℕ → ℕ} (hx0 : ∀ i, x i ≠ 0)
    (hsum : Summable fun i => (m i : ℝ) / |x i|) (z : ℂ) :
    Summable fun i => pickTerm (x i) (m i) z := by
  have hz0 : (0 : ℝ) ≤ ‖z‖ := norm_nonneg z
  have hεpos : (0 : ℝ) < 1 / (2 * ‖z‖ + 1) := by positivity
  refine Summable.of_norm_bounded_eventually (g := fun i => 2 * ‖z‖ * ((m i : ℝ) / |x i|))
    (hsum.mul_left _) ?_
  filter_upwards [hsum.tendsto_cofinite_zero.eventually (gt_mem_nhds hεpos)] with i hi
  have hxi : 0 < |x i| := abs_pos.mpr (hx0 i)
  rcases Nat.eq_zero_or_pos (m i) with hm | hm
  · simp [pickTerm, hm]
  · -- `mᵢ ≥ 1` forces `|xᵢ|` past `2‖z‖`, which is where the comparison lives
    have h1 : 1 / |x i| ≤ (m i : ℝ) / |x i| := by
      gcongr
      exact_mod_cast hm
    have hfar : 2 * ‖z‖ + 1 < |x i| := by
      have h2 : 1 / |x i| < 1 / (2 * ‖z‖ + 1) := lt_of_le_of_lt h1 hi
      by_contra hcon
      push Not at hcon
      have h3 : 1 / (2 * ‖z‖ + 1) ≤ 1 / |x i| := one_div_le_one_div_of_le hxi hcon
      linarith
    have hhalf : |x i| / 2 ≤ ‖(x i : ℂ) - z‖ := by
      have hA : ‖(x i : ℂ)‖ - ‖z‖ ≤ ‖(x i : ℂ) - z‖ := norm_sub_norm_le _ _
      have hB : ‖(x i : ℂ)‖ = |x i| := by rw [Complex.norm_real, Real.norm_eq_abs]
      rw [hB] at hA
      linarith
    have hne : (0 : ℝ) < ‖(x i : ℂ) - z‖ := lt_of_lt_of_le (by linarith) hhalf
    have hnn : 0 ≤ 2 * ‖z‖ * ((m i : ℝ) / |x i|) :=
      mul_nonneg (by positivity) (div_nonneg (Nat.cast_nonneg _) hxi.le)
    have heq : 2 * ‖z‖ * ((m i : ℝ) / |x i|) * (|x i| / 2) = (m i : ℝ) * ‖z‖ := by
      field_simp
    rw [pickTerm, norm_div, norm_mul, Complex.norm_natCast, div_le_iff₀ hne]
    calc (m i : ℝ) * ‖z‖ = 2 * ‖z‖ * ((m i : ℝ) / |x i|) * (|x i| / 2) := heq.symm
      _ ≤ 2 * ‖z‖ * ((m i : ℝ) / |x i|) * ‖(x i : ℂ) - z‖ :=
          mul_le_mul_of_nonneg_left hhalf hnn

/-- **`eq:PickR` at an infinite family**, in the paper's coordinates: the pole sum is the zero sum
reflected, by `pickTerm_pole`. -/
noncomputable def edreiRInf (γ : ℝ) (x : ℕ → ℝ) (m : ℕ → ℕ) (y : ℕ → ℝ) (n : ℕ → ℕ) (z : ℂ) : ℂ :=
  (γ : ℂ) * z + (∑' i, pickTerm (x i) (m i) z) - ∑' j, pickTerm (-(y j)) (n j) z

/-- `R(0) = 0`, which is what pins the constant when the representation is evaluated at the
origin.  Every summand carries a factor `z`, so this needs no summability. -/
theorem edreiRInf_zero (γ : ℝ) (x : ℕ → ℝ) (m : ℕ → ℕ) (y : ℕ → ℝ) (n : ℕ → ℕ) :
    edreiRInf γ x m y n 0 = 0 := by
  simp [edreiRInf, pickTerm]

/-- **`Im R = Im z · R'`**, with `R'` the weight of `eq:Rprime`
`γ + ∑ mᵢxᵢ/‖xᵢ - z‖² + ∑ nⱼyⱼ/‖z + yⱼ‖²`.  The reflection is where the two signs cancel: the
pole summand enters with a minus and its `x` is `-yⱼ`. -/
theorem edreiRInf_im {γ : ℝ} {x : ℕ → ℝ} {m : ℕ → ℕ} {y : ℕ → ℝ} {n : ℕ → ℕ} {z : ℂ}
    (hxs : Summable fun i => pickTerm (x i) (m i) z)
    (hys : Summable fun j => pickTerm (-(y j)) (n j) z) :
    (edreiRInf γ x m y n z).im
      = z.im * γ + ((∑' i, (m i : ℝ) * x i / Complex.normSq ((x i : ℂ) - z)) * z.im
          + (∑' j, (n j : ℝ) * y j / Complex.normSq (((-(y j)) : ℝ) - z)) * z.im) := by
  have hx : (∑' i, pickTerm (x i) (m i) z).im
      = ∑' i, (m i : ℝ) * x i * z.im / Complex.normSq ((x i : ℂ) - z) := by
    rw [Complex.im_tsum hxs]
    exact tsum_congr fun i => pickTerm_im _ _ _
  have hy : (∑' j, pickTerm (-(y j)) (n j) z).im
      = ∑' j, (n j : ℝ) * (-(y j)) * z.im / Complex.normSq (((-(y j)) : ℝ) - z) := by
    rw [Complex.im_tsum hys]
    exact tsum_congr fun j => pickTerm_im _ _ _
  have hxr : (∑' i, (m i : ℝ) * x i * z.im / Complex.normSq ((x i : ℂ) - z))
      = (∑' i, (m i : ℝ) * x i / Complex.normSq ((x i : ℂ) - z)) * z.im := by
    rw [← tsum_mul_right]
    exact tsum_congr fun i => by ring
  have hyr : (∑' j, (n j : ℝ) * (-(y j)) * z.im / Complex.normSq (((-(y j)) : ℝ) - z))
      = -((∑' j, (n j : ℝ) * y j / Complex.normSq (((-(y j)) : ℝ) - z)) * z.im) := by
    rw [← tsum_mul_right, ← tsum_neg]
    exact tsum_congr fun j => by ring
  simp only [edreiRInf, Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero, hx, hy, hxr, hyr]
  ring

/-- **The Pick property at an infinite family.**  With `γ ≥ 0` and all `xᵢ, yⱼ > 0`, the weight of
`eq:Rprime` is a sum of nonnegative terms, so `Im R ≥ 0` wherever `Im z ≥ 0`. -/
theorem edreiRInf_im_nonneg {γ : ℝ} {x : ℕ → ℝ} {m : ℕ → ℕ} {y : ℕ → ℝ} {n : ℕ → ℕ} {z : ℂ}
    (hγ : 0 ≤ γ) (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 < y j) (hz : 0 ≤ z.im)
    (hxs : Summable fun i => pickTerm (x i) (m i) z)
    (hys : Summable fun j => pickTerm (-(y j)) (n j) z) :
    0 ≤ (edreiRInf γ x m y n z).im := by
  rw [edreiRInf_im hxs hys]
  have h1 : (0 : ℝ) ≤ ∑' i, (m i : ℝ) * x i / Complex.normSq ((x i : ℂ) - z) :=
    tsum_nonneg fun i =>
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hx i).le) (Complex.normSq_nonneg _)
  have h2 : (0 : ℝ) ≤ ∑' j, (n j : ℝ) * y j / Complex.normSq (((-(y j)) : ℝ) - z) :=
    tsum_nonneg fun j =>
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hy j).le) (Complex.normSq_nonneg _)
  have := mul_nonneg h1 hz
  have := mul_nonneg h2 hz
  have := mul_nonneg hz hγ
  linarith

/-! ### The summands are logarithmic derivatives of Edrei factors

`eq:PickR` is `R = -z f'/f` for the factorization `eq:Pick-factorization`, and Mathlib's
`logDeriv_tprod_eq_tsum` turns a locally uniformly convergent product's logarithmic derivative into
the sum of its factors'.  What is left to connect that to `edreiRInf` is one computation per factor
shape, and it is the same computation twice: a zero factor `(1 - w/x)^m` and a pole factor
`(1 + w/y)^{-n}` differ only in the sign of the reciprocal of the point.
-/

/-- **The zero factor's logarithmic derivative is an `eq:PickR` summand.**  For
`g(w) = (1 - w/x)^m`, `-z·(g'/g)(z) = m z/(x - z)`, which is `pickTerm x m z`. -/
theorem neg_mul_logDeriv_zeroFactor (x : ℝ) (m : ℕ) (z : ℂ) (hx : (x : ℂ) ≠ 0)
    (hz : (x : ℂ) - z ≠ 0) :
    -z * logDeriv (fun w : ℂ => (1 - w / (x : ℂ)) ^ m) z = pickTerm x m z := by
  have hdf : DifferentiableAt ℂ (fun w : ℂ => 1 - w / (x : ℂ)) z :=
    (differentiableAt_const 1).sub (differentiableAt_id.div_const _)
  have hval : (1 : ℂ) - z / (x : ℂ) = ((x : ℂ) - z) / (x : ℂ) := by field_simp
  have hd : deriv (fun w : ℂ => 1 - w / (x : ℂ)) z = -(1 / (x : ℂ)) := by
    simp [deriv_div_const]
  have hlog : logDeriv (fun w : ℂ => 1 - w / (x : ℂ)) z = -1 / ((x : ℂ) - z) := by
    rw [logDeriv_apply, hd, hval]
    field_simp
  rw [logDeriv_fun_pow hdf, hlog, pickTerm]
  field_simp

/-- **The pole factor's logarithmic derivative is the other `eq:PickR` summand.**  For
`g(w) = (1 + w/y)^{-n}`, `-z·(g'/g)(z) = n z/(z + y)`, which is `-pickTerm (-y) n z` by
`pickTerm_pole`.  The negative exponent is the factor sitting in the denominator of
`eq:Pick-factorization`. -/
theorem neg_mul_logDeriv_poleFactor (y : ℝ) (n : ℕ) (z : ℂ) (hy : (y : ℂ) ≠ 0)
    (hz : z + (y : ℂ) ≠ 0) :
    -z * logDeriv (fun w : ℂ => (1 + w / (y : ℂ)) ^ (-(n : ℤ))) z
      = (n : ℂ) * z / (z + (y : ℂ)) := by
  have hdf : DifferentiableAt ℂ (fun w : ℂ => 1 + w / (y : ℂ)) z :=
    (differentiableAt_const 1).add (differentiableAt_id.div_const _)
  have hval : (1 : ℂ) + z / (y : ℂ) = (z + (y : ℂ)) / (y : ℂ) := by field_simp; ring
  have hd : deriv (fun w : ℂ => 1 + w / (y : ℂ)) z = 1 / (y : ℂ) := by
    simp [deriv_div_const]
  have hlog : logDeriv (fun w : ℂ => 1 + w / (y : ℂ)) z = 1 / (z + (y : ℂ)) := by
    rw [logDeriv_apply, hd, hval]
    field_simp
  rw [logDeriv_fun_zpow hdf, hlog]
  field_simp
  push_cast
  ring

/-- A summand of `eq:PickR` is real meromorphic: the point and the multiplicity are real, so
conjugation passes straight through. -/
theorem pickTerm_conj (x : ℝ) (m : ℕ) (z : ℂ) :
    pickTerm x m ((starRingEnd ℂ) z) = (starRingEnd ℂ) (pickTerm x m z) := by
  rw [pickTerm, pickTerm, map_div₀, map_mul, map_sub, Complex.conj_ofReal, Complex.conj_natCast]

/-- **`eq:PickR` is real meromorphic**, `R(z̄) = R(z)‾`.  Termwise by `pickTerm_conj`, and
conjugation passes through the series because it is a continuous ring homomorphism. -/
theorem edreiRInf_conj {γ : ℝ} {x y : ℕ → ℝ} {m n : ℕ → ℕ} {z : ℂ}
    (hxs : Summable fun i => pickTerm (x i) (m i) z)
    (hys : Summable fun j => pickTerm (-(y j)) (n j) z) :
    edreiRInf γ x m y n ((starRingEnd ℂ) z) = (starRingEnd ℂ) (edreiRInf γ x m y n z) := by
  have hx : (∑' i, pickTerm (x i) (m i) ((starRingEnd ℂ) z))
      = (starRingEnd ℂ) (∑' i, pickTerm (x i) (m i) z) := by
    rw [hxs.map_tsum (starRingEnd ℂ) Complex.continuous_conj]
    exact tsum_congr fun i => pickTerm_conj _ _ _
  have hy : (∑' j, pickTerm (-(y j)) (n j) ((starRingEnd ℂ) z))
      = (starRingEnd ℂ) (∑' j, pickTerm (-(y j)) (n j) z) := by
    rw [hys.map_tsum (starRingEnd ℂ) Complex.continuous_conj]
    exact tsum_congr fun j => pickTerm_conj _ _ _
  rw [edreiRInf, edreiRInf, hx, hy, map_sub, map_add, map_mul, Complex.conj_ofReal]

/-! ### The paper's coordinates are the regularized partial fractions

`Shields.eq_affine_add_regularizedParts_of_pick` proves the entire part of an infinite-atom Pick
function affine, and it consumes the series in the **regularized** form
`cᵢ(1/(λᵢ - u) - 1/λᵢ)`.  That is not a different coordinate system from the paper's.  Termwise,

  `m z/(x - z) = (m x)·(1/(x - z) - 1/x)`,

so a summand of `eq:PickR` **is** the regularized partial fraction at the pole `x` with weight
`m x` — the same `atomWeight` the finite `PickRepresentation` uses.  Nothing has to be re-summed
or re-grouped, and the correction is worth stating: the paper's coordinates do not avoid
regularization, they *are* it, written so that the constant `-cᵢ/λᵢ` sits inside the summand
rather than beside it.  What genuinely fails to converge is the **un**regularized `cᵢ/(λᵢ - u)`,
whose terms tend to `cᵢ/λᵢ`… which is `mᵢ`, not `0`.
-/

/-- The poles of `R` at an infinite family: the zeros `xᵢ` and the poles `-yⱼ`.  The infinite
counterpart of `atomPoint`. -/
def atomPointInf (x y : ℕ → ℝ) : ℕ ⊕ ℕ → ℝ := Sum.elim x fun j => -(y j)

/-- The weight at each pole, `mᵢxᵢ` and `nⱼyⱼ`.  The infinite counterpart of `atomWeight`. -/
def atomWeightInf (x : ℕ → ℝ) (m : ℕ → ℕ) (y : ℕ → ℝ) (n : ℕ → ℕ) : ℕ ⊕ ℕ → ℝ :=
  Sum.elim (fun i => (m i : ℝ) * x i) fun j => (n j : ℝ) * y j

theorem atomWeightInf_nonneg {x y : ℕ → ℝ} {m n : ℕ → ℕ}
    (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 < y j) :
    ∀ k, 0 ≤ atomWeightInf x m y n k := by
  rintro (i | j)
  · exact mul_nonneg (Nat.cast_nonneg _) (hx i).le
  · exact mul_nonneg (Nat.cast_nonneg _) (hy j).le

theorem atomPointInf_ne_zero {x y : ℕ → ℝ} (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 < y j) :
    ∀ k, atomPointInf x y k ≠ 0 := by
  rintro (i | j)
  · exact (hx i).ne'
  · exact neg_ne_zero.mpr (hy j).ne'

/-- **A summand of `eq:PickR` is a regularized partial fraction.**  `m z/(x - z)` and
`(m x)(1/(x - z) - 1/x)` are the same number, so the paper's coordinates carry the regularization
inside the summand. -/
theorem pickTerm_eq_regularized {x : ℝ} (hx : (x : ℂ) ≠ 0) (m : ℕ) {z : ℂ}
    (hz : (x : ℂ) ≠ z) :
    pickTerm x m z = (((m : ℝ) * x : ℝ) : ℂ) * (1 / ((x : ℂ) - z) - 1 / (x : ℂ)) := by
  have hxz : (x : ℂ) - z ≠ 0 := sub_ne_zero.mpr hz
  rw [pickTerm]
  push_cast
  field_simp
  ring

/-- The pole family's summand, with the sign `edreiRInf` gives it: the reflected point `-y`
carries weight `n y`, again nonnegative. -/
theorem neg_pickTerm_eq_regularized {y : ℝ} (hy : (y : ℂ) ≠ 0) (n : ℕ) {z : ℂ}
    (hz : ((-(y) : ℝ) : ℂ) ≠ z) :
    -pickTerm (-y) n z
      = (((n : ℝ) * y : ℝ) : ℂ)
        * (1 / (((-(y) : ℝ) : ℂ) - z) - 1 / (((-(y) : ℝ) : ℂ))) := by
  have hy' : (((-(y) : ℝ)) : ℂ) ≠ 0 := by push_cast; simpa using hy
  rw [pickTerm_eq_regularized hy' n hz]
  push_cast
  ring

/-- **`edreiRInf`'s series in the shape `Shields.eq_affine_add_regularizedParts_of_pick`
consumes**, over the combined pole set and with the entire part `γz` split off.  The two families
are joined by `HasSum.sum`; the identity behind it is termwise, so no rearrangement is involved. -/
theorem hasSum_regularized_edreiRInf {γ : ℝ} {x y : ℕ → ℝ} {m n : ℕ → ℕ} {z : ℂ}
    (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 < y j)
    (hzx : ∀ i, (x i : ℂ) ≠ z) (hzy : ∀ j, ((-(y j) : ℝ) : ℂ) ≠ z)
    (hxs : Summable fun i => pickTerm (x i) (m i) z)
    (hys : Summable fun j => pickTerm (-(y j)) (n j) z) :
    HasSum (fun k : ℕ ⊕ ℕ => ((atomWeightInf x m y n k : ℝ) : ℂ)
        * (1 / (((atomPointInf x y k : ℝ) : ℂ) - z) - 1 / ((atomPointInf x y k : ℝ) : ℂ)))
      (edreiRInf γ x m y n z - (γ : ℂ) * z) := by
  have hxc : ∀ i, ((x i : ℝ) : ℂ) ≠ 0 := fun i => by simpa using (hx i).ne'
  have hyc : ∀ j, ((y j : ℝ) : ℂ) ≠ 0 := fun j => by simpa using (hy j).ne'
  set F : ℕ ⊕ ℕ → ℂ := fun k => ((atomWeightInf x m y n k : ℝ) : ℂ)
      * (1 / (((atomPointInf x y k : ℝ) : ℂ) - z) - 1 / ((atomPointInf x y k : ℝ) : ℂ)) with hF
  have hl : HasSum (F ∘ Sum.inl) (∑' i, pickTerm (x i) (m i) z) :=
    hxs.hasSum.congr_fun fun i => (pickTerm_eq_regularized (hxc i) (m i) (hzx i)).symm
  have hr : HasSum (F ∘ Sum.inr) (-∑' j, pickTerm (-(y j)) (n j) z) :=
    hys.hasSum.neg.congr_fun fun j => (neg_pickTerm_eq_regularized (hyc j) (n j) (hzy j)).symm
  have hval : edreiRInf γ x m y n z - (γ : ℂ) * z
      = (∑' i, pickTerm (x i) (m i) z) + -∑' j, pickTerm (-(y j)) (n j) z := by
    rw [edreiRInf]; ring
  rw [hval]
  exact HasSum.sum hl hr

/-- The Schoenberg--Edrei sum in the shape the representation's integrability condition takes:
`cₖ/λₖ² = mᵢ/xᵢ` at a zero and `nⱼ/yⱼ` at a pole, so the condition **is** the sum, not a second
hypothesis. -/
theorem hasSum_atomWeightInf_div_sq {x y : ℕ → ℝ} {m n : ℕ → ℕ} {A B : ℝ}
    (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 < y j)
    (ha : HasSum (fun i => (m i : ℝ) / x i) A) (hb : HasSum (fun j => (n j : ℝ) / y j) B) :
    HasSum (fun k => atomWeightInf x m y n k / atomPointInf x y k ^ 2) (A + B) := by
  set G : ℕ ⊕ ℕ → ℝ := fun k => atomWeightInf x m y n k / atomPointInf x y k ^ 2 with hG
  have hl : HasSum (G ∘ Sum.inl) A := by
    refine ha.congr_fun fun i => ?_
    have hxi : x i ≠ 0 := (hx i).ne'
    change (m i : ℝ) * x i / x i ^ 2 = (m i : ℝ) / x i
    field_simp
  have hr : HasSum (G ∘ Sum.inr) B := by
    refine hb.congr_fun fun j => ?_
    have hyj : y j ≠ 0 := (hy j).ne'
    change (n j : ℝ) * y j / (-(y j)) ^ 2 = (n j : ℝ) / y j
    field_simp
  exact HasSum.sum hl hr

/-- **The forward direction's analytic step at an infinite family.**  A function `R` meromorphic
with the Edrei pole data — simple poles at the `xᵢ` and `-yⱼ` with residues `-mᵢxᵢ` and `-nⱼyⱼ`,
exhibited through an entire remainder `E`, which assumes nothing about the entire part — real on
the axis and with nonnegative imaginary part above it, has `E(u) = γu + b` with `γ ≥ 0`.

This is `Shields.eq_affine_add_regularizedParts_of_pick` at `c = atomWeightInf`,
`λ = atomPointInf`, and what makes it applicable is `pickTerm_eq_regularized`: the paper's summands
already **are** the regularized partial fractions, so no change of coordinates intervenes.  The
integrability condition `∑ cₖ/λₖ² < ∞` is the Schoenberg--Edrei sum itself. -/
theorem exists_affine_entirePart_of_pick_inf {x y : ℕ → ℝ} {m n : ℕ → ℕ} {R E : ℂ → ℂ} {A B : ℝ}
    (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 < y j) (hE : Differentiable ℂ E)
    (ha : HasSum (fun i => (m i : ℝ) / x i) A) (hb : HasSum (fun j => (n j : ℝ) / y j) B)
    (hsplit : ∀ u : ℂ, (∀ k, ((atomPointInf x y k : ℝ) : ℂ) ≠ u) →
      HasSum (fun k => ((atomWeightInf x m y n k : ℝ) : ℂ)
        * (1 / (((atomPointInf x y k : ℝ) : ℂ) - u) - 1 / ((atomPointInf x y k : ℝ) : ℂ)))
        (R u - E u))
    (hconjR : ∀ u : ℂ, (∀ k, ((atomPointInf x y k : ℝ) : ℂ) ≠ u) →
      R ((starRingEnd ℂ) u) = (starRingEnd ℂ) (R u))
    (hpick : ∀ z : ℂ, 0 < z.im → 0 ≤ (R z).im) :
    ∃ γ b : ℝ, 0 ≤ γ ∧ ∀ u : ℂ, E u = (γ : ℂ) * u + (b : ℂ) :=
  Shields.eq_affine_add_regularizedParts_of_pick
    (atomWeightInf_nonneg hx hy) (atomPointInf_ne_zero hx hy) hE
    (hasSum_atomWeightInf_div_sq hx hy ha hb) hsplit hconjR hpick

/-- **The hypothesis set is satisfiable, and `edreiRInf` is what satisfies it**: its split has
entire part `γz` exactly, so nothing in `exists_affine_entirePart_of_pick_inf` is vacuous and the
entire part it produces is the right one.  The infinite counterpart of
`PickRepresentation.split_edreiProduct`. -/
theorem split_edreiRInf {γ : ℝ} {x y : ℕ → ℝ} {m n : ℕ → ℕ}
    (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 < y j)
    (hxs : Summable fun i => (m i : ℝ) / |x i|)
    (hys : Summable fun j => (n j : ℝ) / |y j|) :
    ∀ u : ℂ, (∀ k, ((atomPointInf x y k : ℝ) : ℂ) ≠ u) →
      HasSum (fun k => ((atomWeightInf x m y n k : ℝ) : ℂ)
        * (1 / (((atomPointInf x y k : ℝ) : ℂ) - u) - 1 / ((atomPointInf x y k : ℝ) : ℂ)))
        (edreiRInf γ x m y n u - (γ : ℂ) * u) := by
  intro u hu
  have hys' : Summable fun j => (n j : ℝ) / |(-(y j))| :=
    hys.congr fun j => by rw [abs_neg]
  exact hasSum_regularized_edreiRInf hx hy (fun i => hu (Sum.inl i)) (fun j => hu (Sum.inr j))
    (summable_pickTerm (fun i => (hx i).ne') hxs u)
    (summable_pickTerm (fun j => (neg_lt_zero.mpr (hy j)).ne) hys' u)

/-! ### The infinite factorization, and its `R = -z f'/f`

`Shields.logDeriv_canonicalProduct` gives `F'/F = -∑ (aₙ - z)⁻¹` for the genus-zero product, which
is one multiplication away from the `eq:PickR` summands.  With the zeros and poles listed **with
multiplicity** — `xᵢ` repeated `mᵢ` times — every multiplicity is `1` and the whole of
`eq:Pick-factorization` at an infinite family is `edreiProductInf`, whose `-z f'/f` is exactly
`edreiRInf`.

The summability hypothesis is the same object in two spellings: `Summable (‖xᵢ‖⁻¹)` here and
`Summable (mᵢ/|xᵢ|)` in `summable_pickTerm` are the Schoenberg--Edrei sum, the multiplicities
having moved from the coefficients into the repetitions of the list.
-/

/-- **The zero half of `eq:PickR` is the canonical product's `-z f'/f`.**  One multiplication
turns `Shields.logDeriv_canonicalProduct` into the sum of `pickTerm`s. -/
theorem neg_mul_logDeriv_canonicalProduct {x : ℕ → ℝ} (hx : ∀ i, (x i : ℂ) ≠ 0)
    (hsum : Summable fun i => ‖(x i : ℂ)‖⁻¹) {z : ℂ} (hz : ∀ i, (x i : ℂ) ≠ z) :
    -z * logDeriv (Shields.canonicalProduct fun i => (x i : ℂ)) z
      = ∑' i, pickTerm (x i) 1 z := by
  have hcollect : -z * -(∑' n, ((x n : ℂ) - z)⁻¹) = ∑' n, z * ((x n : ℂ) - z)⁻¹ := by
    rw [neg_mul_neg, ← tsum_mul_left]
  rw [Shields.logDeriv_canonicalProduct hx hsum hz, hcollect]
  exact tsum_congr fun i => by rw [pickTerm, Nat.cast_one, one_mul, div_eq_mul_inv]

/-- **`eq:Pick-factorization` at an infinite family**, zeros and poles listed with multiplicity.
The pole product is the canonical product at the reflected points: `∏(1 - z/(-yⱼ)) = ∏(1 +
z/yⱼ)`. -/
noncomputable def edreiProductInf (γ : ℝ) (x y : ℕ → ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-(γ : ℂ) * z) * Shields.canonicalProduct (fun i => (x i : ℂ)) z
    / Shields.canonicalProduct (fun j => ((-(y j) : ℝ) : ℂ)) z

/-- `f(0) = 1`, the normalization of `thm:Pick-Edrei`.  Every factor is `1` at the origin, so this
needs no summability. -/
theorem edreiProductInf_zero (γ : ℝ) (x y : ℕ → ℝ) : edreiProductInf γ x y 0 = 1 := by
  simp [edreiProductInf, Shields.canonicalProduct]

/-- **`R = -z f'/f` for the infinite factorization is `edreiRInf`.**  The exponential contributes
`γz`, the zero product the first series, the pole product the second with its sign. -/
theorem neg_mul_logDeriv_edreiProductInf {γ : ℝ} {x y : ℕ → ℝ}
    (hx : ∀ i, (x i : ℂ) ≠ 0) (hy : ∀ j, ((-(y j) : ℝ) : ℂ) ≠ 0)
    (hxs : Summable fun i => ‖(x i : ℂ)‖⁻¹) (hys : Summable fun j => ‖((-(y j) : ℝ) : ℂ)‖⁻¹)
    {z : ℂ} (hzx : ∀ i, (x i : ℂ) ≠ z) (hzy : ∀ j, ((-(y j) : ℝ) : ℂ) ≠ z) :
    -z * logDeriv (edreiProductInf γ x y) z
      = edreiRInf γ x (fun _ => 1) y (fun _ => 1) z := by
  set Px : ℂ → ℂ := Shields.canonicalProduct fun i => (x i : ℂ) with hPx
  set Py : ℂ → ℂ := Shields.canonicalProduct fun j => ((-(y j) : ℝ) : ℂ) with hPy
  have hPx0 : Px z ≠ 0 := Shields.canonicalProduct_ne_zero hx hxs hzx
  have hPy0 : Py z ≠ 0 := Shields.canonicalProduct_ne_zero hy hys hzy
  have hPxd : DifferentiableAt ℂ Px z := Shields.differentiable_canonicalProduct hxs z
  have hPyd : DifferentiableAt ℂ Py z := Shields.differentiable_canonicalProduct hys z
  have hE0 : Complex.exp (-(γ : ℂ) * z) ≠ 0 := Complex.exp_ne_zero _
  have hEd : DifferentiableAt ℂ (fun w : ℂ => Complex.exp (-(γ : ℂ) * w)) z :=
    ((differentiableAt_id.const_mul _).cexp)
  have hElog : logDeriv (fun w : ℂ => Complex.exp (-(γ : ℂ) * w)) z = -(γ : ℂ) := by
    have hd : HasDerivAt (fun w : ℂ => Complex.exp (-(γ : ℂ) * w))
        (Complex.exp (-(γ : ℂ) * z) * -(γ : ℂ)) z := by
      simpa [mul_comm] using ((hasDerivAt_id z).const_mul (-(γ : ℂ))).cexp
    rw [logDeriv_apply, hd.deriv]
    field_simp
  have hnum : Complex.exp (-(γ : ℂ) * z) * Px z ≠ 0 := mul_ne_zero hE0 hPx0
  have hsplit : logDeriv (edreiProductInf γ x y) z
      = (logDeriv (fun w : ℂ => Complex.exp (-(γ : ℂ) * w)) z + logDeriv Px z) - logDeriv Py z := by
    rw [show (edreiProductInf γ x y)
        = fun w : ℂ => (Complex.exp (-(γ : ℂ) * w) * Px w) / Py w from rfl,
      logDeriv_fun_div (f := fun w : ℂ => Complex.exp (-(γ : ℂ) * w) * Px w) (g := Py) z hnum hPy0
        (hEd.mul hPxd) hPyd,
      logDeriv_fun_mul (f := fun w : ℂ => Complex.exp (-(γ : ℂ) * w)) (g := Px) z hE0 hPx0 hEd hPxd]
  rw [hsplit, hElog, edreiRInf]
  have hzero := neg_mul_logDeriv_canonicalProduct hx hxs hzx (z := z)
  have hpole := neg_mul_logDeriv_canonicalProduct (x := fun j => -(y j)) hy hys hzy (z := z)
  rw [← hPx] at hzero
  rw [← hPy] at hpole
  linear_combination hzero - hpole

/-- The weight of `eq:Rprime` is summable wherever the series is, off the real axis.  Every
summand's imaginary part is `Im z` times a weight term, so one divides by `Im z`.  No new
hypothesis: this is `hxs` read through `Complex.imCLM`. -/
theorem summable_weight_of_summable_pickTerm {x : ℕ → ℝ} {m : ℕ → ℕ} {z : ℂ} (hz : z.im ≠ 0)
    (h : Summable fun i => pickTerm (x i) (m i) z) :
    Summable fun i => (m i : ℝ) * x i / Complex.normSq ((x i : ℂ) - z) := by
  have him : Summable fun i => (pickTerm (x i) (m i) z).im :=
    (Complex.imCLM.hasSum h.hasSum).summable
  have hrw : ∀ i, (pickTerm (x i) (m i) z).im
      = z.im * ((m i : ℝ) * x i / Complex.normSq ((x i : ℂ) - z)) := by
    intro i
    rw [pickTerm_im]
    ring
  have := (him.congr hrw).mul_left z.im⁻¹
  refine this.congr fun i => ?_
  field_simp

/-- **`lem:pick-rigidity`'s Pick half at an infinite family**: `Im R > 0` on the *open* upper
half-plane, once the family is nondegenerate.  `edreiRInf_im_nonneg` gives `≥`; the strictness
comes from a single positive term, which needs the weight series to be summable — and it is,
by `summable_weight_of_summable_pickTerm`, with no hypothesis the statement did not already
carry. -/
theorem edreiRInf_im_pos {γ : ℝ} {x y : ℕ → ℝ} {m n : ℕ → ℕ} {z : ℂ}
    (hγ : 0 ≤ γ) (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 < y j) (hz : 0 < z.im)
    (hxs : Summable fun i => pickTerm (x i) (m i) z)
    (hys : Summable fun j => pickTerm (-(y j)) (n j) z)
    (hnd : 0 < γ ∨ (∃ i, m i ≠ 0) ∨ ∃ j, n j ≠ 0) :
    0 < (edreiRInf γ x m y n z).im := by
  have hzne : z.im ≠ 0 := hz.ne'
  set A : ℝ := ∑' i, (m i : ℝ) * x i / Complex.normSq ((x i : ℂ) - z) with hA
  set B : ℝ := ∑' j, (n j : ℝ) * y j / Complex.normSq (((-(y j)) : ℝ) - z) with hB
  have hAterm : ∀ i, 0 ≤ (m i : ℝ) * x i / Complex.normSq ((x i : ℂ) - z) := fun i =>
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hx i).le) (Complex.normSq_nonneg _)
  have hBterm : ∀ j, 0 ≤ (n j : ℝ) * y j / Complex.normSq (((-(y j)) : ℝ) - z) := fun j =>
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hy j).le) (Complex.normSq_nonneg _)
  have hA0 : 0 ≤ A := tsum_nonneg hAterm
  have hB0 : 0 ≤ B := tsum_nonneg hBterm
  have hAs : Summable fun i => (m i : ℝ) * x i / Complex.normSq ((x i : ℂ) - z) :=
    summable_weight_of_summable_pickTerm hzne hxs
  have hBs : Summable fun j => (n j : ℝ) * y j / Complex.normSq (((-(y j)) : ℝ) - z) := by
    have h0 := summable_weight_of_summable_pickTerm (x := fun j => -(y j)) hzne hys
    exact h0.neg.congr fun j => by ring
  rw [edreiRInf_im hxs hys, ← hA, ← hB]
  rcases hnd with hg | hi | hj
  · nlinarith [mul_nonneg hA0 hz.le, mul_nonneg hB0 hz.le]
  · obtain ⟨i, hi⟩ := hi
    have hpos : 0 < (m i : ℝ) * x i / Complex.normSq ((x i : ℂ) - z) := by
      have hnum : 0 < (m i : ℝ) * x i :=
        mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hi) (hx i)
      have hden : 0 < Complex.normSq ((x i : ℂ) - z) := by
        refine Complex.normSq_pos.mpr (sub_ne_zero.mpr ?_)
        intro hcon
        exact hzne (by rw [← hcon]; simp)
      exact div_pos hnum hden
    have hle : (m i : ℝ) * x i / Complex.normSq ((x i : ℂ) - z) ≤ A :=
      hAs.le_tsum i fun j _ => hAterm j
    nlinarith [mul_nonneg hB0 hz.le]
  · obtain ⟨j, hj⟩ := hj
    have hpos : 0 < (n j : ℝ) * y j / Complex.normSq (((-(y j)) : ℝ) - z) := by
      have hnum : 0 < (n j : ℝ) * y j :=
        mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hj) (hy j)
      have hden : 0 < Complex.normSq (((-(y j)) : ℝ) - z) := by
        refine Complex.normSq_pos.mpr (sub_ne_zero.mpr ?_)
        intro hcon
        exact hzne (by rw [← hcon]; simp)
      exact div_pos hnum hden
    have hle : (n j : ℝ) * y j / Complex.normSq (((-(y j)) : ℝ) - z) ≤ B :=
      hBs.le_tsum j fun k _ => hBterm k
    nlinarith [mul_nonneg hA0 hz.le]

/-- **The entire part is `γz`, with no constant.**  Evaluating the split at the origin: every
regularized summand `c(1/(λ - 0) - 1/λ)` vanishes there, so `R(0) = E(0) = b`, and `R(0) = 0` for
`R = -z f'/f`.  That is what the regularization buys — in the unregularized coordinates the
constant survives and has to be computed separately, which is what `PickRepresentation`'s `c₀` is
and why it equals `Σⱼnⱼ - Σᵢmᵢ` there.

The conclusion is `R = edreiRInf` off the atoms, by uniqueness of sums against
`split_edreiRInf`. -/
theorem eq_edreiRInf_of_pick {x y : ℕ → ℝ} {m n : ℕ → ℕ} {R E : ℂ → ℂ} {A B : ℝ}
    (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 < y j) (hE : Differentiable ℂ E)
    (ha : HasSum (fun i => (m i : ℝ) / x i) A) (hb : HasSum (fun j => (n j : ℝ) / y j) B)
    (hsplit : ∀ u : ℂ, (∀ k, ((atomPointInf x y k : ℝ) : ℂ) ≠ u) →
      HasSum (fun k => ((atomWeightInf x m y n k : ℝ) : ℂ)
        * (1 / (((atomPointInf x y k : ℝ) : ℂ) - u) - 1 / ((atomPointInf x y k : ℝ) : ℂ)))
        (R u - E u))
    (hconjR : ∀ u : ℂ, (∀ k, ((atomPointInf x y k : ℝ) : ℂ) ≠ u) →
      R ((starRingEnd ℂ) u) = (starRingEnd ℂ) (R u))
    (hpick : ∀ z : ℂ, 0 < z.im → 0 ≤ (R z).im) (hR0 : R 0 = 0) :
    ∃ γ : ℝ, 0 ≤ γ ∧ ∀ u : ℂ, (∀ k, ((atomPointInf x y k : ℝ) : ℂ) ≠ u) →
      R u = edreiRInf γ x m y n u := by
  obtain ⟨γ, b, hγ, haff⟩ :=
    exists_affine_entirePart_of_pick_inf hx hy hE ha hb hsplit hconjR hpick
  -- the atoms miss the origin, so the split may be evaluated there
  have hatom0 : ∀ k, ((atomPointInf x y k : ℝ) : ℂ) ≠ 0 := fun k => by
    simpa using atomPointInf_ne_zero hx hy k
  have hzeroSum : HasSum (fun k : ℕ ⊕ ℕ => ((atomWeightInf x m y n k : ℝ) : ℂ)
      * (1 / (((atomPointInf x y k : ℝ) : ℂ) - 0) - 1 / ((atomPointInf x y k : ℝ) : ℂ)))
      0 := by
    have : (fun k : ℕ ⊕ ℕ => ((atomWeightInf x m y n k : ℝ) : ℂ)
        * (1 / (((atomPointInf x y k : ℝ) : ℂ) - 0) - 1 / ((atomPointInf x y k : ℝ) : ℂ)))
        = fun _ => (0 : ℂ) := by
      funext k; rw [sub_zero, sub_self, mul_zero]
    rw [this]
    exact hasSum_zero
  have hb0 : b = 0 := by
    have huniq := (hsplit 0 hatom0).unique hzeroSum
    rw [hR0, haff 0] at huniq
    have : ((b : ℝ) : ℂ) = 0 := by
      have h2 : (0 : ℂ) - ((γ : ℂ) * 0 + (b : ℂ)) = 0 := huniq
      linear_combination -h2
    exact_mod_cast this
  -- the summability the paper's coordinates need, from the same sums
  have hxs : Summable fun i => (m i : ℝ) / |x i| :=
    ha.summable.congr fun i => by rw [abs_of_pos (hx i)]
  have hys : Summable fun j => (n j : ℝ) / |y j| :=
    hb.summable.congr fun j => by rw [abs_of_pos (hy j)]
  refine ⟨γ, hγ, fun u hu => ?_⟩
  have h1 := hsplit u hu
  have h2 := split_edreiRInf (γ := γ) hx hy hxs hys u hu
  have := h1.unique h2
  rw [haff u, hb0] at this
  push_cast at this
  linear_combination this

/-! ### Recovering `f` from `R`

The last step of `thm:Pick-Edrei`'s forward direction is that `R = -z f'/f` determines `f` once
`f(0) = 1`.  Mathlib's `logDeriv_eqOn_iff` supplies the constant; what has to be handled is the
factor `-z`, which cancels away from the origin and says nothing at it.  It says nothing there
because it need not: both logarithmic derivatives are analytic, so agreeing on a punctured
neighborhood forces agreement at the puncture.
-/

/-- **Recovering `f` from `-z f'/f`.**  Two nonvanishing holomorphic functions on a preconnected
open set containing `0`, with the same `-z f'/f` off the origin and the same value at it, are
equal.  Nothing here is specific to the Edrei setting. -/
theorem eqOn_of_neg_mul_logDeriv_eq {f g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hUc : IsPreconnected U) (h0 : (0 : ℂ) ∈ U)
    (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U)
    (hf0 : ∀ z ∈ U, f z ≠ 0) (hg0 : ∀ z ∈ U, g z ≠ 0)
    (hR : ∀ z ∈ U, z ≠ 0 → -z * logDeriv f z = -z * logDeriv g z)
    (hnorm : f 0 = g 0) :
    Set.EqOn f g U := by
  have hfa : AnalyticOnNhd ℂ f U := hf.analyticOnNhd hU
  have hga : AnalyticOnNhd ℂ g U := hg.analyticOnNhd hU
  -- the logarithmic derivatives are continuous on `U`
  have hlc : ∀ h : ℂ → ℂ, AnalyticOnNhd ℂ h U → (∀ z ∈ U, h z ≠ 0) →
      ∀ z ∈ U, ContinuousAt (logDeriv h) z := by
    intro h ha h0' z hz
    have hd : (logDeriv h) = fun w => deriv h w / h w := rfl
    rw [hd]
    exact ((ha.deriv z hz).continuousAt).div ((ha z hz).continuousAt) (h0' z hz)
  -- they agree off the origin, hence at it
  have hoff : ∀ z ∈ U, z ≠ 0 → logDeriv f z = logDeriv g z := by
    intro z hz hz0
    have hzne : -z ≠ 0 := neg_ne_zero.mpr hz0
    exact mul_left_cancel₀ hzne (hR z hz hz0)
  have hlog : Set.EqOn (logDeriv f) (logDeriv g) U := by
    intro z hz
    rcases eq_or_ne z 0 with rfl | hz0
    · have hUn : U ∈ 𝓝 (0 : ℂ) := hU.mem_nhds h0
      have hev : (fun w => logDeriv f w) =ᶠ[𝓝[≠] (0 : ℂ)] fun w => logDeriv g w := by
        filter_upwards [nhdsWithin_le_nhds hUn, self_mem_nhdsWithin] with w hw hw0
        exact hoff w hw (by simpa using hw0)
      refine tendsto_nhds_unique_of_eventuallyEq
        ((hlc f hfa hf0 0 h0).tendsto.mono_left nhdsWithin_le_nhds)
        ((hlc g hga hg0 0 h0).tendsto.mono_left nhdsWithin_le_nhds) hev
    · exact hoff z hz hz0
  obtain ⟨c, hc0, hcg⟩ := (logDeriv_eqOn_iff hf hg hU hUc hg0 hf0).mp hlog
  have hc1 : c = 1 := by
    have hg00 : g 0 ≠ 0 := hg0 0 h0
    have h1 : c * g 0 = 1 * g 0 := by
      rw [one_mul]
      have hval := hcg h0
      rw [hnorm] at hval
      simpa [smul_eq_mul] using hval.symm
    exact mul_right_cancel₀ hg00 h1
  intro z hz
  simpa [hc1] using hcg hz

/-- `edreiProductInf` is holomorphic wherever the pole product does not vanish. -/
theorem differentiableOn_edreiProductInf {γ : ℝ} {x y : ℕ → ℝ} {U : Set ℂ}
    (hy : ∀ j, ((-(y j) : ℝ) : ℂ) ≠ 0)
    (hxs : Summable fun i => ‖(x i : ℂ)‖⁻¹) (hys : Summable fun j => ‖((-(y j) : ℝ) : ℂ)‖⁻¹)
    (hzy : ∀ z ∈ U, ∀ j, ((-(y j) : ℝ) : ℂ) ≠ z) :
    DifferentiableOn ℂ (edreiProductInf γ x y) U := by
  have hPx : Differentiable ℂ (Shields.canonicalProduct fun i => (x i : ℂ)) :=
    Shields.differentiable_canonicalProduct hxs
  have hPy : Differentiable ℂ (Shields.canonicalProduct fun j => ((-(y j) : ℝ) : ℂ)) :=
    Shields.differentiable_canonicalProduct hys
  have hE : Differentiable ℂ fun w : ℂ => Complex.exp (-(γ : ℂ) * w) := fun w =>
    (differentiableAt_id.const_mul _).cexp
  exact ((hE.mul hPx).differentiableOn).div hPy.differentiableOn fun z hz =>
    Shields.canonicalProduct_ne_zero hy hys (hzy z hz)

/-- `edreiProductInf` is nonvanishing off its zeros and poles.  The pole product enters as well as
the zero product: a quotient by `0` is `0` in Lean, so non-vanishing of the denominator is part of
non-vanishing of the quotient, not a separate concern. -/
theorem edreiProductInf_ne_zero {γ : ℝ} {x y : ℕ → ℝ} {U : Set ℂ}
    (hx : ∀ i, (x i : ℂ) ≠ 0) (hy : ∀ j, ((-(y j) : ℝ) : ℂ) ≠ 0)
    (hxs : Summable fun i => ‖(x i : ℂ)‖⁻¹) (hys : Summable fun j => ‖((-(y j) : ℝ) : ℂ)‖⁻¹)
    (hzx : ∀ z ∈ U, ∀ i, (x i : ℂ) ≠ z) (hzy : ∀ z ∈ U, ∀ j, ((-(y j) : ℝ) : ℂ) ≠ z) :
    ∀ z ∈ U, edreiProductInf γ x y z ≠ 0 := by
  intro z hz
  have hPx0 : Shields.canonicalProduct (fun i => (x i : ℂ)) z ≠ 0 :=
    Shields.canonicalProduct_ne_zero hx hxs (hzx z hz)
  have hPy0 : Shields.canonicalProduct (fun j => ((-(y j) : ℝ) : ℂ)) z ≠ 0 :=
    Shields.canonicalProduct_ne_zero hy hys (hzy z hz)
  have hE0 : Complex.exp (-(γ : ℂ) * z) ≠ 0 := Complex.exp_ne_zero _
  change Complex.exp (-(γ : ℂ) * z) * Shields.canonicalProduct (fun i => (x i : ℂ)) z
      / Shields.canonicalProduct (fun j => ((-(y j) : ℝ) : ℂ)) z ≠ 0
  exact div_ne_zero (mul_ne_zero hE0 hPx0) hPy0

/-- **`thm:Pick-Edrei`'s recovery step at an infinite family.**  A normalized nonvanishing
holomorphic `f` on a preconnected open set avoiding the zeros and poles, whose `-z f'/f` is
`edreiRInf`, is `edreiProductInf` there.  With `exists_affine_entirePart_of_pick_inf` this is the
forward direction: the representation gives `R`, and this gives `f` back from it. -/
theorem eqOn_edreiProductInf_of_neg_mul_logDeriv {γ : ℝ} {x y : ℕ → ℝ} {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : (0 : ℂ) ∈ U)
    (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 < y j)
    (hxs : Summable fun i => ‖(x i : ℂ)‖⁻¹) (hys : Summable fun j => ‖((-(y j) : ℝ) : ℂ)‖⁻¹)
    (hzx : ∀ z ∈ U, ∀ i, (x i : ℂ) ≠ z) (hzy : ∀ z ∈ U, ∀ j, ((-(y j) : ℝ) : ℂ) ≠ z)
    (hf : DifferentiableOn ℂ f U) (hf0 : ∀ z ∈ U, f z ≠ 0) (hfnorm : f 0 = 1)
    (hR : ∀ z ∈ U, z ≠ 0 →
      -z * logDeriv f z = edreiRInf γ x (fun _ => 1) y (fun _ => 1) z) :
    Set.EqOn f (edreiProductInf γ x y) U := by
  have hxc : ∀ i, (x i : ℂ) ≠ 0 := fun i => by simpa using (hx i).ne'
  have hyc : ∀ j, ((-(y j) : ℝ) : ℂ) ≠ 0 := fun j => by
    simpa using (neg_lt_zero.mpr (hy j)).ne
  refine eqOn_of_neg_mul_logDeriv_eq hU hUc h0 hf
    (differentiableOn_edreiProductInf hyc hxs hys hzy) hf0
    (edreiProductInf_ne_zero hxc hyc hxs hys hzx hzy) ?_ ?_
  · intro z hz hz0
    rw [hR z hz hz0,
      neg_mul_logDeriv_edreiProductInf hxc hyc hxs hys (hzx z hz) (hzy z hz)]
  · rw [hfnorm, edreiProductInf_zero]

/-- **`thm:Pick-Edrei`'s forward direction at an infinite family.**  A normalized nonvanishing
holomorphic `f` on a preconnected open set avoiding the atoms, whose `R = -z f'/f` carries the
Edrei pole data — simple poles at the `xᵢ` and `-yⱼ` with weights `xᵢ` and `yⱼ`, exhibited through
an entire remainder — is real on the axis and is Pick, equals `edreiProductInf` there for some
`γ ≥ 0`.

`R(0) = 0` is not a hypothesis: it is `-0 · f'(0)/f(0)`.  The zeros and poles are listed with
multiplicity, so every weight is `1 · xᵢ`. -/
theorem exists_eqOn_edreiProductInf_of_pick {x y : ℕ → ℝ} {f E : ℂ → ℂ} {U : Set ℂ} {A B : ℝ}
    (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : (0 : ℂ) ∈ U)
    (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 < y j) (hE : Differentiable ℂ E)
    (ha : HasSum (fun i => (1 : ℝ) / x i) A) (hb : HasSum (fun j => (1 : ℝ) / y j) B)
    (hxs : Summable fun i => ‖(x i : ℂ)‖⁻¹)
    (hys : Summable fun j => ‖((-(y j) : ℝ) : ℂ)‖⁻¹)
    (hzx : ∀ z ∈ U, ∀ i, (x i : ℂ) ≠ z) (hzy : ∀ z ∈ U, ∀ j, ((-(y j) : ℝ) : ℂ) ≠ z)
    (hf : DifferentiableOn ℂ f U) (hf0 : ∀ z ∈ U, f z ≠ 0) (hfnorm : f 0 = 1)
    (hsplit : ∀ u : ℂ, (∀ k, ((atomPointInf x y k : ℝ) : ℂ) ≠ u) →
      HasSum (fun k => ((atomWeightInf x (fun _ => 1) y (fun _ => 1) k : ℝ) : ℂ)
        * (1 / (((atomPointInf x y k : ℝ) : ℂ) - u) - 1 / ((atomPointInf x y k : ℝ) : ℂ)))
        (-u * logDeriv f u - E u))
    (hconjR : ∀ u : ℂ, (∀ k, ((atomPointInf x y k : ℝ) : ℂ) ≠ u) →
      -(starRingEnd ℂ) u * logDeriv f ((starRingEnd ℂ) u)
        = (starRingEnd ℂ) (-u * logDeriv f u))
    (hpick : ∀ z : ℂ, 0 < z.im → 0 ≤ (-z * logDeriv f z).im) :
    ∃ γ : ℝ, 0 ≤ γ ∧ Set.EqOn f (edreiProductInf γ x y) U := by
  have ha' : HasSum (fun i => (((1 : ℕ) : ℝ)) / x i) A := ha.congr fun i => by norm_num
  have hb' : HasSum (fun j => (((1 : ℕ) : ℝ)) / y j) B := hb.congr fun j => by norm_num
  have hR0 : (fun z : ℂ => -z * logDeriv f z) 0 = 0 := by simp
  obtain ⟨γ, hγ, hRe⟩ :=
    eq_edreiRInf_of_pick hx hy hE ha' hb' hsplit hconjR hpick hR0
  refine ⟨γ, hγ, eqOn_edreiProductInf_of_neg_mul_logDeriv hU hUc h0 hx hy hxs hys hzx hzy
    hf hf0 hfnorm fun z hz _ => ?_⟩
  refine hRe z ?_
  rintro (i | j)
  · exact hzx z hz i
  · exact hzy z hz j

/-! ### `R'(0)` at an infinite family

`PickEdrei.hasDerivAt_edreiR_zero` computes `R'(0) = γ + ∑ mᵢ/xᵢ + ∑ nⱼ/yⱼ` for a finite family,
which with `R'(0) = -f'(0)` is the paper's reciprocal-sum identity.  The same holds here, by
term-by-term differentiation: Mathlib's `hasDerivAt_tsum_of_isPreconnected` wants a **uniform**
summable bound on the derivatives over a preconnected open set, and a ball of radius `ρ` inside
half the smallest atom modulus supplies one — `‖xᵢ - z‖ ≥ xᵢ/2` there, so a term's derivative is
at most `4mᵢ/xᵢ`, and the Schoenberg--Edrei sum dominates it.

The radius is a hypothesis rather than constructed.  It exists whenever the multiplicities are
positive, since then the sum forces `|xᵢ| → ∞` and only finitely many atoms lie near the origin;
constructing it would add that argument without changing the identity. -/

/-- The derivative of an `eq:PickR` summand: `d/dz [m z/(x - z)] = m x/(x - z)²`. -/
theorem hasDerivAt_pickTerm {x : ℝ} (m : ℕ) {z : ℂ} (hz : (x : ℂ) - z ≠ 0) :
    HasDerivAt (pickTerm x m) ((m : ℂ) * (x : ℂ) / ((x : ℂ) - z) ^ 2) z := by
  have hc : HasDerivAt (fun w : ℂ => (m : ℂ) * w) (m : ℂ) z := by
    simpa using (hasDerivAt_id z).const_mul ((m : ℂ))
  have hd : HasDerivAt (fun w : ℂ => (x : ℂ) - w) (-1) z := by
    simpa using (hasDerivAt_id z).const_sub ((x : ℂ))
  have h := hc.div hd hz
  refine h.congr_deriv ?_
  field_simp
  ring

/-- The uniform bound the term-by-term differentiation consumes: inside half the atom's modulus
the denominator is at least half of it, so the derivative is at most `4m/|a|`. -/
theorem norm_deriv_pickTerm_le {a ρ : ℝ} (hρ : 0 < ρ) (haρ : 2 * ρ ≤ |a|) (m : ℕ)
    {z : ℂ} (hz : ‖z‖ < ρ) :
    ‖(m : ℂ) * (a : ℂ) / ((a : ℂ) - z) ^ 2‖ ≤ 4 * (m : ℝ) / |a| := by
  have habs : ‖(a : ℂ)‖ = |a| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have hapos : 0 < |a| := by linarith
  have hhalf : |a| / 2 ≤ ‖(a : ℂ) - z‖ := by
    have h1 : ‖(a : ℂ)‖ - ‖z‖ ≤ ‖(a : ℂ) - z‖ := norm_sub_norm_le _ _
    rw [habs] at h1
    linarith
  have hpos : (0 : ℝ) < |a| / 2 := by linarith
  have hne : (0 : ℝ) < ‖(a : ℂ) - z‖ := lt_of_lt_of_le hpos hhalf
  rw [norm_div, norm_mul, Complex.norm_natCast, habs, norm_pow, div_le_div_iff₀ (by positivity)
    hapos]
  have hsq : (|a| / 2) ^ 2 ≤ ‖(a : ℂ) - z‖ ^ 2 := by
    exact pow_le_pow_left₀ hpos.le hhalf 2
  nlinarith [hapos, hsq, Nat.cast_nonneg (α := ℝ) m]

/-- **`R` is differentiable inside half the atom modulus, term by term.**  Mathlib's
`hasDerivAt_tsum_of_isPreconnected` wants a *uniform* summable bound on the derivatives over a
preconnected open set; a ball of radius `ρ` with every atom outside `2ρ` supplies one, since
`‖a - z‖ ≥ |a|/2` there and the term's derivative is at most `4m/|a|`.

The radius is a hypothesis rather than constructed.  It exists whenever the multiplicities are
positive, since then the sum forces `|xᵢ| → ∞` and only finitely many atoms lie near the origin;
constructing it would add that argument without changing the identity. -/
theorem hasDerivAt_edreiRInf {γ ρ : ℝ} {x y : ℕ → ℝ} {m n : ℕ → ℕ}
    (hρ : 0 < ρ) (hx : ∀ i, 2 * ρ ≤ x i) (hy : ∀ j, 2 * ρ ≤ y j)
    (ha : Summable fun i => (m i : ℝ) / x i) (hb : Summable fun j => (n j : ℝ) / y j)
    {z : ℂ} (hz : ‖z‖ < ρ) :
    HasDerivAt (edreiRInf γ x m y n) ((γ : ℂ)
        + (∑' i, (m i : ℂ) * ((x i : ℝ) : ℂ) / (((x i : ℝ) : ℂ) - z) ^ 2)
        - ∑' j, (n j : ℂ) * ((-(y j) : ℝ) : ℂ) / (((-(y j) : ℝ) : ℂ) - z) ^ 2) z := by
  have hball : (0 : ℂ) ∈ Metric.ball (0 : ℂ) ρ := by simpa using hρ
  have hzball : z ∈ Metric.ball (0 : ℂ) ρ := by
    rw [Metric.mem_ball, dist_zero_right]; exact hz
  have hxpos : ∀ i, 0 < x i := fun i => lt_of_lt_of_le (by linarith) (hx i)
  have hypos : ∀ j, 0 < y j := fun j => lt_of_lt_of_le (by linarith) (hy j)
  have habsx : ∀ i, |x i| = x i := fun i => abs_of_pos (hxpos i)
  have habsy : ∀ j, |(-(y j))| = y j := fun j => by rw [abs_neg, abs_of_pos (hypos j)]
  have hux : Summable fun i => 4 * (m i : ℝ) / x i := by
    refine (ha.mul_left 4).congr fun i => ?_
    ring
  have huy : Summable fun j => 4 * (n j : ℝ) / y j := by
    refine (hb.mul_left 4).congr fun j => ?_
    ring
  have hnex : ∀ (i : ℕ) (w : ℂ), w ∈ Metric.ball (0 : ℂ) ρ → ((x i : ℝ) : ℂ) - w ≠ 0 := by
    intro i w hw hcon
    rw [Metric.mem_ball, dist_zero_right] at hw
    have hwx : w = ((x i : ℝ) : ℂ) := by linear_combination -hcon
    rw [hwx, Complex.norm_real, Real.norm_eq_abs, habsx i] at hw
    linarith [hx i]
  have hney : ∀ (j : ℕ) (w : ℂ), w ∈ Metric.ball (0 : ℂ) ρ → ((-(y j) : ℝ) : ℂ) - w ≠ 0 := by
    intro j w hw hcon
    rw [Metric.mem_ball, dist_zero_right] at hw
    have hwy : w = ((-(y j) : ℝ) : ℂ) := by linear_combination -hcon
    rw [hwy, Complex.norm_real, Real.norm_eq_abs, habsy j] at hw
    linarith [hy j]
  have hSx : HasDerivAt (fun w => ∑' i, pickTerm (x i) (m i) w)
      (∑' i, (m i : ℂ) * ((x i : ℝ) : ℂ) / (((x i : ℝ) : ℂ) - z) ^ 2) z :=
    hasDerivAt_tsum_of_isPreconnected hux Metric.isOpen_ball
      (convex_ball (0 : ℂ) ρ).isPreconnected
      (fun i w hw => hasDerivAt_pickTerm (m i) (hnex i w hw))
      (fun i w hw => by
        have h := norm_deriv_pickTerm_le hρ (by rw [habsx i]; exact hx i) (m i)
          (by rw [Metric.mem_ball, dist_zero_right] at hw; exact hw)
        rwa [habsx i] at h)
      hball (by simp [pickTerm]) hzball
  have hSy : HasDerivAt (fun w => ∑' j, pickTerm (-(y j)) (n j) w)
      (∑' j, (n j : ℂ) * ((-(y j) : ℝ) : ℂ) / (((-(y j) : ℝ) : ℂ) - z) ^ 2) z :=
    hasDerivAt_tsum_of_isPreconnected huy Metric.isOpen_ball
      (convex_ball (0 : ℂ) ρ).isPreconnected
      (fun j w hw => hasDerivAt_pickTerm (n j) (hney j w hw))
      (fun j w hw => by
        have h := norm_deriv_pickTerm_le hρ (by rw [habsy j]; exact hy j) (n j)
          (by rw [Metric.mem_ball, dist_zero_right] at hw; exact hw)
        rwa [habsy j] at h)
      hball (by simp [pickTerm]) hzball
  have hlin : HasDerivAt (fun w : ℂ => (γ : ℂ) * w) (γ : ℂ) z := by
    simpa using (hasDerivAt_id z).const_mul ((γ : ℂ))
  exact (hlin.add hSx).sub hSy

/-- **`R'(0) = γ + ∑ mᵢ/xᵢ + ∑ nⱼ/yⱼ` at an infinite family**, the infinite counterpart of
`PickEdrei.hasDerivAt_edreiR_zero`.  With `R'(0) = -f'(0)` this is the paper's reciprocal-sum
identity. -/
theorem hasDerivAt_edreiRInf_zero {γ ρ : ℝ} {x y : ℕ → ℝ} {m n : ℕ → ℕ} {A B : ℝ}
    (hρ : 0 < ρ) (hx : ∀ i, 2 * ρ ≤ x i) (hy : ∀ j, 2 * ρ ≤ y j)
    (ha : HasSum (fun i => (m i : ℝ) / x i) A) (hb : HasSum (fun j => (n j : ℝ) / y j) B) :
    HasDerivAt (edreiRInf γ x m y n) ((γ : ℂ) + (A : ℂ) + (B : ℂ)) 0 := by
  have hxpos : ∀ i, 0 < x i := fun i => lt_of_lt_of_le (by linarith) (hx i)
  have hypos : ∀ j, 0 < y j := fun j => lt_of_lt_of_le (by linarith) (hy j)
  have hAx : (∑' i, (m i : ℂ) * ((x i : ℝ) : ℂ) / (((x i : ℝ) : ℂ) - 0) ^ 2) = (A : ℂ) := by
    have hterm : ∀ i, (m i : ℂ) * ((x i : ℝ) : ℂ) / (((x i : ℝ) : ℂ) - 0) ^ 2
        = (((m i : ℝ) / x i : ℝ) : ℂ) := by
      intro i
      have hne : ((x i : ℝ) : ℂ) ≠ 0 := by simpa using (hxpos i).ne'
      push_cast
      field_simp
      ring
    rw [tsum_congr hterm, ← Complex.ofReal_tsum, ha.tsum_eq]
  have hBy : (∑' j, (n j : ℂ) * ((-(y j) : ℝ) : ℂ) / (((-(y j) : ℝ) : ℂ) - 0) ^ 2)
      = ((-B : ℝ) : ℂ) := by
    have hterm : ∀ j, (n j : ℂ) * ((-(y j) : ℝ) : ℂ) / (((-(y j) : ℝ) : ℂ) - 0) ^ 2
        = ((-((n j : ℝ) / y j) : ℝ) : ℂ) := by
      intro j
      have hy0 : y j ≠ 0 := (hypos j).ne'
      have hreal : (n j : ℝ) * (-(y j)) / (-(y j)) ^ 2 = -((n j : ℝ) / y j) := by
        field_simp
      have hcast := congrArg (fun r : ℝ => ((r : ℝ) : ℂ)) hreal
      push_cast at hcast
      push_cast
      rw [sub_zero]
      exact hcast
    rw [tsum_congr hterm, ← Complex.ofReal_tsum]
    congr 1
    rw [tsum_neg, hb.tsum_eq]
  have h := hasDerivAt_edreiRInf (γ := γ) hρ hx hy ha.summable hb.summable
    (z := (0 : ℂ)) (by simpa using hρ)
  rw [hAx, hBy] at h
  refine h.congr_deriv ?_
  push_cast
  ring

/-- **`eq:Rprime` at an infinite family**: at a real point inside the ball, `R'` is a strictly
positive **real** number.  This is `lem:pick-rigidity`'s on-axis half, which `edreiRInf_im` cannot
supply — on the axis `Im R = 0` and that identity says nothing.

The weight is the one `eq:Rprime` writes, `γ + ∑ mᵢxᵢ/(xᵢ-t)² + ∑ nⱼyⱼ/(t+yⱼ)²`; the pole family's
two signs cancel, its atom being the reflected `-yⱼ` and its series being subtracted. -/
theorem exists_deriv_edreiRInf_real_pos {γ ρ : ℝ} {x y : ℕ → ℝ} {m n : ℕ → ℕ}
    (hρ : 0 < ρ) (hγ : 0 ≤ γ) (hx : ∀ i, 2 * ρ ≤ x i) (hy : ∀ j, 2 * ρ ≤ y j)
    (hnd : 0 < γ ∨ (∃ i, m i ≠ 0) ∨ ∃ j, n j ≠ 0)
    (ha : Summable fun i => (m i : ℝ) / x i) (hb : Summable fun j => (n j : ℝ) / y j)
    {t : ℝ} (ht : |t| < ρ) :
    ∃ D : ℝ, 0 < D ∧ HasDerivAt (edreiRInf γ x m y n) ((D : ℝ) : ℂ) ((t : ℝ) : ℂ) := by
  have hxpos : ∀ i, 0 < x i := fun i => lt_of_lt_of_le (by linarith) (hx i)
  have hypos : ∀ j, 0 < y j := fun j => lt_of_lt_of_le (by linarith) (hy j)
  have htu : t < ρ := lt_of_le_of_lt (le_abs_self t) ht
  have htl : -ρ < t := by
    have h := neg_abs_le t
    linarith
  have hxt : ∀ i, x i / 2 ≤ x i - t := fun i => by linarith [hx i]
  have hxtpos : ∀ i, 0 < x i - t := fun i => lt_of_lt_of_le (by linarith [hxpos i]) (hxt i)
  have hyt : ∀ j, y j / 2 ≤ t + y j := fun j => by linarith [hy j]
  have hytpos : ∀ j, 0 < t + y j := fun j => lt_of_lt_of_le (by linarith [hypos j]) (hyt j)
  have hxsq : ∀ i, 0 < (x i - t) ^ 2 := fun i => pow_pos (hxtpos i) 2
  have hysq : ∀ j, 0 < (t + y j) ^ 2 := fun j => pow_pos (hytpos j) 2
  have hxnn : ∀ i, 0 ≤ (m i : ℝ) * x i / (x i - t) ^ 2 := fun i =>
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hxpos i).le) (hxsq i).le
  have hynn : ∀ j, 0 ≤ (n j : ℝ) * y j / (t + y j) ^ 2 := fun j =>
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hypos j).le) (hysq j).le
  have hbx : Summable fun i => 4 * (m i : ℝ) / x i := (ha.mul_left 4).congr fun i => by ring
  have hby : Summable fun j => 4 * (n j : ℝ) / y j := (hb.mul_left 4).congr fun j => by ring
  have hDx : Summable fun i => (m i : ℝ) * x i / (x i - t) ^ 2 := by
    refine Summable.of_nonneg_of_le hxnn (fun i => ?_) hbx
    have hsq : (x i / 2) ^ 2 ≤ (x i - t) ^ 2 :=
      pow_le_pow_left₀ (by linarith [hxpos i]) (hxt i) 2
    rw [div_le_div_iff₀ (hxsq i) (hxpos i)]
    nlinarith [Nat.cast_nonneg (α := ℝ) (m i), hsq]
  have hDy : Summable fun j => (n j : ℝ) * y j / (t + y j) ^ 2 := by
    refine Summable.of_nonneg_of_le hynn (fun j => ?_) hby
    have hsq : (y j / 2) ^ 2 ≤ (t + y j) ^ 2 :=
      pow_le_pow_left₀ (by linarith [hypos j]) (hyt j) 2
    rw [div_le_div_iff₀ (hysq j) (hypos j)]
    nlinarith [Nat.cast_nonneg (α := ℝ) (n j), hsq]
  refine ⟨γ + (∑' i, (m i : ℝ) * x i / (x i - t) ^ 2)
      + ∑' j, (n j : ℝ) * y j / (t + y j) ^ 2, ?_, ?_⟩
  · have h1 : (0 : ℝ) ≤ ∑' i, (m i : ℝ) * x i / (x i - t) ^ 2 := tsum_nonneg hxnn
    have h2 : (0 : ℝ) ≤ ∑' j, (n j : ℝ) * y j / (t + y j) ^ 2 := tsum_nonneg hynn
    rcases hnd with hg | hi | hj
    · linarith
    · obtain ⟨i, hi⟩ := hi
      have hterm : 0 < (m i : ℝ) * x i / (x i - t) ^ 2 :=
        div_pos (mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hi) (hxpos i)) (hxsq i)
      have hle := hDx.le_tsum i fun k _ => hxnn k
      linarith
    · obtain ⟨j, hj⟩ := hj
      have hterm : 0 < (n j : ℝ) * y j / (t + y j) ^ 2 :=
        div_pos (mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hj) (hypos j)) (hysq j)
      have hle := hDy.le_tsum j fun k _ => hynn k
      linarith
  · have h := hasDerivAt_edreiRInf (γ := γ) hρ hx hy ha hb (z := ((t : ℝ) : ℂ))
      (by rw [Complex.norm_real, Real.norm_eq_abs]; exact ht)
    refine h.congr_deriv ?_
    have hAx : (∑' i, (m i : ℂ) * ((x i : ℝ) : ℂ) / (((x i : ℝ) : ℂ) - ((t : ℝ) : ℂ)) ^ 2)
        = ((∑' i, (m i : ℝ) * x i / (x i - t) ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]
      refine tsum_congr fun i => ?_
      push_cast
      ring
    have hBy : (∑' j, (n j : ℂ) * ((-(y j) : ℝ) : ℂ) / (((-(y j) : ℝ) : ℂ) - ((t : ℝ) : ℂ)) ^ 2)
        = ((-∑' j, (n j : ℝ) * y j / (t + y j) ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_neg, Complex.ofReal_tsum, ← tsum_neg]
      refine tsum_congr fun j => ?_
      push_cast
      ring
    rw [hAx, hBy]
    push_cast
    ring

/-- Non-vacuity of `eq:Rprime`'s hypotheses at the geometric family, `ρ = 1/2` and `t = 0`. -/
theorem exists_deriv_edreiRInf_real_pos_geom :
    ∃ D : ℝ, 0 < D ∧ HasDerivAt (edreiRInf 1 (fun i => (2 : ℝ) ^ i) (fun _ => 1)
      (fun j => (2 : ℝ) ^ j) (fun _ => 1)) ((D : ℝ) : ℂ) (((0 : ℝ) : ℂ)) := by
  have hs : Summable fun i : ℕ => (((1 : ℕ) : ℝ)) / (2 : ℝ) ^ i := by
    have h := summable_geometric_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)
    exact h.congr fun i => by simp [inv_pow]
  exact exists_deriv_edreiRInf_real_pos (ρ := 1 / 2) (by norm_num) zero_le_one
    (fun i => by simpa using one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
    (fun j => by simpa using one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
    (Or.inl one_pos) hs hs (by norm_num)

/-- Non-vacuity: the geometric family with `ρ = 1/2`, where `R'(0) = 1 + 2 + 2`.  The radius
hypothesis is what could have been unsatisfiable — it asks the atoms to stay outside `2ρ` while the
summability pushes them to infinity, and the two are compatible. -/
theorem hasDerivAt_edreiRInf_zero_geom :
    HasDerivAt (edreiRInf 1 (fun i => (2 : ℝ) ^ i) (fun _ => 1)
      (fun j => (2 : ℝ) ^ j) (fun _ => 1)) ((1 : ℂ) + (2 : ℂ) + (2 : ℂ)) 0 := by
  have hsum2 : HasSum (fun i : ℕ => (((1 : ℕ) : ℝ)) / (2 : ℝ) ^ i) 2 := by
    have h := hasSum_geometric_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)
    have h2 : ((1 : ℝ) - (2 : ℝ)⁻¹)⁻¹ = 2 := by norm_num
    rw [h2] at h
    exact h.congr_fun fun i => by simp [inv_pow]
  exact hasDerivAt_edreiRInf_zero (ρ := 1 / 2) (by norm_num)
    (fun i => by simpa using one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
    (fun j => by simpa using one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) hsum2 hsum2

/-! ### Circular rigidity at an infinite family

`lem:circular-rigidity` says two points of the same modulus at which `f` has the same modulus are
equal or conjugate.  `RootCount` proves it at `eq:fAC` by an algebraic identity: the squared
modulus of each factor depends on `z` only through `‖z‖` and `Re z`, strictly monotonically.  The
same identity runs at an infinite family through
`Shields.norm_canonicalProduct_eq_exp_tsum_of_ne`, which turns the product's modulus into
`exp ∑ log‖1 - z/aₙ‖` with no nonvanishing hypothesis on the atoms, and strictness is then
`tsum_lt_tsum` against a single index.

The nondegeneracy hypothesis of the finite case is kept, in the same disjunctive form: `0 < γ`,
or some `xᵢ` positive, or some `yⱼ` positive.  An `ℕ`-indexed family is never empty, but its
parameters are only asked to be **nonnegative**, and a vanishing one contributes the constant
factor `1` and no strictness at all — which is exactly what lets a symbol `∏(1 + cᵢ t)` with some
`cᵢ = 0` be carried here, reparametrized by its atoms.
-/

/-- The squared modulus of an Edrei factor depends on `z` only through `‖z‖` and `Re z`.  No
hypothesis on `a`: at `a = 0` both sides are `1`, Lean's division convention agreeing with the
inverse's. -/
theorem sq_norm_one_sub_div (a : ℝ) (z : ℂ) :
    ‖1 - z / (a : ℂ)‖ ^ 2 = 1 - 2 * a⁻¹ * z.re + a⁻¹ ^ 2 * ‖z‖ ^ 2 := by
  have hz : z / (a : ℂ) = ((a⁻¹ : ℝ) : ℂ) * z := by
    rw [Complex.ofReal_inv, div_eq_mul_inv, mul_comm]
  rw [hz, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- **A factor's log-modulus is strictly monotone in `Re z` along a fixed circle**, decreasing at a
positive point and increasing at a negative one.  This is `eq:angular-monotone` factor by factor. -/
theorem log_norm_one_sub_div_lt {a : ℝ} (ha : 0 < a) {w t : ℂ} (hnorm : ‖w‖ = ‖t‖)
    (hre : w.re < t.re) (hw : (a : ℂ) ≠ w) (ht : (a : ℂ) ≠ t) :
    Real.log ‖1 - t / (a : ℂ)‖ < Real.log ‖1 - w / (a : ℂ)‖ := by
  have hane : (a : ℂ) ≠ 0 := by simpa using ha.ne'
  have hpos : ∀ u : ℂ, (a : ℂ) ≠ u → 0 < ‖1 - u / (a : ℂ)‖ := by
    intro u hu
    refine norm_pos_iff.mpr fun hcon => hu ?_
    have : u / (a : ℂ) = 1 := by linear_combination -hcon
    field_simp at this
    exact this.symm
  have hsq : ∀ u : ℂ, ‖1 - u / (a : ℂ)‖ ^ 2 = 1 - 2 * a⁻¹ * u.re + a⁻¹ ^ 2 * ‖u‖ ^ 2 :=
    fun u => sq_norm_one_sub_div a u
  have hlt : ‖1 - t / (a : ℂ)‖ ^ 2 < ‖1 - w / (a : ℂ)‖ ^ 2 := by
    rw [hsq, hsq, hnorm]
    have hinv : 0 < a⁻¹ := inv_pos.mpr ha
    nlinarith [hre, hinv]
  have hwp := hpos w hw
  have htp := hpos t ht
  have := (pow_lt_pow_iff_left₀ htp.le hwp.le two_ne_zero).mp hlt
  exact Real.log_lt_log htp this

/-- The same at a negative point, where the monotonicity reverses.  This is the pole family, whose
atoms are the reflected `-yⱼ`. -/
theorem log_norm_one_sub_div_lt_of_neg {a : ℝ} (ha : a < 0) {w t : ℂ} (hnorm : ‖w‖ = ‖t‖)
    (hre : w.re < t.re) (hw : (a : ℂ) ≠ w) (ht : (a : ℂ) ≠ t) :
    Real.log ‖1 - w / (a : ℂ)‖ < Real.log ‖1 - t / (a : ℂ)‖ := by
  have hane : (a : ℂ) ≠ 0 := by simpa using ha.ne
  have hpos : ∀ u : ℂ, (a : ℂ) ≠ u → 0 < ‖1 - u / (a : ℂ)‖ := by
    intro u hu
    refine norm_pos_iff.mpr fun hcon => hu ?_
    have : u / (a : ℂ) = 1 := by linear_combination -hcon
    field_simp at this
    exact this.symm
  have hlt : ‖1 - w / (a : ℂ)‖ ^ 2 < ‖1 - t / (a : ℂ)‖ ^ 2 := by
    rw [sq_norm_one_sub_div, sq_norm_one_sub_div, hnorm]
    have hinv : a⁻¹ < 0 := inv_neg''.mpr ha
    nlinarith [hre, hinv]
  have hwp := hpos w hw
  have htp := hpos t ht
  exact Real.log_lt_log hwp ((pow_lt_pow_iff_left₀ hwp.le htp.le two_ne_zero).mp hlt)

/-- The comparison with a **trivial slot** allowed.  At `a = 0` the factor is `1` at both points
and the inequality is an equality, which is what lets a family with vanishing parameters — a
symbol `∏(1 + cᵢ t)` with some `cᵢ = 0`, reparametrized by its atoms — be carried here. -/
theorem log_norm_one_sub_div_le {a : ℝ} (ha : 0 ≤ a) {w t : ℂ} (hnorm : ‖w‖ = ‖t‖)
    (hre : w.re < t.re) (hw : (a : ℂ) ≠ w) (ht : (a : ℂ) ≠ t) :
    Real.log ‖1 - t / (a : ℂ)‖ ≤ Real.log ‖1 - w / (a : ℂ)‖ := by
  rcases ha.eq_or_lt with h | ha'
  · rw [← h]; simp
  · exact (log_norm_one_sub_div_lt ha' hnorm hre hw ht).le

/-- The same on the pole side, where the monotonicity reverses. -/
theorem log_norm_one_sub_div_le_of_nonpos {a : ℝ} (ha : a ≤ 0) {w t : ℂ} (hnorm : ‖w‖ = ‖t‖)
    (hre : w.re < t.re) (hw : (a : ℂ) ≠ w) (ht : (a : ℂ) ≠ t) :
    Real.log ‖1 - w / (a : ℂ)‖ ≤ Real.log ‖1 - t / (a : ℂ)‖ := by
  rcases ha.lt_or_eq with ha' | h
  · exact (log_norm_one_sub_div_lt_of_neg ha' hnorm hre hw ht).le
  · rw [h]; simp

/-- **`eq:angular-monotone` at an infinite family.**  Along a fixed circle the modulus of
`edreiProductInf` is strictly decreasing in `Re z`: the exponential is non-increasing, every zero
factor non-increasing and strictly decreasing where its parameter is positive, and every pole
factor the mirror of that in the denominator.  Vanishing parameters are allowed — the slot then
contributes the constant factor `1` — so one strict ingredient has to be named, which is `hnd`. -/
theorem norm_edreiProductInf_lt {γ : ℝ} {x y : ℕ → ℝ} (hγ : 0 ≤ γ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j)
    (hnd : 0 < γ ∨ (∃ i, 0 < x i) ∨ ∃ j, 0 < y j)
    (hxs : Summable fun i => ‖(x i : ℂ)‖⁻¹) (hys : Summable fun j => ‖((-(y j) : ℝ) : ℂ)‖⁻¹)
    {w t : ℂ} (hnorm : ‖w‖ = ‖t‖) (hre : w.re < t.re)
    (hwx : ∀ i, ((x i : ℝ) : ℂ) ≠ w) (htx : ∀ i, ((x i : ℝ) : ℂ) ≠ t)
    (hwy : ∀ j, ((-(y j) : ℝ) : ℂ) ≠ w) (hty : ∀ j, ((-(y j) : ℝ) : ℂ) ≠ t) :
    ‖edreiProductInf γ x y t‖ < ‖edreiProductInf γ x y w‖ := by
  -- the modulus as an exponential of the three pieces
  have hmod : ∀ u : ℂ, (∀ i, ((x i : ℝ) : ℂ) ≠ u) → (∀ j, ((-(y j) : ℝ) : ℂ) ≠ u) →
      ‖edreiProductInf γ x y u‖
        = Real.exp (-(γ * u.re) + (∑' i, Real.log ‖1 - u / ((x i : ℝ) : ℂ)‖)
          - ∑' j, Real.log ‖1 - u / ((-(y j) : ℝ) : ℂ)‖) := by
    intro u hux huy
    change ‖Complex.exp (-(γ : ℂ) * u) * Shields.canonicalProduct (fun i => ((x i : ℝ) : ℂ)) u
        / Shields.canonicalProduct (fun j => ((-(y j) : ℝ) : ℂ)) u‖ = _
    rw [norm_div, norm_mul, Complex.norm_exp,
      Shields.norm_canonicalProduct_eq_exp_tsum_of_ne hxs hux,
      Shields.norm_canonicalProduct_eq_exp_tsum_of_ne hys huy,
      ← Real.exp_add, ← Real.exp_sub]
    congr 1
    have hre' : (-(γ : ℂ) * u).re = -(γ * u.re) := by
      simp [Complex.mul_re]
    rw [hre']
  rw [hmod w hwx hwy, hmod t htx hty, Real.exp_lt_exp]
  have hSxt := Shields.summable_log_norm_factor hxs t
  have hSxw := Shields.summable_log_norm_factor hxs w
  have hSyt := Shields.summable_log_norm_factor hys t
  have hSyw := Shields.summable_log_norm_factor hys w
  -- every zero factor is non-increasing and every pole factor non-decreasing
  have hxle : ∀ i, Real.log ‖1 - t / ((x i : ℝ) : ℂ)‖
      ≤ Real.log ‖1 - w / ((x i : ℝ) : ℂ)‖ :=
    fun i => log_norm_one_sub_div_le (hx i) hnorm hre (hwx i) (htx i)
  have hyle : ∀ j, Real.log ‖1 - w / ((-(y j) : ℝ) : ℂ)‖
      ≤ Real.log ‖1 - t / ((-(y j) : ℝ) : ℂ)‖ :=
    fun j => log_norm_one_sub_div_le_of_nonpos (neg_nonpos.mpr (hy j)) hnorm hre (hwy j) (hty j)
  have hLx : (∑' i, Real.log ‖1 - t / ((x i : ℝ) : ℂ)‖)
      ≤ ∑' i, Real.log ‖1 - w / ((x i : ℝ) : ℂ)‖ := hSxt.tsum_le_tsum hxle hSxw
  have hLy : (∑' j, Real.log ‖1 - w / ((-(y j) : ℝ) : ℂ)‖)
      ≤ ∑' j, Real.log ‖1 - t / ((-(y j) : ℝ) : ℂ)‖ := hSyw.tsum_le_tsum hyle hSyt
  have hexp : -(γ * t.re) ≤ -(γ * w.re) := by nlinarith [hγ, hre]
  -- the named strict ingredient
  rcases hnd with hγ' | ⟨i₀, hi₀⟩ | ⟨j₀, hj₀⟩
  · have hexp' : -(γ * t.re) < -(γ * w.re) := by nlinarith [hγ', hre]
    linarith
  · have hLx' : (∑' i, Real.log ‖1 - t / ((x i : ℝ) : ℂ)‖)
        < ∑' i, Real.log ‖1 - w / ((x i : ℝ) : ℂ)‖ :=
      Summable.tsum_lt_tsum (i := i₀) hxle
        (log_norm_one_sub_div_lt hi₀ hnorm hre (hwx i₀) (htx i₀)) hSxt hSxw
    linarith
  · have hLy' : (∑' j, Real.log ‖1 - w / ((-(y j) : ℝ) : ℂ)‖)
        < ∑' j, Real.log ‖1 - t / ((-(y j) : ℝ) : ℂ)‖ :=
      Summable.tsum_lt_tsum (i := j₀) hyle
        (log_norm_one_sub_div_lt_of_neg (neg_lt_zero.mpr hj₀) hnorm hre (hwy j₀) (hty j₀))
        hSyw hSyt
    linarith

/-- **`lem:circular-rigidity` at an infinite family.**  Two points of the same modulus at which
`edreiProductInf` has the same modulus are equal or conjugate.  The modulus hypothesis is the
weaker one: `f w = f t` gives it at once. -/
theorem eq_or_conj_of_norm_eq {γ : ℝ} {x y : ℕ → ℝ} (hγ : 0 ≤ γ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j)
    (hnd : 0 < γ ∨ (∃ i, 0 < x i) ∨ ∃ j, 0 < y j)
    (hxs : Summable fun i => ‖(x i : ℂ)‖⁻¹) (hys : Summable fun j => ‖((-(y j) : ℝ) : ℂ)‖⁻¹)
    {w t : ℂ} (hnorm : ‖w‖ = ‖t‖)
    (hwx : ∀ i, ((x i : ℝ) : ℂ) ≠ w) (htx : ∀ i, ((x i : ℝ) : ℂ) ≠ t)
    (hwy : ∀ j, ((-(y j) : ℝ) : ℂ) ≠ w) (hty : ∀ j, ((-(y j) : ℝ) : ℂ) ≠ t)
    (hfeq : ‖edreiProductInf γ x y w‖ = ‖edreiProductInf γ x y t‖) :
    w = t ∨ w = (starRingEnd ℂ) t := by
  have hre : w.re = t.re := by
    rcases lt_trichotomy w.re t.re with h | h | h
    · exact absurd hfeq.symm
        (ne_of_lt (norm_edreiProductInf_lt hγ hx hy hnd hxs hys hnorm h hwx htx hwy hty))
    · exact h
    · exact absurd hfeq
        (ne_of_lt (norm_edreiProductInf_lt hγ hx hy hnd hxs hys hnorm.symm h htx hwx hty hwy))
  have hsq : ∀ u : ℂ, ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by
    intro u
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have him : w.im ^ 2 = t.im ^ 2 := by
    have h1 := hsq w
    have h2 := hsq t
    rw [hnorm] at h1
    rw [hre] at h1
    linarith
  have habs : |w.im| = |t.im| := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq_eq_abs, him]
  rcases abs_eq_abs.mp habs with h | h
  · exact Or.inl (Complex.ext hre h)
  · refine Or.inr (Complex.ext ?_ ?_)
    · simpa using hre
    · simpa using h

/-- The specialization to equal values, which is what a consumer holding `f w = f t` reaches
for.  `lem:circular-rigidity` itself is the modulus statement above. -/
theorem eq_or_conj_of_eq {γ : ℝ} {x y : ℕ → ℝ} (hγ : 0 ≤ γ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j)
    (hnd : 0 < γ ∨ (∃ i, 0 < x i) ∨ ∃ j, 0 < y j)
    (hxs : Summable fun i => ‖(x i : ℂ)‖⁻¹) (hys : Summable fun j => ‖((-(y j) : ℝ) : ℂ)‖⁻¹)
    {w t : ℂ} (hnorm : ‖w‖ = ‖t‖)
    (hwx : ∀ i, ((x i : ℝ) : ℂ) ≠ w) (htx : ∀ i, ((x i : ℝ) : ℂ) ≠ t)
    (hwy : ∀ j, ((-(y j) : ℝ) : ℂ) ≠ w) (hty : ∀ j, ((-(y j) : ℝ) : ℂ) ≠ t)
    (hfeq : edreiProductInf γ x y w = edreiProductInf γ x y t) :
    w = t ∨ w = (starRingEnd ℂ) t :=
  eq_or_conj_of_norm_eq hγ hx hy hnd hxs hys hnorm hwx htx hwy hty (by rw [hfeq])

/-! ### Non-vacuity

The hypotheses are satisfiable at a genuinely infinite family: `xᵢ = yᵢ = i + 1` with
`mᵢ = nᵢ = 1` has `∑ 1/(i+1)` divergent, so the geometric family `xᵢ = yᵢ = 2^i` is used
instead — the sum is then `∑ 2^{-i} = 2`, and every hypothesis holds. -/

theorem summable_pickTerm_geom (c : ℝ) (hc : |c| = 1) (z : ℂ) :
    Summable fun i : ℕ => pickTerm (c * (2 : ℝ) ^ i) 1 z := by
  have habs : ∀ i : ℕ, |c * (2 : ℝ) ^ i| = (2 : ℝ) ^ i := by
    intro i
    rw [abs_mul, hc, one_mul, abs_of_pos (by positivity)]
  refine summable_pickTerm (m := fun _ => 1) (fun i => ?_) ?_ z
  · have : |c * (2 : ℝ) ^ i| ≠ 0 := by rw [habs i]; positivity
    simpa using this
  · have hgeom : Summable fun i : ℕ => ((2 : ℝ)⁻¹) ^ i :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    refine hgeom.congr fun i => ?_
    rw [habs i, inv_pow]
    simp

theorem edreiRInf_im_nonneg_geom {z : ℂ} (hz : 0 ≤ z.im) :
    0 ≤ (edreiRInf 1 (fun i => (2 : ℝ) ^ i) (fun _ => 1)
      (fun j => (2 : ℝ) ^ j) (fun _ => 1) z).im := by
  have hpos : Summable fun i : ℕ => pickTerm ((2 : ℝ) ^ i) 1 z := by
    have := summable_pickTerm_geom 1 (by norm_num) z
    simpa using this
  have hneg : Summable fun j : ℕ => pickTerm (-((2 : ℝ) ^ j)) 1 z := by
    have := summable_pickTerm_geom (-1) (by norm_num) z
    simpa using this
  exact edreiRInf_im_nonneg zero_le_one (fun i => by positivity) (fun j => by positivity) hz
    hpos hneg

/-- Non-vacuity of the strict form, at the geometric family with `γ = 1`: the nondegeneracy
disjunct is met on its first branch and the summability hypotheses hold. -/
theorem edreiRInf_im_pos_geom {z : ℂ} (hz : 0 < z.im) :
    0 < (edreiRInf 1 (fun i => (2 : ℝ) ^ i) (fun _ => 1)
      (fun j => (2 : ℝ) ^ j) (fun _ => 1) z).im := by
  have hpos : Summable fun i : ℕ => pickTerm ((2 : ℝ) ^ i) 1 z := by
    have := summable_pickTerm_geom 1 (by norm_num) z
    simpa using this
  have hneg : Summable fun j : ℕ => pickTerm (-((2 : ℝ) ^ j)) 1 z := by
    have := summable_pickTerm_geom (-1) (by norm_num) z
    simpa using this
  exact edreiRInf_im_pos zero_le_one (fun i => by positivity) (fun j => by positivity) hz
    hpos hneg (Or.inl one_pos)

/-- **The canonical product at real points is real-symmetric.**  `conj` is a continuous ring
homomorphism, so it passes through the product, and each factor is fixed because `xᵢ` is real. -/
theorem canonicalProduct_conj {x : ℕ → ℝ} (hsum : Summable fun i => ‖(x i : ℂ)‖⁻¹) (z : ℂ) :
    Shields.canonicalProduct (fun i => (x i : ℂ)) (starRingEnd ℂ z)
      = starRingEnd ℂ (Shields.canonicalProduct (fun i => (x i : ℂ)) z) := by
  have hm := Shields.multipliable_canonical (a := fun i => (x i : ℂ)) hsum z
  have h := hm.map_tprod (starRingEnd ℂ) Complex.continuous_conj
  change (∏' i, (1 - (starRingEnd ℂ z) / (x i : ℂ)))
      = starRingEnd ℂ (∏' i, (1 - z / (x i : ℂ)))
  rw [h]
  exact tprod_congr fun i => by rw [map_sub, map_one, map_div₀, Complex.conj_ofReal]

/-- **`f(conj z) = conj f(z)`.**  The infinite factorization is real meromorphic, which with
`edreiProductInf_zero` and `im_neg_mul_logDeriv_edreiProductInf_nonneg` is the converse half of
`thm:Pick-Edrei` at an infinite family: normalized, real, and with `R` mapping the upper half-plane
into its closure. -/
theorem edreiProductInf_conj {γ : ℝ} {x y : ℕ → ℝ}
    (hxs : Summable fun i => ‖(x i : ℂ)‖⁻¹) (hys : Summable fun j => ‖((-(y j) : ℝ) : ℂ)‖⁻¹)
    (z : ℂ) :
    edreiProductInf γ x y (starRingEnd ℂ z) = starRingEnd ℂ (edreiProductInf γ x y z) := by
  have hexp : Complex.exp (-(γ : ℂ) * starRingEnd ℂ z)
      = starRingEnd ℂ (Complex.exp (-(γ : ℂ) * z)) := by
    rw [← Complex.exp_conj, map_mul, map_neg, Complex.conj_ofReal]
  change Complex.exp (-(γ : ℂ) * starRingEnd ℂ z)
        * Shields.canonicalProduct (fun i => (x i : ℂ)) (starRingEnd ℂ z)
        / Shields.canonicalProduct (fun j => ((-(y j) : ℝ) : ℂ)) (starRingEnd ℂ z)
      = starRingEnd ℂ (Complex.exp (-(γ : ℂ) * z)
        * Shields.canonicalProduct (fun i => (x i : ℂ)) z
        / Shields.canonicalProduct (fun j => ((-(y j) : ℝ) : ℂ)) z)
  rw [hexp, canonicalProduct_conj hxs, canonicalProduct_conj hys, map_div₀, map_mul]

/-- **The `R` of an infinite Edrei factorization is a Pick function.**  Everything above in one
statement: for `f = edreiProductInf` with positive zeros and poles and the Schoenberg--Edrei sum,
`-z f'/f` has nonnegative imaginary part on the closed upper half-plane.

The two summability hypotheses are the same one twice — `‖(xᵢ : ℂ)‖⁻¹` is `1/|xᵢ|` — which is why
this needs no third. -/
theorem im_neg_mul_logDeriv_edreiProductInf_nonneg {γ : ℝ} {x y : ℕ → ℝ}
    (hγ : 0 ≤ γ) (hxpos : ∀ i, 0 < x i) (hypos : ∀ j, 0 < y j)
    (hxs : Summable fun i => ‖(x i : ℂ)‖⁻¹) (hys : Summable fun j => ‖((-(y j) : ℝ) : ℂ)‖⁻¹)
    {z : ℂ} (hz : 0 ≤ z.im)
    (hzx : ∀ i, (x i : ℂ) ≠ z) (hzy : ∀ j, ((-(y j) : ℝ) : ℂ) ≠ z) :
    0 ≤ (-z * logDeriv (edreiProductInf γ x y) z).im := by
  have hnormx : ∀ i : ℕ, ‖(x i : ℂ)‖ = |x i| := fun i => by
    rw [Complex.norm_real, Real.norm_eq_abs]
  have hnormy : ∀ j : ℕ, ‖((-(y j) : ℝ) : ℂ)‖ = |(-(y j) : ℝ)| := fun j => by
    rw [Complex.norm_real, Real.norm_eq_abs]
  have hx0 : ∀ i, (x i : ℂ) ≠ 0 := fun i => by
    simpa using (hxpos i).ne'
  have hy0 : ∀ j, ((-(y j) : ℝ) : ℂ) ≠ 0 := fun j => by
    simpa using (neg_lt_zero.mpr (hypos j)).ne
  have hxp : Summable fun i => pickTerm (x i) 1 z :=
    summable_pickTerm (fun i => (hxpos i).ne') (hxs.congr fun i => by rw [hnormx i]; simp) z
  have hyp : Summable fun j => pickTerm (-(y j)) 1 z :=
    summable_pickTerm (fun j => (neg_lt_zero.mpr (hypos j)).ne)
      (hys.congr fun j => by rw [hnormy j]; simp) z
  rw [neg_mul_logDeriv_edreiProductInf hx0 hy0 hxs hys hzx hzy]
  exact edreiRInf_im_nonneg hγ hxpos hypos hz hxp hyp

/-- Non-vacuity of the factorization: the geometric family `xᵢ = yᵢ = 2ⁱ` at `z = i`, where every
hypothesis holds — the points are nonzero, their reciprocals summable, and a purely imaginary `z`
avoids all of them.  Without a witness the identity would be consistent with an empty hypothesis
class, and the summability and avoidance clauses pull in opposite directions. -/
theorem neg_mul_logDeriv_edreiProductInf_nonvacuous :
    -Complex.I * logDeriv (edreiProductInf 1 (fun i => (2 : ℝ) ^ i) (fun j => (2 : ℝ) ^ j))
        Complex.I
      = edreiRInf 1 (fun i => (2 : ℝ) ^ i) (fun _ => 1) (fun j => (2 : ℝ) ^ j) (fun _ => 1)
        Complex.I := by
  have hnormpos : ∀ i : ℕ, ‖(((2 : ℝ) ^ i : ℝ) : ℂ)‖ = (2 : ℝ) ^ i := fun i => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hnormneg : ∀ j : ℕ, ‖((-((2 : ℝ) ^ j) : ℝ) : ℂ)‖ = (2 : ℝ) ^ j := fun j => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
  have hgeom : Summable fun i : ℕ => ((2 : ℝ)⁻¹) ^ i :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hxs : Summable fun i : ℕ => ‖(((2 : ℝ) ^ i : ℝ) : ℂ)‖⁻¹ :=
    hgeom.congr fun i => by rw [hnormpos i, inv_pow]
  have hys : Summable fun j : ℕ => ‖((-((2 : ℝ) ^ j) : ℝ) : ℂ)‖⁻¹ :=
    hgeom.congr fun j => by rw [hnormneg j, inv_pow]
  have hne : ∀ w : ℝ, ((w : ℝ) : ℂ) ≠ Complex.I := by
    intro w hcon
    have := congrArg Complex.im hcon
    simp at this
  refine neg_mul_logDeriv_edreiProductInf ?_ ?_ hxs hys (fun i => hne _) (fun j => hne _)
  · intro i
    simp
  · intro j
    simp

/-- **The converse half of `thm:Pick-Edrei` at an infinite family**, in one statement.  The three
clauses are the ones `PickEdrei` proves for `Fin a`/`Fin b` — `edreiProduct_zero`,
`edreiProduct_conj`, `mapsUpper_edreiProduct` — with the third read through `R` rather than through
`MapsUpper`, since `R` is where the infinite series lives and the half-plane statement is its
imaginary part. -/
theorem edreiProductInf_converse {γ : ℝ} {x y : ℕ → ℝ}
    (hγ : 0 ≤ γ) (hxpos : ∀ i, 0 < x i) (hypos : ∀ j, 0 < y j)
    (hxs : Summable fun i => ‖(x i : ℂ)‖⁻¹)
    (hys : Summable fun j => ‖((-(y j) : ℝ) : ℂ)‖⁻¹) :
    edreiProductInf γ x y 0 = 1 ∧
      (∀ z : ℂ, edreiProductInf γ x y (starRingEnd ℂ z)
        = starRingEnd ℂ (edreiProductInf γ x y z)) ∧
      ∀ z : ℂ, 0 ≤ z.im → (∀ i, (x i : ℂ) ≠ z) → (∀ j, ((-(y j) : ℝ) : ℂ) ≠ z) →
        0 ≤ (-z * logDeriv (edreiProductInf γ x y) z).im :=
  ⟨edreiProductInf_zero γ x y, fun z => edreiProductInf_conj hxs hys z,
    fun _ hz hzx hzy =>
      im_neg_mul_logDeriv_edreiProductInf_nonneg hγ hxpos hypos hxs hys hz hzx hzy⟩

/-- Non-vacuity of the recovery step's hypotheses, at the geometric family on the unit ball.  The
bundle is large and two of its clauses pull against each other — `U` has to contain the origin
while avoiding every atom, and summability of the reciprocals is what pushes the atoms away from
it — so a witness is worth having even though the only `f` satisfying the bundle is
`edreiProductInf` itself. -/
theorem eqOn_edreiProductInf_of_neg_mul_logDeriv_nonvacuous :
    Set.EqOn (edreiProductInf 1 (fun i => (2 : ℝ) ^ i) (fun j => (2 : ℝ) ^ j))
      (edreiProductInf 1 (fun i => (2 : ℝ) ^ i) (fun j => (2 : ℝ) ^ j))
      (Metric.ball (0 : ℂ) 1) := by
  have hnormpos : ∀ i : ℕ, ‖(((2 : ℝ) ^ i : ℝ) : ℂ)‖ = (2 : ℝ) ^ i := fun i => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hnormneg : ∀ j : ℕ, ‖((-((2 : ℝ) ^ j) : ℝ) : ℂ)‖ = (2 : ℝ) ^ j := fun j => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
  have hgeom : Summable fun i : ℕ => ((2 : ℝ)⁻¹) ^ i :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hxs : Summable fun i : ℕ => ‖(((2 : ℝ) ^ i : ℝ) : ℂ)‖⁻¹ :=
    hgeom.congr fun i => by rw [hnormpos i, inv_pow]
  have hys : Summable fun j : ℕ => ‖((-((2 : ℝ) ^ j) : ℝ) : ℂ)‖⁻¹ :=
    hgeom.congr fun j => by rw [hnormneg j, inv_pow]
  have hone : ∀ i : ℕ, (1 : ℝ) ≤ (2 : ℝ) ^ i := fun i => one_le_pow₀ (by norm_num)
  have hfar : ∀ (w : ℂ), w ∈ Metric.ball (0 : ℂ) 1 → ∀ (r : ℝ), 1 ≤ ‖((r : ℝ) : ℂ)‖ →
      ((r : ℝ) : ℂ) ≠ w := by
    intro w hw r hr hcon
    rw [Metric.mem_ball, dist_zero_right] at hw
    rw [hcon] at hr
    linarith
  have hzx : ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ i : ℕ, (((2 : ℝ) ^ i : ℝ) : ℂ) ≠ z :=
    fun z hz i => hfar z hz _ (by rw [hnormpos i]; exact hone i)
  have hzy : ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ j : ℕ, ((-((2 : ℝ) ^ j) : ℝ) : ℂ) ≠ z :=
    fun z hz j => hfar z hz _ (by rw [hnormneg j]; exact hone j)
  have hxc : ∀ i : ℕ, (((2 : ℝ) ^ i : ℝ) : ℂ) ≠ 0 := fun i => by simp
  have hyc : ∀ j : ℕ, ((-((2 : ℝ) ^ j) : ℝ) : ℂ) ≠ 0 := fun j => by simp
  refine eqOn_edreiProductInf_of_neg_mul_logDeriv Metric.isOpen_ball
    (convex_ball (0 : ℂ) 1).isPreconnected (by simp) (fun i => by positivity)
    (fun j => by positivity) hxs hys hzx hzy
    (differentiableOn_edreiProductInf hyc hxs hys hzy)
    (edreiProductInf_ne_zero hxc hyc hxs hys hzx hzy)
    (edreiProductInf_zero 1 _ _) fun z hz _ =>
    neg_mul_logDeriv_edreiProductInf hxc hyc hxs hys (hzx z hz) (hzy z hz)

/-- **Non-vacuity of the forward direction**, at the geometric family on the unit ball with
`γ = 1`.  The bundle has eighteen clauses and several of them pull against each other — the
Schoenberg--Edrei sums push the atoms to infinity, `U` must contain the origin and miss every
atom, and the Pick and reality clauses constrain `R` on the whole upper half-plane rather than on
`U` — so a witness is what keeps the theorem from being about nothing. -/
theorem exists_eqOn_edreiProductInf_of_pick_nonvacuous :
    ∃ γ : ℝ, 0 ≤ γ ∧ Set.EqOn (edreiProductInf 1 (fun i => (2 : ℝ) ^ i) (fun j => (2 : ℝ) ^ j))
      (edreiProductInf γ (fun i => (2 : ℝ) ^ i) (fun j => (2 : ℝ) ^ j))
      (Metric.ball (0 : ℂ) 1) := by
  set X : ℕ → ℝ := fun i => (2 : ℝ) ^ i with hX
  set f : ℂ → ℂ := edreiProductInf 1 X X with hf
  have hnormpos : ∀ i : ℕ, ‖((X i : ℝ) : ℂ)‖ = X i := fun i => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hnormneg : ∀ j : ℕ, ‖((-(X j) : ℝ) : ℂ)‖ = X j := fun j => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
  have hgeom : Summable fun i : ℕ => ((2 : ℝ)⁻¹) ^ i :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hxs : Summable fun i : ℕ => ‖((X i : ℝ) : ℂ)‖⁻¹ :=
    hgeom.congr fun i => by rw [hnormpos i, hX, inv_pow]
  have hys : Summable fun j : ℕ => ‖((-(X j) : ℝ) : ℂ)‖⁻¹ :=
    hgeom.congr fun j => by rw [hnormneg j, hX, inv_pow]
  have hsum2 : HasSum (fun i : ℕ => (1 : ℝ) / X i) 2 := by
    have h := hasSum_geometric_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)
    have h2 : ((1 : ℝ) - (2 : ℝ)⁻¹)⁻¹ = 2 := by norm_num
    rw [h2] at h
    refine h.congr_fun fun i => ?_
    simp [hX, inv_pow]
  have hxc : ∀ i, ((X i : ℝ) : ℂ) ≠ 0 := fun i => by
    simpa using (by positivity : (0 : ℝ) < X i).ne'
  have hyc : ∀ j, ((-(X j) : ℝ) : ℂ) ≠ 0 := fun j => by
    simpa using (by positivity : (0 : ℝ) < X j).ne'
  have hone : ∀ i : ℕ, (1 : ℝ) ≤ X i := fun i => one_le_pow₀ (by norm_num)
  have hfar : ∀ w : ℂ, w ∈ Metric.ball (0 : ℂ) 1 → ∀ r : ℝ, 1 ≤ ‖((r : ℝ) : ℂ)‖ →
      ((r : ℝ) : ℂ) ≠ w := by
    intro w hw r hr hcon
    rw [Metric.mem_ball, dist_zero_right] at hw
    rw [hcon] at hr
    linarith
  have hzx : ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ i : ℕ, ((X i : ℝ) : ℂ) ≠ z :=
    fun z hz i => hfar z hz _ (by rw [hnormpos i]; exact hone i)
  have hzy : ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ j : ℕ, ((-(X j) : ℝ) : ℂ) ≠ z :=
    fun z hz j => hfar z hz _ (by rw [hnormneg j]; exact hone j)
  -- the summability of the `pickTerm`s, at every point off the atoms
  have hpx : ∀ z : ℂ, Summable fun i => pickTerm (X i) 1 z := fun z =>
    summable_pickTerm (fun i => (by positivity : (0 : ℝ) < X i).ne')
      (hgeom.congr fun i => by rw [abs_of_pos (by positivity : (0 : ℝ) < X i), hX, inv_pow]; simp)
      z
  have hpy : ∀ z : ℂ, Summable fun j => pickTerm (-(X j)) 1 z := fun z =>
    summable_pickTerm (fun j => (neg_lt_zero.mpr (by positivity : (0 : ℝ) < X j)).ne)
      (hgeom.congr fun j => by
        rw [abs_neg, abs_of_pos (by positivity : (0 : ℝ) < X j), hX, inv_pow]; simp)
      z
  -- the pole set is real, so a point off it stays off it under conjugation
  have hconjAtom : ∀ (r : ℝ) (u : ℂ), ((r : ℝ) : ℂ) ≠ u → ((r : ℝ) : ℂ) ≠ (starRingEnd ℂ) u := by
    intro r u h hcon
    exact h (by
      have := congrArg (starRingEnd ℂ) hcon
      rwa [Complex.conj_ofReal, Complex.conj_conj] at this)
  refine exists_eqOn_edreiProductInf_of_pick (E := fun u : ℂ => (1 : ℂ) * u) (A := 2) (B := 2)
    Metric.isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected (by simp)
    (fun i => by positivity) (fun j => by positivity) (by fun_prop) hsum2 hsum2 hxs hys hzx hzy
    (differentiableOn_edreiProductInf hyc hxs hys hzy)
    (edreiProductInf_ne_zero hxc hyc hxs hys hzx hzy)
    (edreiProductInf_zero 1 X X) ?_ ?_ ?_
  · -- the split, from `split_edreiRInf` after rewriting `-u f'/f` as `edreiRInf`
    intro u hu
    have hux : ∀ i, ((X i : ℝ) : ℂ) ≠ u := fun i => hu (Sum.inl i)
    have huy : ∀ j, ((-(X j) : ℝ) : ℂ) ≠ u := fun j => hu (Sum.inr j)
    have hrw : -u * logDeriv f u = edreiRInf 1 X (fun _ => 1) X (fun _ => 1) u :=
      neg_mul_logDeriv_edreiProductInf hxc hyc hxs hys hux huy
    rw [hrw]
    have hsplit := split_edreiRInf (γ := 1) (m := fun _ => 1) (n := fun _ => 1)
      (fun i => by positivity) (fun j => by positivity)
      (hgeom.congr fun i => by
        rw [abs_of_pos (by positivity : (0 : ℝ) < X i), hX, inv_pow]; simp)
      (hgeom.congr fun j => by
        rw [abs_of_pos (by positivity : (0 : ℝ) < X j), hX, inv_pow]; simp) u hu
    simpa using hsplit
  · -- reality, through `edreiRInf_conj`
    intro u hu
    have hux : ∀ i, ((X i : ℝ) : ℂ) ≠ u := fun i => hu (Sum.inl i)
    have huy : ∀ j, ((-(X j) : ℝ) : ℂ) ≠ u := fun j => hu (Sum.inr j)
    have hcx : ∀ i, ((X i : ℝ) : ℂ) ≠ (starRingEnd ℂ) u := fun i => hconjAtom _ _ (hux i)
    have hcy : ∀ j, ((-(X j) : ℝ) : ℂ) ≠ (starRingEnd ℂ) u := fun j => hconjAtom _ _ (huy j)
    rw [neg_mul_logDeriv_edreiProductInf hxc hyc hxs hys hcx hcy,
      neg_mul_logDeriv_edreiProductInf hxc hyc hxs hys hux huy]
    exact edreiRInf_conj (hpx u) (hpy u)
  · -- the Pick property, on the whole upper half-plane: the atoms are real
    intro z hz
    have hux : ∀ i, ((X i : ℝ) : ℂ) ≠ z := by
      intro i hcon
      have : z.im = 0 := by rw [← hcon]; simp
      linarith
    have huy : ∀ j, ((-(X j) : ℝ) : ℂ) ≠ z := by
      intro j hcon
      have : z.im = 0 := by rw [← hcon]; simp
      linarith
    exact im_neg_mul_logDeriv_edreiProductInf_nonneg zero_le_one
      (fun i => by positivity) (fun j => by positivity) hxs hys hz.le hux huy

/-- **The second disjunct of `lem:circular-rigidity` is not padding.**  At the geometric family,
`i` and its conjugate have the same modulus and the same `|f|` — reality of the factorization
gives the second — while being distinct.  So `eq_or_conj_of_norm_eq` cannot be strengthened to
`w = t`. -/
theorem eq_or_conj_of_norm_eq_sharp :
    ‖edreiProductInf 1 (fun i => (2 : ℝ) ^ i) (fun j => (2 : ℝ) ^ j) Complex.I‖
        = ‖edreiProductInf 1 (fun i => (2 : ℝ) ^ i) (fun j => (2 : ℝ) ^ j)
          ((starRingEnd ℂ) Complex.I)‖
      ∧ (Complex.I : ℂ) ≠ (starRingEnd ℂ) Complex.I := by
  have hnormpos : ∀ i : ℕ, ‖(((2 : ℝ) ^ i : ℝ) : ℂ)‖ = (2 : ℝ) ^ i := fun i => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hnormneg : ∀ j : ℕ, ‖((-((2 : ℝ) ^ j) : ℝ) : ℂ)‖ = (2 : ℝ) ^ j := fun j => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
  have hgeom : Summable fun i : ℕ => ((2 : ℝ)⁻¹) ^ i :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hxs : Summable fun i : ℕ => ‖(((2 : ℝ) ^ i : ℝ) : ℂ)‖⁻¹ :=
    hgeom.congr fun i => by rw [hnormpos i, inv_pow]
  have hys : Summable fun j : ℕ => ‖((-((2 : ℝ) ^ j) : ℝ) : ℂ)‖⁻¹ :=
    hgeom.congr fun j => by rw [hnormneg j, inv_pow]
  refine ⟨?_, ?_⟩
  · rw [edreiProductInf_conj hxs hys Complex.I, RCLike.norm_conj]
  · intro hcon
    have h := congrArg Complex.im hcon
    simp at h
    linarith

/-! ### Axiom footprint -/

/-- info: 'EdreiClass.PickEdrei.pickTerm_im' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pickTerm_im

/-- info: 'EdreiClass.PickEdrei.summable_pickTerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms summable_pickTerm

/-- info: 'EdreiClass.PickEdrei.edreiRInf_im_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms edreiRInf_im_nonneg

/-- info: 'EdreiClass.PickEdrei.summable_weight_of_summable_pickTerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms summable_weight_of_summable_pickTerm

/-- info: 'EdreiClass.PickEdrei.edreiRInf_im_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms edreiRInf_im_pos

/-- info: 'EdreiClass.PickEdrei.neg_mul_logDeriv_zeroFactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms neg_mul_logDeriv_zeroFactor

/-- info: 'EdreiClass.PickEdrei.neg_mul_logDeriv_poleFactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms neg_mul_logDeriv_poleFactor

/-- info: 'EdreiClass.PickEdrei.neg_mul_logDeriv_canonicalProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms neg_mul_logDeriv_canonicalProduct

/-- info: 'EdreiClass.PickEdrei.neg_mul_logDeriv_edreiProductInf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms neg_mul_logDeriv_edreiProductInf

/-- info: 'EdreiClass.PickEdrei.im_neg_mul_logDeriv_edreiProductInf_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms im_neg_mul_logDeriv_edreiProductInf_nonneg

/-- info: 'EdreiClass.PickEdrei.edreiProductInf_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms edreiProductInf_conj

/-- info: 'EdreiClass.PickEdrei.edreiProductInf_converse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms edreiProductInf_converse

/-- info: 'EdreiClass.PickEdrei.eqOn_of_neg_mul_logDeriv_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eqOn_of_neg_mul_logDeriv_eq

/-- info: 'EdreiClass.PickEdrei.eqOn_edreiProductInf_of_neg_mul_logDeriv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms eqOn_edreiProductInf_of_neg_mul_logDeriv

end PickEdrei

end EdreiClass
