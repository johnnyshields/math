/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Shields
-/
import NewtonBoundary.RadiusSelection
import NewtonBoundary.HadamardConstancy
import NewtonBoundary.RepeatedFactor

/-!
# `eq:Phi-product` is a theorem

Formalizes `shields-2026-toeplitz-newton-boundary.tex`, `thm:ML-spectrum`, `eq:Phi-product`.

`MLProductData` carried Hadamard's genus-zero factorization of `E_{m,m}` as a cited hypothesis.
It is proved here from the **zero data alone** — the zeros are positive, strictly increasing,
exhaustive, simple, and grow like `j^m` — which is what the cited enumeration actually supplies.
What remains cited about `E_{m,m}` is therefore a statement about its zero set, not a
factorization.

The chain, each link built in this development:

* `MinimumModulus`, `MinimumModulusBands` — the lower bound for `∏(1-λ/w_j)` off the unit discs
  about the zeros, in three bands, using only that the zeros lie on a ray;
* `ProductGrowth` — the band is short and the far tail is small, so both exponents stay below one;
* `RadiusSelection` — a frequent set of radii at distance at least `1` from every zero, by
  pigeonhole.  On such a circle the bound holds at **every** point, because `‖λ‖ = R` already
  forces `‖λ - w_j‖ ≥ |R - w_j|`: the zeros being real is what removes the exceptional set, and
  with it the maximum-principle step the general theory needs;
* `HadamardConstancy` — an entire zero-free function bounded by `\exp(Λ(R))` on a frequent set of
  circles with `Λ(R) = o(R)` is constant.

`logMax` is that `Λ`, assembled from `MittagLefflerOrder.norm_Phi_le` above and the minimum
modulus below, and `tendsto_logMax_div` is the growth condition: `R^{1/m}` from the numerator,
`O(R^{1/2})` from the far band, and `O(R^{1/m}\log R)` from the middle band, all `o(R)` once
`m ≥ 2`.

Sorry-free.
-/

open Complex Metric Filter Topology

namespace NewtonBoundary

/-! ### The ray removes the exceptional set -/

/-- On the circle of radius `R`, the distance to a positive real `w` is at least `|R - w|`.
This is why no exceptional set survives: the bound of `MinimumModulusBands` needs a lower bound on
`‖λ - w_j‖` at each point of the circle, and for zeros on a ray the radius alone supplies it. -/
theorem dist_ge_of_norm_eq {R w : ℝ} (hw : 0 < w) {lam : ℂ} (hlam : ‖lam‖ = R) :
    |R - w| ≤ ‖lam - ((w : ℝ) : ℂ)‖ := by
  have h := abs_norm_sub_norm_le lam ((w : ℝ) : ℂ)
  rwa [hlam, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw] at h

/-! ### The growth function -/

/-- The logarithm of the bound on `Φ_m/∏(1-λ/w_j)` over the circle of radius `R`: the numerator's
order-`1/m` growth, the far band's `2R∑_{w_j ≥ 2R}w_j^{-1}`, and the middle band's
`|B|\log(2R)`. -/
noncomputable def logMax (m : ℕ) (c : ℝ) (w : ℕ → ℝ) (R : ℝ) : ℝ :=
  Real.log (Nat.factorial (m - 1)) + R ^ ((m : ℝ)⁻¹)
    + 2 * R * (∑' j, farRecip w R j)
    + (⌈(2 * R) ^ ((m : ℝ)⁻¹) / c⌉₊ : ℝ) * Real.log (2 * R)

/-- **The far tail vanishes.**  `∑_{w_j ≥ 2R}w_j^{-1} → 0`: the head below any fixed index
contributes at most `j₁/(2R)`, and past it the growth puts the tail under a `p`-series, so
choosing `j₁` first and then `R` makes both halves small. -/
theorem tendsto_tsum_farRecip {m : ℕ} (hm : 2 ≤ m) {w : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hpos : ∀ j, 0 < w j) (hgrow : ∀ j : ℕ, (c * (j : ℝ)) ^ m ≤ w j) :
    Tendsto (fun R => ∑' j, farRecip w R j) atTop (𝓝 0) := by
  have hsum : Summable fun j => (w j)⁻¹ := summable_inv_of_growth hpos hc hm hgrow
  rw [NormedAddGroup.tendsto_nhds_zero]
  intro ε hε
  have hcm : (0 : ℝ) < (c ^ m)⁻¹ := by positivity
  set j₁ : ℕ := ⌈4 * ((c ^ m)⁻¹) / ε⌉₊ + 2 with hj₁def
  have hj₁2 : 2 ≤ j₁ := by omega
  have hj₁pos : (0 : ℝ) < (j₁ : ℝ) := by
    have : (0 : ℕ) < j₁ := by omega
    exact_mod_cast this
  have hj₁m1 : 4 * ((c ^ m)⁻¹) / ε ≤ ((j₁ - 1 : ℕ) : ℝ) := by
    have hle : (⌈4 * ((c ^ m)⁻¹) / ε⌉₊ : ℝ) ≤ ((j₁ - 1 : ℕ) : ℝ) := by
      have : ⌈4 * ((c ^ m)⁻¹) / ε⌉₊ ≤ j₁ - 1 := by omega
      exact_mod_cast this
    exact le_trans (Nat.le_ceil _) hle
  have hm1pos : (0 : ℝ) < ((j₁ - 1 : ℕ) : ℝ) := by
    have : (0 : ℕ) < j₁ - 1 := by omega
    exact_mod_cast this
  filter_upwards [eventually_ge_atTop (max 1 (2 * (j₁ : ℝ) / ε))] with R hR
  have hR1 : (1 : ℝ) ≤ R := le_trans (le_max_left _ _) hR
  have hRpos : (0 : ℝ) < R := by linarith
  have hRj : 2 * (j₁ : ℝ) / ε ≤ R := le_trans (le_max_right _ _) hR
  have hnn : (0 : ℝ) ≤ ∑' j, farRecip w R j := by
    refine tsum_nonneg fun j => ?_
    rw [farRecip]
    split_ifs with h
    · exact le_of_lt (inv_pos.mpr (hpos j))
    · exact le_refl 0
  have hbd := tsum_farRecip_le hc hm hpos hgrow hsum hRpos hj₁2
  have hhead : (j₁ : ℝ) / (2 * R) ≤ ε / 4 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    rw [div_le_iff₀ hε] at hRj
    nlinarith
  have htail : ((c ^ m)⁻¹) * (((j₁ - 1 : ℕ) : ℝ))⁻¹ ≤ ε / 4 := by
    have hinv : (((j₁ - 1 : ℕ) : ℝ))⁻¹ ≤ ε / (4 * ((c ^ m)⁻¹)) := by
      rw [le_div_iff₀ (by positivity), inv_mul_eq_div, div_le_iff₀ hm1pos]
      rw [div_le_iff₀ hε] at hj₁m1
      nlinarith
    calc ((c ^ m)⁻¹) * (((j₁ - 1 : ℕ) : ℝ))⁻¹
        ≤ ((c ^ m)⁻¹) * (ε / (4 * ((c ^ m)⁻¹))) := by gcongr
      _ = ε / 4 := by field_simp
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  linarith

/-- **The growth condition.**  `logMax(R) = o(R)`: the three pieces are `R^{1/m}`, `O(R^{1/2})`
and `O(R^{1/m}\log R)`, and `m ≥ 2` puts every exponent below one. -/
theorem tendsto_logMax_div {m : ℕ} (hm : 2 ≤ m) {w : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hpos : ∀ j, 0 < w j) (hgrow : ∀ j : ℕ, (c * (j : ℝ)) ^ m ≤ w j) :
    Tendsto (fun R => logMax m c w R / R) atTop (𝓝 0) := by
  have hminv : ((m : ℝ)⁻¹) ≤ 1 / 2 := by
    have h2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    linarith
  have hminv0 : (0 : ℝ) ≤ ((m : ℝ)⁻¹) := by positivity
  -- the middle band's contribution
  have hmid : Tendsto (fun R : ℝ =>
      (⌈(2 * R) ^ ((m : ℝ)⁻¹) / c⌉₊ : ℝ) * Real.log (2 * R) / R) atTop (𝓝 0) := by
    have hmaj : Tendsto (fun R : ℝ =>
        (2 / c) * (R ^ (1 / 2 : ℝ) * Real.log R / R)
          + (2 * Real.log 2 / c) * (R ^ (1 / 2 : ℝ) / R)
          + Real.log R / R + Real.log 2 / R) atTop (𝓝 0) := by
      have h1 : Tendsto (fun R : ℝ => (2 / c) * (R ^ (1 / 2 : ℝ) * Real.log R / R))
          atTop (𝓝 0) := by
        simpa using
          (tendsto_rpow_mul_log_div_atTop (by norm_num) (by norm_num)).const_mul (2 / c)
      have h2 : Tendsto (fun R : ℝ => (2 * Real.log 2 / c) * (R ^ (1 / 2 : ℝ) / R))
          atTop (𝓝 0) := by
        simpa using (tendsto_rpow_div_atTop (by norm_num)).const_mul (2 * Real.log 2 / c)
      have h3 : Tendsto (fun R : ℝ => Real.log R / R) atTop (𝓝 0) := by
        have h := tendsto_rpow_mul_log_div_atTop (a := 0) (by norm_num) (by norm_num)
        refine h.congr fun R => ?_
        rw [Real.rpow_zero, one_mul]
      have h4 : Tendsto (fun R : ℝ => Real.log 2 / R) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      simpa using ((h1.add h2).add h3).add h4
    refine squeeze_zero' ?_ ?_ hmaj
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
      have hlog : (0 : ℝ) ≤ Real.log (2 * R) := Real.log_nonneg (by linarith)
      have hc0 : (0 : ℝ) ≤ (⌈(2 * R) ^ ((m : ℝ)⁻¹) / c⌉₊ : ℝ) := Nat.cast_nonneg _
      positivity
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
      have hRpos : (0 : ℝ) < R := by linarith
      have h2R : (1 : ℝ) ≤ 2 * R := by linarith
      have hlog : (0 : ℝ) ≤ Real.log (2 * R) := Real.log_nonneg h2R
      have hlogsplit : Real.log (2 * R) = Real.log 2 + Real.log R :=
        Real.log_mul (by norm_num) hRpos.ne'
      have hlogR : (0 : ℝ) ≤ Real.log R := Real.log_nonneg hR
      have hlog2 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      -- the ceiling of the band count
      have hbase : (2 * R) ^ ((m : ℝ)⁻¹) ≤ 2 * R ^ (1 / 2 : ℝ) := by
        have hsplit : (2 * R) ^ ((m : ℝ)⁻¹) = (2 : ℝ) ^ ((m : ℝ)⁻¹) * R ^ ((m : ℝ)⁻¹) :=
          Real.mul_rpow (by norm_num) hRpos.le
        have hp2 : (2 : ℝ) ^ ((m : ℝ)⁻¹) ≤ 2 := by
          calc (2 : ℝ) ^ ((m : ℝ)⁻¹) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = 2 := Real.rpow_one 2
        have hpR : R ^ ((m : ℝ)⁻¹) ≤ R ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hR hminv
        have hpRnn : (0 : ℝ) ≤ R ^ ((m : ℝ)⁻¹) := Real.rpow_nonneg hRpos.le _
        rw [hsplit]
        nlinarith [Real.rpow_nonneg hRpos.le (1 / 2 : ℝ)]
      have hceil : (⌈(2 * R) ^ ((m : ℝ)⁻¹) / c⌉₊ : ℝ) ≤ 2 * R ^ (1 / 2 : ℝ) / c + 1 := by
        refine le_trans (le_of_lt (Nat.ceil_lt_add_one (by positivity))) ?_
        have : (2 * R) ^ ((m : ℝ)⁻¹) / c ≤ 2 * R ^ (1 / 2 : ℝ) / c := by gcongr
        linarith
      have hprod : (⌈(2 * R) ^ ((m : ℝ)⁻¹) / c⌉₊ : ℝ) * Real.log (2 * R)
          ≤ (2 * R ^ (1 / 2 : ℝ) / c + 1) * (Real.log 2 + Real.log R) := by
        rw [← hlogsplit]
        exact mul_le_mul_of_nonneg_right hceil hlog
      have hfinal : (2 * R ^ (1 / 2 : ℝ) / c + 1) * (Real.log 2 + Real.log R) / R
          = (2 / c) * (R ^ (1 / 2 : ℝ) * Real.log R / R)
            + (2 * Real.log 2 / c) * (R ^ (1 / 2 : ℝ) / R)
            + Real.log R / R + Real.log 2 / R := by
        field_simp
        ring
      calc (⌈(2 * R) ^ ((m : ℝ)⁻¹) / c⌉₊ : ℝ) * Real.log (2 * R) / R
          ≤ (2 * R ^ (1 / 2 : ℝ) / c + 1) * (Real.log 2 + Real.log R) / R := by gcongr
        _ = _ := hfinal
  -- the three remaining pieces
  have h1 : Tendsto (fun R : ℝ => Real.log (Nat.factorial (m - 1)) / R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h2 : Tendsto (fun R : ℝ => R ^ ((m : ℝ)⁻¹) / R) atTop (𝓝 0) :=
    tendsto_rpow_div_atTop (by linarith)
  have h3 : Tendsto (fun R : ℝ => 2 * (∑' j, farRecip w R j)) atTop (𝓝 0) := by
    simpa using (tendsto_tsum_farRecip hm hc hpos hgrow).const_mul (2 : ℝ)
  have hrw : ∀ᶠ R : ℝ in atTop, logMax m c w R / R
      = Real.log (Nat.factorial (m - 1)) / R + R ^ ((m : ℝ)⁻¹) / R
        + 2 * (∑' j, farRecip w R j)
        + (⌈(2 * R) ^ ((m : ℝ)⁻¹) / c⌉₊ : ℝ) * Real.log (2 * R) / R := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    rw [logMax]
    field_simp
  refine Tendsto.congr' (hrw.mono fun x hx => hx.symm) ?_
  simpa using ((h1.add h2).add h3).add hmid

/-! ### The bound on a circle -/

/-- **The circle bound.**  On a circle of radius `R ≥ 1` at distance at least `1` from every
zero, the entire quotient `Φ_m/∏(1-λ/w_j)` is at most `\exp(\mathrm{logMax}(R))`. -/
theorem norm_entireQuot_le_on_circle {m : ℕ} (hm : 2 ≤ m) {w : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hpos : ∀ j, 0 < w j) (hgrow : ∀ j : ℕ, (c * (j : ℝ)) ^ m ≤ w j)
    {R : ℝ} (hR : 1 ≤ R) (hdist : ∀ j, 1 ≤ |R - w j|)
    {lam : ℂ} (hlam : ‖lam‖ = R) :
    ‖entireQuot (Phi m) (Shields.canonicalProduct fun j => ((w j : ℝ) : ℂ)) lam‖
      ≤ Real.exp (logMax m c w R) := by
  have hsum : Summable fun j => (w j)⁻¹ := summable_inv_of_growth hpos hc hm hgrow
  have hsumc : Summable fun j => ‖((w j : ℝ) : ℂ)‖⁻¹ := by
    refine hsum.congr fun j => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hpos j)]
  have hRpos : (0 : ℝ) < R := by linarith
  have hdist' : ∀ j, (1 : ℝ) ≤ ‖lam - ((w j : ℝ) : ℂ)‖ := fun j =>
    le_trans (hdist j) (dist_ge_of_norm_eq (hpos j) hlam)
  have hne : ∀ j, ((w j : ℝ) : ℂ) ≠ 0 := fun j => Complex.ofReal_ne_zero.mpr (hpos j).ne'
  have hPne : Shields.canonicalProduct (fun j => ((w j : ℝ) : ℂ)) lam ≠ 0 := by
    intro h
    obtain ⟨j, hj⟩ := (Shields.canonicalProduct_eq_zero_iff hne hsumc lam).mp h
    have hd := hdist' j
    rw [hj, sub_self, norm_zero] at hd
    linarith
  have hDpos : (0 : ℝ) < ‖Shields.canonicalProduct (fun j => ((w j : ℝ) : ℂ)) lam‖ :=
    norm_pos_iff.mpr hPne
  -- the lower bound on the product
  have hlogb : Real.log (1 / (2 * R)) ≤ 0 :=
    Real.log_nonpos (by positivity) (by rw [div_le_one (by linarith)]; linarith)
  have hlow := log_norm_canonicalProduct_ge hpos hsumc hsum hRpos one_pos
    (Finset.range ⌈(2 * R) ^ ((m : ℝ)⁻¹) / c⌉₊)
    (card_band_le hc (by omega : 1 ≤ m) hgrow hRpos) hlogb hlam hdist'
  rw [Finset.card_range, one_div, Real.log_inv] at hlow
  set T : ℝ := ∑' j, farRecip w R j with hT
  set K : ℝ := (⌈(2 * R) ^ ((m : ℝ)⁻¹) / c⌉₊ : ℝ) with hK
  have hDge : Real.exp (-(2 * R * T) - K * Real.log (2 * R))
      ≤ ‖Shields.canonicalProduct (fun j => ((w j : ℝ) : ℂ)) lam‖ := by
    rw [← Real.exp_log hDpos]
    refine Real.exp_le_exp.mpr ?_
    have : -(2 * R * T) + K * -Real.log (2 * R) = -(2 * R * T) - K * Real.log (2 * R) := by ring
    linarith [hlow, this ▸ hlow]
  -- the upper bound on the numerator
  have hAt : (1 : ℝ) ≤ ‖lam‖ := by rw [hlam]; exact hR
  have hnum : ‖Phi m lam‖ ≤ (Nat.factorial (m - 1) : ℝ) * Real.exp (R ^ ((m : ℝ)⁻¹)) := by
    have h := norm_Phi_le (by omega : 1 ≤ m) hAt
    rwa [hlam] at h
  have hApos : (0 : ℝ) < (Nat.factorial (m - 1) : ℝ) := by
    exact_mod_cast Nat.factorial_pos (m - 1)
  rw [entireQuot_of_ne hPne, norm_div]
  calc ‖Phi m lam‖ / ‖Shields.canonicalProduct (fun j => ((w j : ℝ) : ℂ)) lam‖
      ≤ ((Nat.factorial (m - 1) : ℝ) * Real.exp (R ^ ((m : ℝ)⁻¹)))
          / Real.exp (-(2 * R * T) - K * Real.log (2 * R)) := by
        gcongr
    _ = Real.exp (logMax m c w R) := by
        rw [← Real.exp_log hApos, ← Real.exp_add, ← Real.exp_sub]
        congr 1
        rw [logMax]
        ring

/-! ### The factorization -/

/-- **Hadamard's factorization for `Φ_m`, proved.**  The entire quotient is constant, hence equal
to its value `Φ_m(0)` at the origin. -/
theorem entireQuot_Phi_const {m : ℕ} (hm : 2 ≤ m) {w : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hpos : ∀ j, 0 < w j) (hmono : StrictMono w)
    (hgrow : ∀ j : ℕ, (c * (j : ℝ)) ^ m ≤ w j)
    (hzero : ∀ j, Phi m ((w j : ℝ) : ℂ) = 0)
    (hexhaust : ∀ z : ℂ, Phi m z = 0 → ∃ j, ((w j : ℝ) : ℂ) = z)
    (hsimple : ∀ j, deriv (Phi m) ((w j : ℝ) : ℂ) ≠ 0) (z : ℂ) :
    entireQuot (Phi m) (Shields.canonicalProduct fun j => ((w j : ℝ) : ℂ)) z = Phi m 0 := by
  have hsum : Summable fun j => (w j)⁻¹ := summable_inv_of_growth hpos hc hm hgrow
  have hsumc : Summable fun j => ‖((w j : ℝ) : ℂ)‖⁻¹ := by
    refine hsum.congr fun j => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hpos j)]
  have hne : ∀ j, ((w j : ℝ) : ℂ) ≠ 0 := fun j => Complex.ofReal_ne_zero.mpr (hpos j).ne'
  have hinj : Function.Injective fun j => ((w j : ℝ) : ℂ) := fun i j hij =>
    hmono.injective (Complex.ofReal_injective hij)
  set P : ℂ → ℂ := Shields.canonicalProduct (fun j => ((w j : ℝ) : ℂ)) with hP
  have hgdiff : Differentiable ℂ (entireQuot (Phi m) P) :=
    differentiable_entireQuot_Phi (by omega) hpos hmono hsumc hzero
  -- the quotient has no zeros
  have hg0 : ∀ v : ℂ, entireQuot (Phi m) P v ≠ 0 := by
    intro v
    by_cases hv : P v = 0
    · obtain ⟨j, hj⟩ := (Shields.canonicalProduct_eq_zero_iff hne hsumc v).mp hv
      rw [entireQuot_of_eq hv, hj.symm]
      exact div_ne_zero (hsimple j) (Shields.deriv_canonicalProduct_ne_zero hne hinj hsumc j)
    · rw [entireQuot_of_ne hv]
      refine div_ne_zero (fun hΦ => ?_) hv
      obtain ⟨j, hj⟩ := hexhaust v hΦ
      exact hv (Shields.canonicalProduct_eq_zero (fun j => ((w j : ℝ) : ℂ)) (hne j) hj)
  -- the growth hypothesis
  have hΛ0 : ∀ᶠ R : ℝ in atTop, 0 ≤ logMax m c w R := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    have hlogA : (0 : ℝ) ≤ Real.log (Nat.factorial (m - 1)) := by
      refine Real.log_nonneg ?_
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hrp : (0 : ℝ) ≤ R ^ ((m : ℝ)⁻¹) := Real.rpow_nonneg (by linarith) _
    have hfar : (0 : ℝ) ≤ ∑' j, farRecip w R j := by
      refine tsum_nonneg fun j => ?_
      rw [farRecip]
      split_ifs with h
      · exact le_of_lt (inv_pos.mpr (hpos j))
      · exact le_refl 0
    have hlog2R : (0 : ℝ) ≤ Real.log (2 * R) := Real.log_nonneg (by linarith)
    have hcard : (0 : ℝ) ≤ (⌈(2 * R) ^ ((m : ℝ)⁻¹) / c⌉₊ : ℝ) := Nat.cast_nonneg _
    have hprod : (0 : ℝ) ≤ 2 * R * (∑' j, farRecip w R j) := by positivity
    rw [logMax]
    nlinarith
  have hbd : ∃ᶠ R : ℝ in atTop,
      ∀ v : ℂ, ‖v‖ = R → ‖entireQuot (Phi m) P v‖ ≤ Real.exp (logMax m c w R) := by
    refine ((frequently_dist_ge_one hc hm hgrow).and_eventually
      (eventually_ge_atTop (1 : ℝ))).mono ?_
    rintro R ⟨hdist, hR1⟩ v hv
    exact norm_entireQuot_le_on_circle hm hc hpos hgrow hR1 hdist hv
  have hconst := eq_const_of_frequently_sphere_norm_le hgdiff hg0 hΛ0
    (tendsto_logMax_div hm hc hpos hgrow) hbd
  have hP0 : P 0 = 1 := by
    rw [hP, Shields.canonicalProduct]
    simp
  rw [hconst z 0, entireQuot_of_ne (by rw [hP0]; exact one_ne_zero), hP0, div_one]

/-- **`eq:Phi-product`.**  `Φ_m` is the canonical product over its zeros. -/
theorem Phi_eq_canonicalProduct {m : ℕ} (hm : 2 ≤ m) {w : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hpos : ∀ j, 0 < w j) (hmono : StrictMono w)
    (hgrow : ∀ j : ℕ, (c * (j : ℝ)) ^ m ≤ w j)
    (hzero : ∀ j, Phi m ((w j : ℝ) : ℂ) = 0)
    (hexhaust : ∀ z : ℂ, Phi m z = 0 → ∃ j, ((w j : ℝ) : ℂ) = z)
    (hsimple : ∀ j, deriv (Phi m) ((w j : ℝ) : ℂ) ≠ 0) (z : ℂ) :
    Phi m z = Shields.canonicalProduct (fun j => ((w j : ℝ) : ℂ)) z := by
  have hsum : Summable fun j => (w j)⁻¹ := summable_inv_of_growth hpos hc hm hgrow
  have hsumc : Summable fun j => ‖((w j : ℝ) : ℂ)‖⁻¹ := by
    refine hsum.congr fun j => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hpos j)]
  rw [Phi_eq_mul_canonicalProduct_of_quot_const hpos hsumc hzero
    (entireQuot_Phi_const hm hc hpos hmono hgrow hzero hexhaust hsimple) z, Phi_zero, one_mul]

/-- **`MLProductData.prod`, discharged.**  The partial products converge to `Φ_m`, which is the
form the hypothesis bundle states. -/
theorem tendsto_partialProduct_Phi {m : ℕ} (hm : 2 ≤ m) {w : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hpos : ∀ j, 0 < w j) (hmono : StrictMono w)
    (hgrow : ∀ j : ℕ, (c * (j : ℝ)) ^ m ≤ w j)
    (hzero : ∀ j, Phi m ((w j : ℝ) : ℂ) = 0)
    (hexhaust : ∀ z : ℂ, Phi m z = 0 → ∃ j, ((w j : ℝ) : ℂ) = z)
    (hsimple : ∀ j, deriv (Phi m) ((w j : ℝ) : ℂ) ≠ 0) (lam : ℂ) :
    Tendsto (fun N => ∏ i ∈ Finset.range N, (1 - lam / ((w i : ℝ) : ℂ)))
      atTop (𝓝 (Phi m lam)) := by
  have hsum : Summable fun j => (w j)⁻¹ := summable_inv_of_growth hpos hc hm hgrow
  have hsumc : Summable fun j => ‖((w j : ℝ) : ℂ)‖⁻¹ := by
    refine hsum.congr fun j => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hpos j)]
  rw [Phi_eq_canonicalProduct hm hc hpos hmono hgrow hzero hexhaust hsimple lam]
  exact (Shields.multipliable_canonical hsumc lam).hasProd.tendsto_prod_nat

end NewtonBoundary
