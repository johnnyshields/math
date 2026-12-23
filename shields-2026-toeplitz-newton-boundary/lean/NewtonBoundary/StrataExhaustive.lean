/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Shields
-/
import NewtonBoundary.StrataAssembly
import NewtonBoundary.NewtonFace
import NewtonBoundary.ScalingLimit

/-!
# `cor:Newton-strata`: the closing sentence

Formalizes `shields-2026-toeplitz-newton-boundary.tex`, §3 (`subsec:Newton-strata`), the sentence
that closes `cor:Newton-strata` — "every fixed-power principal local profile within the …
regime of Theorem `thm:Newton-face` has the contour form `𝒥_k(H,P)`, with `(H,P)` the adapted
pair" — which is `prop:app-Newton-completeness`.

`Strata` proves the three named rows.  `Completeness` and `AdaptedOrders` prove the coefficient
argument and the order bookkeeping, and `StrataAssembly` composes the finite part with the tail.
What was left was the *existence* of the order strata.  That is **not** part of
`hyp:appNF-packet`, whose four clauses are about the packet's zeros and the holomorphy of `F` off
`V`; it is the paper's own sentence "such strata exist and cover the parameter domain" in the
discussion of `eq:appNF-adapted-orders`, now `lem:appNF-order-strata`.  Along a monomial scaling
`MonomialStratum.toAdaptedStratum` **builds** the bundle below rather than assuming it, so the
orders and their leading values are computed; what stays assumed there is the coefficient-scale
inequality and the `x`-variable Cauchy data.  `AdaptedStratum` is that content and nothing else —
the orders, their limits, the coefficient-scale inequality `j + ρ_j ≥ r`, and Cauchy's estimate on
the analytic numerator.  Everything after it is proved here:

* `AdaptedStratum.eventually_norm_Wn_sub_le`, `…_norm_Bn_sub_le` — `eq:appNF-adapted-limits`
  **uniformly on `‖z‖ ≤ M`**.  `StrataAssembly.tendsto_scaled_series` fixes `z` before taking the
  limit; the bounding sequence it squeezes against does not depend on `z`, so the uniform form
  costs only stating it, and it is the form the contour needs.
* `AdaptedStratum.eventually_ratio_le` — **the two limits divide**.  This is the paper's
  "dividing the two limits of `eq:appNF-adapted-limits` gives `F(τ(1-z/n)) = n^{r-ν♯}
  (H♯/P♯ + o_K(1))` uniformly on `Γ`".  The lower bound on `‖P♯‖` over the circle is compactness,
  not a hypothesis, and the error stays additive, so the estimate survives at zeros of `H♯`.
* `AdaptedStratum.norm_sub_adapted_le` — the composition step: an expansion of the integrand
  against the *moving* ratio plus the ratio's own convergence gives the expansion against the
  adapted profile, in the exact shape `prop:app-Newton-expansion` consumes.  The two errors add
  and the exponential factor multiplies the second.
* `AdaptedStratum.contour_form` — **the closing sentence**: with that supplying
  `eq:appNF-F-expand` for the *adapted* pair, `ScalingLimit.appNF_exterior_asymptotic` gives the
  rank-`k` determinant as `σ_kτ^{-kn}n^{k(r-ν-k)}𝒥_k(H♯,P♯)` up to an additive error.

The normalization is written `n^ν b_j/n^j` rather than `n^{ν-j}b_j` throughout, for the reason
`StrataAssembly` records: the sum runs past `ν`, where natural subtraction is wrong.

Sorry-free.
-/

open Filter Topology Metric Finset

namespace NewtonBoundary

/-! ## The stratification data -/

/-- The order-stratum content that `cor:Newton-strata` rests on — the paper's "such strata exist
and cover the parameter domain", not a clause of `hyp:appNF-packet`:
that the coefficients of the family carry orders along the path, with the coefficient-scale
inequality, and that the analytic numerator obeys Cauchy's estimate.  Nothing here is proved in
this development; everything else in the closing sentence is derived from it. -/
structure AdaptedStratum where
  /-- The packet degree `r = \deg P_λ`. -/
  r : ℕ
  /-- The numerator normalization `ν♯` of `eq:appNF-adapted-H`. -/
  nu : ℕ
  /-- A truncation past `ν♯`, where the tail estimate `O(n^{ν-J-1})` is small. -/
  J : ℕ
  hJ : nu < J + 1
  /-- The Weierstrass coefficients `c_j(\mathbf u_n)` of `eq:appNF-W`. -/
  c : ℕ → ℕ → ℂ
  /-- The Taylor coefficients `b_j(\mathbf u_n)` of `eq:appNF-B`. -/
  b : ℕ → ℕ → ℂ
  /-- The orders `ρ_j`, `σ_j` of `eq:appNF-adapted-orders`. -/
  rho : ℕ → ℝ
  sigma : ℕ → ℝ
  /-- Their leading values. -/
  gam : ℕ → ℂ
  bet : ℕ → ℂ
  ord_c : ∀ j ≤ r, HasOrder (fun n => c n j) (rho j) (gam j)
  /-- The coefficient-scale hypothesis: no denominator coefficient undershoots the packet
  degree.  `AdaptedOrders.norm_tendsto_atTop_of_lt` is why this is forced rather than assumed —
  an index below it makes the normalized family diverge. -/
  ge_c : ∀ j ≤ r, (r : ℝ) ≤ (j : ℝ) + rho j
  ord_b : ∀ j ≤ J, HasOrder (fun n => b n j) (sigma j) (bet j)
  /-- `ν♯ = \min_j(j + σ_j)` is a minimum, so this is `AdaptedOrders.nu_sharp_le`. -/
  ge_b : ∀ j ≤ J, (nu : ℝ) ≤ (j : ℝ) + sigma j
  /-- Cauchy's estimate on the analytic numerator, on a fixed smaller polydisc. -/
  Cb : ℝ
  R0 : ℝ
  Cb_nonneg : 0 ≤ Cb
  R0_pos : 0 < R0
  bound_b : ∀ n j, ‖b n j‖ ≤ Cb / R0 ^ j
  summable_b : ∀ (n : ℕ) (z : ℂ), Summable fun j : ℕ => b n j * (z / (n : ℂ)) ^ j

namespace AdaptedStratum

variable (S : AdaptedStratum)

/-- The adapted denominator face `P^♯_λ` of `eq:appNF-adapted-P`. -/
noncomputable def Ppoly : Polynomial ℂ :=
  ∑ j ∈ range (S.r + 1),
    Polynomial.C (adaptedCoeff (S.r : ℝ) S.rho S.gam j) * Polynomial.X ^ j

/-- The adapted numerator face `H^♯_λ` of `eq:appNF-adapted-H`. -/
noncomputable def Hpoly : Polynomial ℂ :=
  ∑ j ∈ range (S.J + 1),
    Polynomial.C (adaptedCoeff (S.nu : ℝ) S.sigma S.bet j) * Polynomial.X ^ j

theorem eval_Ppoly (z : ℂ) :
    S.Ppoly.eval z = ∑ j ∈ range (S.r + 1), adaptedCoeff (S.r : ℝ) S.rho S.gam j * z ^ j := by
  rw [Ppoly, Polynomial.eval_finsetSum]
  exact Finset.sum_congr rfl fun j _ => by simp

theorem eval_Hpoly (z : ℂ) :
    S.Hpoly.eval z = ∑ j ∈ range (S.J + 1), adaptedCoeff (S.nu : ℝ) S.sigma S.bet j * z ^ j := by
  rw [Hpoly, Polynomial.eval_finsetSum]
  exact Finset.sum_congr rfl fun j _ => by simp

/-- The normalized denominator `n^rW(z/n, \mathbf u_n)` of `eq:appNF-adapted-limits`. -/
noncomputable def Wn (n : ℕ) (z : ℂ) : ℂ :=
  (n : ℂ) ^ S.r * ∑ j ∈ range (S.r + 1), S.c n j * (z / (n : ℂ)) ^ j

/-- The normalized numerator `n^{ν♯}B(z/n, \mathbf u_n)` of `eq:appNF-adapted-limits`. -/
noncomputable def Bn (n : ℕ) (z : ℂ) : ℂ :=
  (n : ℂ) ^ S.nu * ∑' j : ℕ, S.b n j * (z / (n : ℂ)) ^ j

/-! ## `eq:appNF-adapted-limits`, uniformly -/

/-- The normalization `n^{ν-j}` written so that it also reads correctly above `ν`. -/
private theorem nPow_eq_div {n : ℕ} (hn : 0 < n) (ν j : ℕ) :
    nPow n ((ν : ℝ) - (j : ℝ)) = (n : ℂ) ^ ν / (n : ℂ) ^ j := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hreal : ((n : ℝ) ^ ((ν : ℝ) - (j : ℝ)) : ℝ) = (n : ℝ) ^ ν / (n : ℝ) ^ j := by
    rw [Real.rpow_sub hnR, Real.rpow_natCast, Real.rpow_natCast]
  rw [nPow, hreal]
  push_cast
  ring

/-- **The denominator limit, uniformly on `‖z‖ ≤ M`.** -/
theorem eventually_norm_Wn_sub_le {M ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ z : ℂ, ‖z‖ ≤ M → ‖S.Wn n z - S.Ppoly.eval z‖ ≤ ε := by
  have hlim := tendsto_adapted_limit (ν := S.r) (M := M) (c := S.c) (ρ := S.rho) (γ := S.gam)
    S.ord_c S.ge_c
  filter_upwards [hlim.eventually (eventually_le_nhds hε), eventually_gt_atTop 0]
    with n hn hpos z hz
  rw [eval_Ppoly]
  exact (norm_scaled_poly_sub_le hz hpos).trans hn

/-- The finite-plus-tail bound of `StrataAssembly.tendsto_scaled_series`, before the squeeze:
the bounding sequence does not depend on `z`. -/
theorem norm_scaled_series_sub_le {b β : ℕ → ℂ} {M R₀ C : ℝ} {ν J n : ℕ} {z : ℂ}
    (hC : 0 ≤ C) (hR₀ : 0 < R₀) (hM : 0 ≤ M) (hb : ∀ j, ‖b j‖ ≤ C / R₀ ^ j)
    (hsum : Summable fun j : ℕ => b j * (z / (n : ℂ)) ^ j)
    (hn : 0 < n) (hn2 : 2 * M ≤ (n : ℝ) * R₀) (hz : ‖z‖ ≤ M) :
    ‖(n : ℂ) ^ ν * ∑' j : ℕ, b j * (z / (n : ℂ)) ^ j
        - ∑ j ∈ range (J + 1), β j * z ^ j‖
      ≤ (∑ j ∈ range (J + 1), ‖(n : ℂ) ^ ν * b j / (n : ℂ) ^ j - β j‖ * M ^ j)
          + (n : ℝ) ^ ν * (2 * C * (M / R₀) ^ (J + 1) * (((n : ℝ)) ^ (J + 1))⁻¹) := by
  have hsplit : ∑' j : ℕ, b j * (z / (n : ℂ)) ^ j
      = (∑ j ∈ range (J + 1), b j * (z / (n : ℂ)) ^ j)
        + ∑' j : ℕ, b (j + (J + 1)) * (z / (n : ℂ)) ^ (j + (J + 1)) :=
    (hsum.sum_add_tsum_nat_add (J + 1)).symm
  have hrw : (n : ℂ) ^ ν * ∑' j : ℕ, b j * (z / (n : ℂ)) ^ j
        - ∑ j ∈ range (J + 1), β j * z ^ j
      = (((n : ℂ) ^ ν * ∑ j ∈ range (J + 1), b j * (z / (n : ℂ)) ^ j)
          - ∑ j ∈ range (J + 1), β j * z ^ j)
        + (n : ℂ) ^ ν * ∑' j : ℕ, b (j + (J + 1)) * (z / (n : ℂ)) ^ (j + (J + 1)) := by
    rw [hsplit]; ring
  rw [hrw]
  have htail := norm_scaled_tsum_tail_le (b := b) (C := C) (R₀ := R₀) (M := M) (z := z)
    (n := n) J hC hR₀ hM hb hz hn2 hn
  have hnorm : ‖((n : ℂ)) ^ ν‖ = (n : ℝ) ^ ν := by
    rw [norm_pow, Complex.norm_natCast]
  refine (norm_add_le _ _).trans (add_le_add (norm_scaled_finite_sub_le hz hn) ?_)
  rw [norm_mul, hnorm]
  exact mul_le_mul_of_nonneg_left htail (by positivity)

/-- **The numerator limit, uniformly on `‖z‖ ≤ M`.** -/
theorem eventually_norm_Bn_sub_le {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ z : ℂ, ‖z‖ ≤ M → ‖S.Bn n z - S.Hpoly.eval z‖ ≤ ε := by
  set β : ℕ → ℂ := adaptedCoeff (S.nu : ℝ) S.sigma S.bet with hβ
  have hcoef : ∀ j ∈ range (S.J + 1),
      Tendsto (fun n : ℕ => (n : ℂ) ^ S.nu * S.b n j / (n : ℂ) ^ j) atTop (𝓝 (β j)) := by
    intro j hj
    have hjJ : j ≤ S.J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hbase := tendsto_selected_coeff (ρ := S.sigma) (γ := S.bet) (ν := (S.nu : ℝ))
      (S.ord_b j hjJ) (S.ge_b j hjJ)
    refine hbase.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [nPow_eq_div hn]
    ring
  have hfin := tendsto_scaled_finite (b := S.b) (β := β) (M := M) (ν := S.nu) (J := S.J) hcoef
  have htail := tendsto_scaled_tail_bound (C := S.Cb) (M := M) (R₀ := S.R0)
    (ν := S.nu) (J := S.J) S.hJ
  have hsum0 : Tendsto (fun n : ℕ =>
      (∑ j ∈ range (S.J + 1), ‖(n : ℂ) ^ S.nu * S.b n j / (n : ℂ) ^ j - β j‖ * M ^ j)
        + (n : ℝ) ^ S.nu
          * (2 * S.Cb * (M / S.R0) ^ (S.J + 1) * (((n : ℝ)) ^ (S.J + 1))⁻¹))
      atTop (𝓝 0) := by simpa using hfin.add htail
  have hbig : Tendsto (fun n : ℕ => (n : ℝ) * S.R0) atTop atTop :=
    Filter.Tendsto.atTop_mul_const S.R0_pos tendsto_natCast_atTop_atTop
  filter_upwards [hsum0.eventually (eventually_le_nhds hε), eventually_gt_atTop 0,
    hbig.eventually_ge_atTop (2 * M)] with n hn hpos hn2 z hz
  rw [eval_Hpoly, Bn]
  refine le_trans ?_ hn
  exact norm_scaled_series_sub_le (β := β) S.Cb_nonneg S.R0_pos hM (S.bound_b n)
    (S.summable_b n z) hpos hn2 hz

/-! ## The two limits divide -/

/-- A positive lower bound for a zero-free continuous function on a circle, and an upper bound
for a continuous one: both by compactness, neither a hypothesis. -/
private theorem exists_bounds_on_sphere {R₀ : ℝ} (hR₀ : 0 < R₀) (f g : ℂ → ℂ)
    (hf : Continuous f) (hg : Continuous g) (hne : ∀ z ∈ sphere (0 : ℂ) R₀, f z ≠ 0) :
    ∃ c MH : ℝ, 0 < c ∧ 0 ≤ MH ∧ (∀ z ∈ sphere (0 : ℂ) R₀, c ≤ ‖f z‖) ∧
      (∀ z ∈ sphere (0 : ℂ) R₀, ‖g z‖ ≤ MH) := by
  have hcpt : IsCompact (sphere (0 : ℂ) R₀) := isCompact_sphere _ _
  have hne' : (sphere (0 : ℂ) R₀).Nonempty := by
    refine ⟨((R₀ : ℝ) : ℂ), ?_⟩
    rw [mem_sphere, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR₀]
  obtain ⟨z₀, hz₀, hmin⟩ := hcpt.exists_isMinOn hne' hf.norm.continuousOn
  obtain ⟨z₁, hz₁, hmax⟩ := hcpt.exists_isMaxOn hne' hg.norm.continuousOn
  refine ⟨‖f z₀‖, ‖g z₁‖, norm_pos_iff.mpr (hne z₀ hz₀), norm_nonneg _,
    fun z hz => hmin hz, fun z hz => hmax hz⟩

/-- **`eq:appNF-F-expand` for the adapted pair.**  Dividing the two limits of
`eq:appNF-adapted-limits` gives the local profile uniformly on a circle where `P^♯` does not
vanish.  The lower bound on `‖P^♯‖` is compactness; the error is additive, so the estimate
survives at zeros of `H^♯`. -/
theorem eventually_ratio_le {R₀ ε : ℝ} (hR₀ : 0 < R₀) (hε : 0 < ε)
    (hne : ∀ z ∈ sphere (0 : ℂ) R₀, S.Ppoly.eval z ≠ 0) :
    ∀ᶠ n : ℕ in atTop, ∀ z ∈ sphere (0 : ℂ) R₀,
      ‖S.Bn n z / S.Wn n z - S.Hpoly.eval z / S.Ppoly.eval z‖ ≤ ε := by
  obtain ⟨c, MH, hc, hMH, hlow, hhigh⟩ :=
    exists_bounds_on_sphere hR₀ (fun z => S.Ppoly.eval z) (fun z => S.Hpoly.eval z)
      S.Ppoly.continuous_aeval S.Hpoly.continuous_aeval hne
  set η : ℝ := min (c / 2) (ε * c ^ 2 / (2 * (c + MH))) with hη
  have hden : 0 < 2 * (c + MH) := by linarith
  have hηpos : 0 < η := by
    refine lt_min (by linarith) ?_
    positivity
  have hηc : η ≤ c / 2 := min_le_left _ _
  have hηε : η ≤ ε * c ^ 2 / (2 * (c + MH)) := min_le_right _ _
  filter_upwards [S.eventually_norm_Wn_sub_le (M := R₀) hηpos,
    S.eventually_norm_Bn_sub_le (M := R₀) hR₀.le hηpos] with n hW hB z hz
  have hzn : ‖z‖ ≤ R₀ := by
    rw [mem_sphere, dist_zero_right] at hz
    exact hz.le
  have hkey := norm_div_sub_div_le (hW z hzn) (hB z hzn) hc (hlow z hz) hηc
  refine hkey.trans ?_
  have hmono : 2 * (c + ‖S.Hpoly.eval z‖) / c ^ 2 ≤ 2 * (c + MH) / c ^ 2 := by
    gcongr
    exact hhigh z hz
  calc 2 * (c + ‖S.Hpoly.eval z‖) / c ^ 2 * η ≤ 2 * (c + MH) / c ^ 2 * η :=
        mul_le_mul_of_nonneg_right hmono hηpos.le
    _ ≤ 2 * (c + MH) / c ^ 2 * (ε * c ^ 2 / (2 * (c + MH))) := by
        exact mul_le_mul_of_nonneg_left hηε (by positivity)
    _ = ε := by field_simp

/-! ## The contour form -/

/-- The composition step: an expansion of the integrand against the *moving* ratio, plus the
ratio's own convergence to the adapted profile, gives the expansion against the adapted profile.
The two errors add, and the exponential factor multiplies the second. -/
theorem norm_sub_adapted_le {G ratio HP : ℂ → ℂ} {τ nn W : ℂ} {R₀ ε₁ ε₂ Bexp : ℝ}
    (hsplit : ∀ z ∈ sphere (0 : ℂ) R₀,
      ‖G (τ * (1 - z / nn)) - W * (Complex.exp z * ratio z)‖ ≤ ε₁)
    (hrat : ∀ z ∈ sphere (0 : ℂ) R₀, ‖ratio z - HP z‖ ≤ ε₂)
    (hb : ∀ z ∈ sphere (0 : ℂ) R₀, ‖W * Complex.exp z‖ ≤ Bexp) :
    ∀ z ∈ sphere (0 : ℂ) R₀,
      ‖G (τ * (1 - z / nn)) - W * (Complex.exp z * HP z)‖ ≤ ε₁ + Bexp * ε₂ := by
  intro z hz
  have hrw : G (τ * (1 - z / nn)) - W * (Complex.exp z * HP z)
      = (G (τ * (1 - z / nn)) - W * (Complex.exp z * ratio z))
        + (W * Complex.exp z) * (ratio z - HP z) := by ring
  rw [hrw]
  refine (norm_add_le _ _).trans (add_le_add (hsplit z hz) ?_)
  rw [norm_mul]
  have h0 : (0 : ℝ) ≤ Bexp := le_trans (norm_nonneg _) (hb z hz)
  exact mul_le_mul (hb z hz) (hrat z hz) (norm_nonneg _) h0

/-- **`cor:Newton-strata`, the closing sentence.**  The stratum supplies the one input of
`prop:app-Newton-expansion` that was not already a theorem — the uniform expansion
`eq:appNF-F-expand` of the local ratio against the **adapted** pair — and
`ScalingLimit.appNF_exterior_asymptotic` then gives the rank-`k` determinant the contour form
`𝒥_k(H^♯,P^♯)`, with every constant explicit and the error additive throughout.

The per-`n` data of the expansion is quantified inside the filter: for all large `n`, whatever
integrand, splitting and remainder the packet produces at that `n`, the determinant is that
profile up to the stated error. -/
theorem contour_form {k : ℕ} {R₀ : ℝ} (hR₀ : 0 < R₀) {τ : ℂ} (hτ : τ ≠ 0)
    (nexp : ℕ) (d : ℤ) {ε₁ ε₂ : ℝ} (hε₂ : 0 < ε₂)
    (hne : ∀ z ∈ sphere (0 : ℂ) R₀, S.Ppoly.eval z ≠ 0)
    (hroots : RootsInside S.Ppoly R₀) (hε₁ : 0 ≤ ε₁) :
    ∀ᶠ n : ℕ in atTop, ∀ (G _ratio : ℂ → ℂ) (Dn Rem : ℂ) (B N Bexp : ℝ),
      0 ≤ B → 0 ≤ Bexp →
      Dn = (-1 : ℂ) ^ k * localSum k τ (n : ℂ) R₀ G + Rem →
      ‖Rem‖ ≤ N →
      ContinuousOn (fun z : ℂ => G (τ * (1 - z / (n : ℂ)))) (sphere (0 : ℂ) R₀) →
      (∀ z ∈ sphere (0 : ℂ) R₀,
        ‖τ ^ (-(nexp : ℤ) - (k : ℤ)) * (n : ℂ) ^ d
          * (Complex.exp z * S.Hpoly.eval z / S.Ppoly.eval z)‖ ≤ B) →
      (∀ z ∈ sphere (0 : ℂ) R₀,
        ‖G (τ * (1 - z / (n : ℂ)))
          - τ ^ (-(nexp : ℤ) - (k : ℤ)) * (n : ℂ) ^ d
            * (Complex.exp z * (S.Bn n z / S.Wn n z))‖ ≤ ε₁) →
      (∀ z ∈ sphere (0 : ℂ) R₀,
        ‖τ ^ (-(nexp : ℤ) - (k : ℤ)) * (n : ℂ) ^ d * Complex.exp z‖ ≤ Bexp) →
      ‖Dn - τ ^ (-((k : ℤ) * nexp)) * (n : ℂ) ^ ((k : ℤ) * d - (k : ℤ) * (k : ℤ))
            * ((Nat.factorial k : ℂ) * (2 * Real.pi * Complex.I) ^ k * Jk S.Hpoly S.Ppoly k R₀)‖
        ≤ ‖(-(τ / (n : ℂ))) ^ k * (τ / (n : ℂ)) ^ (k * (k - 1))‖
            * (((2 * Real.pi) ^ k * |R₀| ^ k)
                * ((2 * R₀) ^ (k * (k - 1))
                    * ((k : ℝ) * (B + (ε₁ + Bexp * ε₂)) ^ (k - 1) * (ε₁ + Bexp * ε₂)))) + N := by
  filter_upwards [S.eventually_ratio_le hR₀ hε₂ hne, eventually_gt_atTop 0]
    with n hratio hnpos G ratio Dn Rem B N Bexp hB hBexp hsplit hRem hcont hbound hexp hexpb
  have hnn : ((n : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr hnpos.ne'
  set W : ℂ := τ ^ (-(nexp : ℤ) - (k : ℤ)) * (n : ℂ) ^ d with hW
  have hdiff : ∀ z ∈ sphere (0 : ℂ) R₀,
      ‖G (τ * (1 - z / (n : ℂ)))
        - W * (Complex.exp z * (S.Hpoly.eval z / S.Ppoly.eval z))‖ ≤ ε₁ + Bexp * ε₂ :=
    norm_sub_adapted_le (ratio := fun z => S.Bn n z / S.Wn n z)
      (HP := fun z => S.Hpoly.eval z / S.Ppoly.eval z) hexp hratio hexpb
  have hdiff' : ∀ z ∈ sphere (0 : ℂ) R₀,
      ‖G (τ * (1 - z / (n : ℂ)))
        - W * (Complex.exp z * S.Hpoly.eval z / S.Ppoly.eval z)‖ ≤ ε₁ + Bexp * ε₂ := by
    intro z hz
    have h := hdiff z hz
    rwa [mul_div_assoc]
  have hεsum : 0 ≤ ε₁ + Bexp * ε₂ := by positivity
  exact appNF_exterior_asymptotic hR₀ hτ hnn nexp d hroots hB hεsum hsplit hRem hcont
    hbound hdiff'

end AdaptedStratum

end NewtonBoundary
