import NewtonBoundary.AndreiefRep
import NewtonBoundary.NewtonFace
import NewtonBoundary.Profile

/-!
# Contour estimates for the Newton-face expansion

Supports `shields-2026-toeplitz-newton-boundary.tex`, appendix A «Finite Newton-face
classification» (`app:Newton-proof`), `lem:appNF-outer` (`eq:appNF-outer-bound`),
`prop:app-Newton-expansion` and `rem:appNF-additive`.

Four independent estimates, each a step of that appendix:

* the contour bound, circumference times a supremum, is Mathlib's
  `circleIntegral.norm_integral_le_of_norm_le_const`, applied in the
  shape the outer estimate consumes.
* `norm_outer_integral_le`, `zpow_neg_eq_mul_geometric`, `exists_pow_mul_pow_le_pow`,
  `exists_outer_bound` — `eq:appNF-outer-bound`.  A variable on the outer circle
  `|t| = R` contributes `R^{-n-k}` up to an `n`-independent factor; against the local
  scale `|τ|^{-n}` with `0 < τ < R` that is a gain of `q^n`, `q = τ/R ∈ (0,1)`; and a
  fixed power `n^A` is absorbed into a `q' ∈ (q, 1)` for large `n`.
* `norm_one_sub_div_zpow_sub_exp_le`, `exists_exp_substitution_bound` — the substitution
  `t_a = τ(1 - z_a/n)` of `prop:app-Newton-expansion`, with the `O_K(n^{-1})` explicit:
  for `‖z‖ ≤ M` and `n ≥ 4M + 3M² + 1`,
  `‖(1 - z/n)^{-n} - e^z‖ ≤ e^M M² / n`.  Mathlib has the limit `(1 + z/n)^n → e^z`
  (`Complex.tendsto_pow_exp_of_isLittleO_sub_add_div` and its neighbors in
  `Analysis/SpecialFunctions/Complex/LogBounds.lean`) but no explicit error term, and that
  limit is pointwise in `z` where the substitution needs it uniform over `‖z‖ ≤ M`.  Its
  algebraic companions are
  `vandermondeProd_affine` and `vandermondeProd_local_sq` — the Vandermonde scaling
  `Δ(t)² = (τ/n)^{k(k-1)} Δ(z)²`, whose sign cancels in the square and is pinned at
  `k = 2, 3` by `vandermondeProd_local_two` and `vandermondeProd_local_three` — together
  with the two displayed exponent identities `zpow_tau_bookkeeping` and
  `zpow_n_bookkeeping`.
* `norm_prod_sub_prod_le` — `rem:appNF-additive`.  An additive error survives a `k`-fold
  product: `‖∏ a_i - ∏ b_i‖ ≤ k (B + ε)^{k-1} ε` when `‖a_i - b_i‖ ≤ ε` and `‖b_i‖ ≤ B`.
  The estimate is additive in `ε` and never divides by `∏ b_i`, which is what keeps it
  valid at zeros of `𝒥_k`.
* `prod_sub_eq_sum_powerset`, `norm_prod_outer_local_le`, `norm_sum_powerset_sub_empty_le`,
  `norm_vandermondeProd_le` — the `2^k` bookkeeping of `lem:appNF-outer`.  Deforming each of
  the `k` contours and multiplying out gives a sum over the subsets `S` of outer variables,
  with the sign `(-1)^{k-|S|}` of the local factors it selects; a term with `|S|` outer
  variables gains one factor `q^n` per outer variable, `‖·‖ ≤ Y^k q^{n|S|}` when the outer
  factor is smaller than the local one by `q^n`; and the `2^k - 1` nonlocal terms collapse
  to `(2^k - 1)Bq^n`, so everything but the all-local term is exponentially smaller.  The
  Vandermonde factors mixing outer and local variables are bounded by `(2R)^{k(k-1)/2}` on
  any polycontour of radius at most `R`, the exponent being Gauss' count of the factors;
  that uniform bound is what the lemma asks of them and all it asks.
* `vandermondeSq_prod_eq_sum`, `circleIntegralPow_vandermondeSq_prod`,
  `circleIntegralPow_vandermondeSq_prod_split`, `Dnk_split` — the same bookkeeping carried to
  the integral itself.  The Andréief integrand `Δ(t)²∏f(t_a)` separates into a finite sum of
  products of one-variable functions, so the `k`-fold integral is a finite sum of products of
  one-variable contour integrals; the deformation then enters one variable at a time, and
  `Dnk_split` is `lem:appNF-outer` for `𝒟_{n,k}` itself, with the `2^k` terms indexed by the
  set of outer variables and the sign of the local ones.

**Scope.** These are the estimates, not `prop:app-Newton-expansion`.  The proposition
needs three further inputs, none of them here.  The packet geometry of
`hyp:appNF-packet` is assumed rather than derived: the uniform bound for
`F(t, u_n)` on `|t| = R` enters as the hypothesis `∀ t ∈ sphere 0 R, ‖F t‖ ≤ M`, and the
statement that `V` contains exactly the `r` zeros of the packet is not formalized.  The
deformation `∫_{Γ₀} = ∫_{|t|=R} - ∫_{C_n}` is the residue theorem applied to a family
whose poles lie between the two contours, and is not formalized.  The Rouché step of
`lem:appNF-localization` — that `C_n` encloses exactly `r` zeros of
`𝒬(·, u_n)`, uniformly for `λ` in a compact set — needs an analytic family and is not
formalized; its division half is `NewtonFace.ratio_expansion`.

The `2^k` bookkeeping is proved **for the actual integral**, not only for abstract terms:
the Andréief integrand separates, so the `k`-fold integral is a finite sum of products of
one-variable contour integrals, and the deformation enters one variable at a time.  No
integral over a *mixed* polycontour is ever formed, which is why the single radius carried
by `circleIntegralPow` is not a limitation.  What is assumed rather than derived is the
one-variable deformation itself, which enters `circleIntegralPow_vandermondeSq_prod_split`
and `Dnk_split` as the hypothesis `∮_{Γ₀} z^m f = A m - B m`.

Sorry-free.
-/

namespace NewtonBoundary

open Complex Filter Finset Metric

/-! ### T1.  The contour bound -/

/-! ### T2.  `lem:appNF-outer`, the outer-contour estimate -/

/-- On the circle `|t| = R` the integration weight `t^m` has constant norm `R^m`. -/
theorem norm_zpow_of_mem_sphere {R : ℝ} {t : ℂ} (ht : t ∈ sphere (0 : ℂ) R) (m : ℤ) :
    ‖t ^ m‖ = R ^ m := by
  rw [mem_sphere_iff_norm, sub_zero] at ht
  rw [norm_zpow, ht]

/-- `eq:appNF-outer-bound`, one outer variable.  With `F` bounded by `M` on `|t| = R`,
the contour integral of `F(t) t^{-n-k}` is at most `2πR · M · R^{-n-k}`: an outer
variable contributes `R^{-n}` up to a factor independent of `n`. -/
theorem norm_outer_integral_le {F : ℂ → ℂ} {R M : ℝ} (hR : 0 < R) (n k : ℕ)
    (hF : ∀ t ∈ sphere (0 : ℂ) R, ‖F t‖ ≤ M) :
    ‖∮ t in C((0 : ℂ), R), F t * t ^ (-(n : ℤ) - k)‖
      ≤ 2 * Real.pi * R * (M * R ^ (-(n : ℤ) - k)) := by
  refine circleIntegral.norm_integral_le_of_norm_le_const hR.le fun t ht => ?_
  rw [norm_mul, norm_zpow_of_mem_sphere ht]
  exact mul_le_mul_of_nonneg_right (hF t ht) (zpow_nonneg hR.le _)

/-- The comparison that makes the outer estimate a statement about `q^n`: measured
against the local scale `|τ|^{-n}`, the outer decay `R^{-n}` carries the geometric factor
`q^n` with `q = τ/R`. -/
theorem zpow_neg_eq_mul_geometric {τ R : ℝ} (hτ : 0 < τ) (hR : 0 < R) (n : ℕ) :
    (R : ℝ) ^ (-(n : ℤ)) = τ ^ (-(n : ℤ)) * (τ / R) ^ n := by
  have hτ0 : τ ≠ 0 := hτ.ne'
  have hR0 : R ≠ 0 := hR.ne'
  rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, div_pow]
  field_simp

/-- The ratio `q = τ/R` of `lem:appNF-outer` lies in `(0, 1)` exactly when the local
scale is strictly inside the outer circle. -/
theorem div_mem_Ioo_one {τ R : ℝ} (hτ : 0 < τ) (hτR : τ < R) : τ / R ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨div_pos hτ (hτ.trans hτR), (div_lt_one (hτ.trans hτR)).2 hτR⟩

/-- Polynomial factors decay against any geometric ratio below one. -/
theorem tendsto_pow_mul_geometric_atTop_zero {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (A : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ A * q ^ n) atTop (nhds 0) :=
  tendsto_pow_const_mul_const_pow_of_abs_lt_one A (by rwa [abs_of_nonneg hq0])

/-- The absorption step of `lem:appNF-outer`: "absorb the polynomial factor into `q^n`
for large `n`".  For `q ∈ (0, 1)` and any fixed exponent `A` there is a `q'` still
strictly below `1` with `n^A q^n ≤ q'^n` for all large `n`; the witness is the midpoint
`(q + 1)/2`. -/
theorem exists_pow_mul_pow_le_pow {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (A : ℕ) :
    ∃ q' ∈ Set.Ioo q 1, ∃ N : ℕ, ∀ n ≥ N, (n : ℝ) ^ A * q ^ n ≤ q' ^ n := by
  refine ⟨(q + 1) / 2, ⟨by linarith, by linarith⟩, ?_⟩
  have hq'0 : (0 : ℝ) < (q + 1) / 2 := by linarith
  have hlt : (0 : ℝ) ≤ q / ((q + 1) / 2) := by positivity
  have hlt1 : q / ((q + 1) / 2) < 1 := (div_lt_one hq'0).2 (by linarith)
  have htend := tendsto_pow_mul_geometric_atTop_zero hlt hlt1 A
  have hev : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ A * (q / ((q + 1) / 2)) ^ n ≤ 1 :=
    (htend.eventually_lt_const zero_lt_one).mono fun n hn => hn.le
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  refine ⟨N, fun n hn => ?_⟩
  have hq'n : (0 : ℝ) < ((q + 1) / 2) ^ n := pow_pos hq'0 n
  have hsplit : (n : ℝ) ^ A * q ^ n
      = ((n : ℝ) ^ A * (q / ((q + 1) / 2)) ^ n) * ((q + 1) / 2) ^ n := by
    rw [div_pow]
    field_simp
  calc (n : ℝ) ^ A * q ^ n
      = ((n : ℝ) ^ A * (q / ((q + 1) / 2)) ^ n) * ((q + 1) / 2) ^ n := hsplit
    _ ≤ 1 * ((q + 1) / 2) ^ n := mul_le_mul_of_nonneg_right (hN n hn) hq'n.le
    _ = ((q + 1) / 2) ^ n := one_mul _

/-- `eq:appNF-outer-bound` assembled.  For `0 < τ < R`, a term carrying one variable on
the outer circle `|t| = R` and a fixed polynomial weight `n^A` is, for all large `n`,
bounded by `2πR · M · R^{-k}` times `|τ|^{-n} q^n` for a single `q ∈ (0, 1)`: it is
exponentially smaller than the local scale `|τ|^{-n}`. -/
theorem exists_outer_bound {F : ℂ → ℂ} {τ R M : ℝ} (hτ : 0 < τ) (hτR : τ < R)
    (hF : ∀ t ∈ sphere (0 : ℂ) R, ‖F t‖ ≤ M) (k A : ℕ) :
    ∃ q ∈ Set.Ioo (0 : ℝ) 1, ∃ N : ℕ, ∀ n ≥ N,
      (n : ℝ) ^ A * ‖∮ t in C((0 : ℂ), R), F t * t ^ (-(n : ℤ) - k)‖
        ≤ 2 * Real.pi * R * M * R ^ (-(k : ℤ)) * (τ ^ (-(n : ℤ)) * q ^ n) := by
  have hR : 0 < R := hτ.trans hτR
  have hM : 0 ≤ M := le_trans (norm_nonneg _) (hF R (by simp [Real.norm_eq_abs, abs_of_pos hR]))
  obtain ⟨hq0, hq1⟩ := div_mem_Ioo_one hτ hτR
  set q : ℝ := τ / R with hqdef
  obtain ⟨q', ⟨hq'lo, hq'hi⟩, N, hN⟩ := exists_pow_mul_pow_le_pow hq0 hq1 A
  refine ⟨q', ⟨hq0.trans hq'lo, hq'hi⟩, N, fun n hn => ?_⟩
  have hcoef : (0 : ℝ) ≤ 2 * Real.pi * R * M * R ^ (-(k : ℤ)) := by
    have := Real.pi_pos
    have : (0 : ℝ) ≤ R ^ (-(k : ℤ)) := zpow_nonneg hR.le _
    positivity
  have hτn : (0 : ℝ) < τ ^ (-(n : ℤ)) := zpow_pos hτ _
  have hsplit : R ^ (-(n : ℤ) - k) = R ^ (-(k : ℤ)) * R ^ (-(n : ℤ)) := by
    rw [← zpow_add₀ hR.ne']
    ring_nf
  have hstep : (n : ℝ) ^ A * ‖∮ t in C((0 : ℂ), R), F t * t ^ (-(n : ℤ) - k)‖
      ≤ (n : ℝ) ^ A * (2 * Real.pi * R * (M * R ^ (-(n : ℤ) - k))) :=
    mul_le_mul_of_nonneg_left (norm_outer_integral_le hR n k hF) (by positivity)
  refine hstep.trans ?_
  have hrw : (n : ℝ) ^ A * (2 * Real.pi * R * (M * R ^ (-(n : ℤ) - k)))
      = (2 * Real.pi * R * M * R ^ (-(k : ℤ))) * (τ ^ (-(n : ℤ)) * ((n : ℝ) ^ A * q ^ n)) := by
    rw [hsplit, hqdef, zpow_neg_eq_mul_geometric hτ hR n]
    ring
  rw [hrw]
  refine mul_le_mul_of_nonneg_left ?_ hcoef
  exact mul_le_mul_of_nonneg_left (hN n hn) hτn.le

/-! ### T3.  The substitution `t = τ(1 - z/n)` -/

/-- A negative integer power is the exponential of the scaled logarithm. -/
theorem zpow_neg_natCast_eq_exp {u : ℂ} (hu : u ≠ 0) (n : ℕ) :
    u ^ (-(n : ℤ)) = Complex.exp (-(n : ℂ) * Complex.log u) := by
  rw [neg_mul, Complex.exp_neg, Complex.exp_nat_mul, Complex.exp_log hu, zpow_neg,
    zpow_natCast]

/-- `‖log(1 + w) - w‖ ≤ (2/3)‖w‖²` on the disc `‖w‖ ≤ 1/4`, the form of the Mathlib
logarithm estimate used by the substitution below.  Mathlib states it as
`‖w‖²(1 - ‖w‖)⁻¹/2`; on a quarter-disc that coefficient is at most `2/3`, which together
with the Lipschitz constant `5/4` of `Complex.locally_lipschitz_exp` at `r = 1/4` leaves
`norm_one_sub_div_zpow_sub_exp_le` proving `5/6` of its stated constant. -/
theorem norm_log_one_add_sub_self_le_of_norm_le_quarter {w : ℂ} (hw : ‖w‖ ≤ 1 / 4) :
    ‖Complex.log (1 + w) - w‖ ≤ 2 / 3 * ‖w‖ ^ 2 := by
  have hw0 : (0 : ℝ) ≤ ‖w‖ := norm_nonneg w
  have hw1 : ‖w‖ < 1 := lt_of_le_of_lt hw (by norm_num)
  have hpos : (0 : ℝ) < 1 - ‖w‖ := by linarith
  have hvpos : (0 : ℝ) < (1 - ‖w‖)⁻¹ := inv_pos.2 hpos
  have hv : (1 - ‖w‖)⁻¹ * (1 - ‖w‖) = 1 := inv_mul_cancel₀ hpos.ne'
  have hv43 : (1 - ‖w‖)⁻¹ ≤ 4 / 3 := by
    nlinarith [mul_nonneg hvpos.le (by linarith : (0 : ℝ) ≤ 1 / 4 - ‖w‖)]
  refine (Complex.norm_log_one_add_sub_self_le hw1).trans ?_
  nlinarith [mul_nonneg (sq_nonneg ‖w‖) (by linarith : (0 : ℝ) ≤ 4 / 3 - (1 - ‖w‖)⁻¹)]

/-- `t_a^{-n-k} = τ^{-n-k} e^{z_a}(1 + O_K(n^{-1}))` of `prop:app-Newton-expansion`, in
the explicit form the `O_K` abbreviates: uniformly for `‖z‖ ≤ M`, and for every
`n ≥ 4M + 3M² + 1`,
`‖(1 - z/n)^{-n} - e^z‖ ≤ e^M M² / n`.

The constant is not optimal.  The discrepancy is `e^z(e^{z²/(2n) + O(n^{-2})} - 1)`, whose
leading term has supremum `e^M M²/(2n)` over `‖z‖ = M`, approached from above; so no
constant below `e^M M²/2` holds for all large `n`, and what is proved here is exactly
twice that. -/
theorem norm_one_sub_div_zpow_sub_exp_le {M : ℝ} {n : ℕ} {z : ℂ} (hz : ‖z‖ ≤ M)
    (hn : 4 * M + 3 * M ^ 2 + 1 ≤ (n : ℝ)) :
    ‖(1 - z / n) ^ (-(n : ℤ)) - Complex.exp z‖ ≤ Real.exp M * M ^ 2 / n := by
  have hM : 0 ≤ M := le_trans (norm_nonneg z) hz
  have hMsq : 0 ≤ M ^ 2 := sq_nonneg M
  have hn0 : (0 : ℝ) < n := by nlinarith
  have hnneC : (n : ℂ) ≠ 0 := by
    simpa using (Nat.cast_pos.1 (by exact_mod_cast hn0 : (0 : ℝ) < (n : ℝ))).ne'
  set w : ℂ := -(z / n) with hwdef
  have hwnorm : ‖w‖ = ‖z‖ / n := by
    rw [hwdef, norm_neg, norm_div, Complex.norm_natCast]
  have hwle : ‖w‖ ≤ M / n := by rw [hwnorm]; gcongr
  have hwq : ‖w‖ ≤ 1 / 4 := by
    refine hwle.trans ?_
    rw [div_le_div_iff₀ hn0 (by norm_num)]
    nlinarith
  have hu : (1 : ℂ) + w = 1 - z / n := by rw [hwdef]; ring
  have hune : (1 : ℂ) + w ≠ 0 := by
    intro h
    have h1 : (1 : ℝ) ≤ ‖(1 : ℂ) + w‖ + ‖w‖ := by
      have h2 := norm_sub_le ((1 : ℂ) + w) w
      simpa using h2
    rw [h, norm_zero] at h1
    linarith
  -- the exponent `a` and its distance to `z`
  set a : ℂ := -(n : ℂ) * Complex.log (1 + w) with hadef
  have hsub : a - z = -(n : ℂ) * (Complex.log (1 + w) - w) := by
    simp only [hadef, hwdef]
    field_simp
    ring
  have haz : ‖a - z‖ ≤ 2 / 3 * M ^ 2 / n := by
    rw [hsub, norm_mul, norm_neg, Complex.norm_natCast]
    have h1 : ‖Complex.log (1 + w) - w‖ ≤ 2 / 3 * ‖w‖ ^ 2 :=
      norm_log_one_add_sub_self_le_of_norm_le_quarter hwq
    have h2 : ‖w‖ ^ 2 ≤ (M / n) ^ 2 := by
      have := norm_nonneg w
      nlinarith
    have h3 : (n : ℝ) * ‖Complex.log (1 + w) - w‖ ≤ (n : ℝ) * (2 / 3 * (M / n) ^ 2) := by
      refine mul_le_mul_of_nonneg_left (h1.trans ?_) hn0.le
      nlinarith
    refine h3.trans (le_of_eq ?_)
    field_simp
  have haz4 : ‖a - z‖ < 1 / 4 := by
    refine lt_of_le_of_lt haz ?_
    rw [div_lt_iff₀ hn0]
    nlinarith
  -- the exponential is locally Lipschitz on that scale
  have hexp : ‖Complex.exp a - Complex.exp z‖ ≤ 5 / 4 * ‖Complex.exp z‖ * ‖a - z‖ := by
    calc ‖Complex.exp a - Complex.exp z‖ ≤ (1 + 1 / 4) * ‖Complex.exp z‖ * ‖a - z‖ :=
          Complex.locally_lipschitz_exp (by norm_num) (by norm_num) z a haz4
      _ = 5 / 4 * ‖Complex.exp z‖ * ‖a - z‖ := by norm_num
  have hnormexp : ‖Complex.exp z‖ ≤ Real.exp M := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.2 (le_trans (Complex.re_le_norm z) hz)
  have hexp0 : (0 : ℝ) < Real.exp M := Real.exp_pos M
  have hid : (1 - z / n) ^ (-(n : ℤ)) = Complex.exp a := by
    rw [← hu, hadef]
    exact zpow_neg_natCast_eq_exp hune n
  rw [hid]
  refine hexp.trans ?_
  have hchain : 5 / 4 * ‖Complex.exp z‖ * ‖a - z‖
      ≤ 5 / 4 * Real.exp M * (2 / 3 * M ^ 2 / n) := by
    have hstep : 5 / 4 * ‖Complex.exp z‖ ≤ 5 / 4 * Real.exp M := by linarith
    exact mul_le_mul hstep haz (norm_nonneg _) (by positivity)
  refine hchain.trans ?_
  have hsix : 5 / 4 * Real.exp M * (2 / 3 * M ^ 2 / n)
      = 5 / 6 * (Real.exp M * M ^ 2 / n) := by
    field_simp
    ring
  rw [hsix]
  have hnn : (0 : ℝ) ≤ Real.exp M * M ^ 2 / n := by positivity
  linarith

/-- The uniform form of `t_a^{-n-k} = τ^{-n-k} e^{z_a}(1 + O_K(n^{-1}))`: an explicit
`C` and `N`, both depending only on the compact bound `M`.  The `+ 1` in `C` is only so
that `C > 0` survives `M = 0`, where the bound of
`norm_one_sub_div_zpow_sub_exp_le` is exact and both sides vanish. -/
theorem exists_exp_substitution_bound (M : ℝ) :
    ∃ C > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ z : ℂ, ‖z‖ ≤ M →
      ‖(1 - z / n) ^ (-(n : ℤ)) - Complex.exp z‖ ≤ C / n := by
  refine ⟨Real.exp M * M ^ 2 + 1, by positivity, ⌈4 * M + 3 * M ^ 2 + 1⌉₊, ?_⟩
  intro n hn z hz
  have hM : 0 ≤ M := le_trans (norm_nonneg z) hz
  have hnR : 4 * M + 3 * M ^ 2 + 1 ≤ (n : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast hn)
  have hn0 : (0 : ℝ) < n := by nlinarith [sq_nonneg M]
  refine (norm_one_sub_div_zpow_sub_exp_le hz hnR).trans ?_
  gcongr
  linarith

/-! ### T3, algebraic companions.  The Vandermonde scaling and the exponent bookkeeping -/

/-- An affine change of variable scales the Vandermonde product by the `k(k-1)/2`-th
power of its linear coefficient, one factor for each pair `a < b`. -/
theorem vandermondeProd_affine {k : ℕ} (α β : ℂ) (z : Fin k → ℂ) :
    vandermondeProd (fun a => α + β * z a) = β ^ (k * (k - 1) / 2) * vandermondeProd z := by
  have hcard : ∑ a : Fin k, #(Finset.Ioi a) = k * (k - 1) / 2 := by
    have h1 : ∀ a : Fin k, #(Finset.Ioi a) = k - 1 - (a : ℕ) := fun a => Fin.card_Ioi a
    calc ∑ a : Fin k, #(Finset.Ioi a) = ∑ a : Fin k, (k - 1 - (a : ℕ)) :=
          Finset.sum_congr rfl fun a _ => h1 a
      _ = ∑ i ∈ Finset.range k, (k - 1 - i) := Fin.sum_univ_eq_sum_range _ k
      _ = ∑ i ∈ Finset.range k, i := Finset.sum_range_reflect (fun i => i) k
      _ = k * (k - 1) / 2 := Finset.sum_range_id k
  calc vandermondeProd (fun a => α + β * z a)
      = ∏ a : Fin k, ∏ b ∈ Finset.Ioi a, β * (z b - z a) := by
        refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun b _ => ?_
        ring
    _ = ∏ a : Fin k, β ^ #(Finset.Ioi a) * ∏ b ∈ Finset.Ioi a, (z b - z a) := by
        refine Finset.prod_congr rfl fun a _ => ?_
        rw [Finset.prod_mul_distrib, Finset.prod_const]
    _ = β ^ (∑ a : Fin k, #(Finset.Ioi a)) * vandermondeProd z := by
        rw [Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum]
        rfl
    _ = β ^ (k * (k - 1) / 2) * vandermondeProd z := by rw [hcard]

/-- The substitution `t_a = τ(1 - z_a/n)` of `prop:app-Newton-expansion` applied to the
Vandermonde product.  Each difference scales by `-τ/n`, so `Δ(t)` carries the sign
`(-1)^{k(k-1)/2}`. -/
theorem vandermondeProd_local {k : ℕ} (τ n : ℂ) (z : Fin k → ℂ) :
    vandermondeProd (fun a => τ * (1 - z a / n))
      = (-(τ / n)) ^ (k * (k - 1) / 2) * vandermondeProd z := by
  have hfun : (fun a => τ * (1 - z a / n)) = fun a => τ + (-(τ / n)) * z a := by
    funext a
    ring
  rw [hfun, vandermondeProd_affine]

/-- `Δ(t)² = (τ/n)^{k(k-1)} Δ(z)²` of `prop:app-Newton-expansion`.  The sign of
`vandermondeProd_local` cancels because `k(k-1)` is even. -/
theorem vandermondeProd_local_sq {k : ℕ} (τ n : ℂ) (z : Fin k → ℂ) :
    vandermondeProd (fun a => τ * (1 - z a / n)) ^ 2
      = (τ / n) ^ (k * (k - 1)) * vandermondeProd z ^ 2 := by
  obtain ⟨m, hm⟩ : Even (k * (k - 1)) := Nat.even_mul_pred_self k
  have hpair : k * (k - 1) / 2 * 2 = k * (k - 1) := by omega
  have heven : Even (k * (k - 1) / 2 * 2) := ⟨k * (k - 1) / 2, by ring⟩
  rw [vandermondeProd_local, mul_pow, ← pow_mul, heven.neg_pow, hpair]

/-- The `k = 2` instance of `vandermondeProd_local`, computed from the definition of
`vandermondeProd`: one pair, one factor of `-τ/n`. -/
theorem vandermondeProd_local_two (τ n : ℂ) (z : Fin 2 → ℂ) :
    vandermondeProd (fun a => τ * (1 - z a / n)) = (-(τ / n)) ^ 1 * vandermondeProd z := by
  have h0 : Finset.Ioi (0 : Fin 2) = {1} := by decide
  have h1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
  simp only [vandermondeProd, Fin.prod_univ_two, h0, h1, Finset.prod_singleton,
    Finset.prod_empty, pow_one]
  ring

/-- The `k = 3` instance of `vandermondeProd_local`, computed from the definition of
`vandermondeProd`: three pairs, three factors of `-τ/n`, so the sign is `(-1)^3 = -1`. -/
theorem vandermondeProd_local_three (τ n : ℂ) (z : Fin 3 → ℂ) :
    vandermondeProd (fun a => τ * (1 - z a / n)) = (-(τ / n)) ^ 3 * vandermondeProd z := by
  have h0 : Finset.Ioi (0 : Fin 3) = {1, 2} := by decide
  have h1 : Finset.Ioi (1 : Fin 3) = {2} := by decide
  have h2 : Finset.Ioi (2 : Fin 3) = ∅ := by decide
  have hne : (1 : Fin 3) ≠ 2 := by decide
  simp only [vandermondeProd, Fin.prod_univ_three, h0, h1, h2, Finset.prod_pair hne,
    Finset.prod_singleton, Finset.prod_empty]
  ring

/-- The displayed power of `τ` in `prop:app-Newton-expansion`:
`τ^{k(k-1)} · τ^{-k(n+k)} · τ^k = τ^{-kn}`. -/
theorem zpow_tau_bookkeeping {τ : ℂ} (hτ : τ ≠ 0) (k n : ℤ) :
    τ ^ (k * (k - 1)) * τ ^ (-(k * (n + k))) * τ ^ k = τ ^ (-(k * n)) := by
  rw [← zpow_add₀ hτ, ← zpow_add₀ hτ]
  ring_nf

/-- The displayed power of `n` in `prop:app-Newton-expansion`:
`n^{-k(k-1)} · n^{-k} · n^{k(r-ν)} = n^{k(r-ν-k)}`. -/
theorem zpow_n_bookkeeping {x : ℝ} (hx : x ≠ 0) (k r ν : ℤ) :
    x ^ (-(k * (k - 1))) * x ^ (-k) * x ^ (k * (r - ν)) = x ^ (k * (r - ν - k)) := by
  rw [← zpow_add₀ hx, ← zpow_add₀ hx]
  ring_nf

/-! ### T4.  `rem:appNF-additive`, additive error propagation -/

/-- `k · x^{k-1} · x = k · x^k`, valid at `k = 0` as well because the leading factor
vanishes there. -/
theorem natCast_mul_pow_pred_mul (x : ℝ) (k : ℕ) :
    (k : ℝ) * x ^ (k - 1) * x = k * x ^ k := by
  cases k with
  | zero => simp
  | succ m => rw [Nat.succ_sub_one, pow_succ]; ring

/-- `rem:appNF-additive`: multiplication preserves an additive error.  If each `a_i`
approximates `b_i` to within `ε` and each `‖b_i‖` is at most `B`, then the `k`-fold
products differ by at most `k (B + ε)^{k-1} ε`.  The bound never divides by `∏ b_i`,
which is why the estimate of `prop:app-Newton-expansion` survives at zeros of `𝒥_k`,
where a multiplicative one fails. -/
theorem norm_prod_sub_prod_le {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 ≤ ε) (k : ℕ) :
    ∀ a b : Fin k → ℂ, (∀ i, ‖a i - b i‖ ≤ ε) → (∀ i, ‖b i‖ ≤ B) →
      ‖∏ i, a i - ∏ i, b i‖ ≤ k * (B + ε) ^ (k - 1) * ε := by
  have hBe : (0 : ℝ) ≤ B + ε := by linarith
  induction k with
  | zero => intro a b _ _; simp
  | succ k ih =>
    intro a b hab hb
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    set A : ℂ := ∏ i : Fin k, a i.castSucc with hA
    set P : ℂ := ∏ i : Fin k, b i.castSucc with hP
    have hIH : ‖A - P‖ ≤ k * (B + ε) ^ (k - 1) * ε :=
      ih (fun i => a i.castSucc) (fun i => b i.castSucc) (fun i => hab _) (fun i => hb _)
    have halast : ‖a (Fin.last k)‖ ≤ B + ε := by
      calc ‖a (Fin.last k)‖
          = ‖b (Fin.last k) + (a (Fin.last k) - b (Fin.last k))‖ := by ring_nf
        _ ≤ ‖b (Fin.last k)‖ + ‖a (Fin.last k) - b (Fin.last k)‖ := norm_add_le _ _
        _ ≤ B + ε := add_le_add (hb _) (hab _)
    have hPnorm : ‖P‖ ≤ (B + ε) ^ k := by
      rw [hP, norm_prod]
      calc ∏ i : Fin k, ‖b i.castSucc‖ ≤ ∏ _i : Fin k, (B + ε) :=
            Finset.prod_le_prod₀ (fun i _ => norm_nonneg _)
              (fun i _ => le_trans (hb _) (by linarith))
        _ = (B + ε) ^ k := by simp
    have hkey : A * a (Fin.last k) - P * b (Fin.last k)
        = (A - P) * a (Fin.last k) + P * (a (Fin.last k) - b (Fin.last k)) := by ring
    rw [hkey]
    have hbound : ‖(A - P) * a (Fin.last k) + P * (a (Fin.last k) - b (Fin.last k))‖
        ≤ (k * (B + ε) ^ (k - 1) * ε) * (B + ε) + (B + ε) ^ k * ε := by
      refine le_trans (norm_add_le _ _) ?_
      rw [norm_mul, norm_mul]
      refine add_le_add (mul_le_mul hIH halast (norm_nonneg _) (by positivity))
        (mul_le_mul hPnorm (hab _) (norm_nonneg _) (by positivity))
    refine hbound.trans (le_of_eq ?_)
    have hshift : (k * (B + ε) ^ (k - 1) * ε) * (B + ε)
        = ((k : ℝ) * (B + ε) ^ (k - 1) * (B + ε)) * ε := by ring
    rw [hshift, natCast_mul_pow_pred_mul (B + ε) k, Nat.add_sub_cancel]
    push_cast
    ring

/-! ### T5.  `lem:appNF-outer`, the `2^k` expansion and its collapse

`prop:app-Newton-expansion` deforms each of the `k` contours, `∫_{Γ₀} = ∫_{|t|=R} - ∫_{C_n}`,
and multiplies out.  What that produces is a sum over the subsets `S ⊆ Fin k` of variables
placed on the outer circle, and `lem:appNF-outer` discards every `S ≠ ∅`.  The three steps
below are that bookkeeping: the expansion identity itself, the bound on one subset's term,
and the collapse of the `2^k - 1` nonlocal terms into a single `q^n`. -/

/-- **The `2^k` expansion.**  With `x a` the outer contribution of variable `a` and `y a` its
local one, the `k`-fold product of the deformed contours expands over the subsets `S` of
variables sent to the outer circle, the term at `S` carrying the sign `(-1)^{k - |S|}` of the
local factors it selects.  This is `Finset.prod_add` with the sign of `-C_n` carried
explicitly rather than absorbed into `y`. -/
theorem prod_sub_eq_sum_powerset {k : ℕ} (x y : Fin k → ℂ) :
    ∏ a, (x a - y a)
      = ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset,
          (-1 : ℂ) ^ (Finset.univ \ S).card * ((∏ a ∈ S, x a) * ∏ a ∈ Finset.univ \ S, y a) := by
  have hsub : ∀ a : Fin k, x a - y a = x a + (-y a) := fun a => (sub_eq_add_neg _ _)
  rw [Finset.prod_congr rfl fun a _ => hsub a, Finset.prod_add]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.prod_neg]
  ring

/-- **The per-subset bound of `lem:appNF-outer`.**  Each outer variable contributes a factor
of norm at most `X`, each local variable one of norm at most `Y`, and the outer factor is
smaller by the geometric ratio, `X ≤ q^n Y`.  A term with `|S|` outer variables is then at
most `Y^k q^{n|S|}`: the gain is one factor `q^n` per outer variable, which is the paper's
`(|τ|/R)^{sn}` at `s = |S|`. -/
theorem norm_prod_outer_local_le {k : ℕ} {S : Finset (Fin k)} {x y : Fin k → ℂ}
    {X Y q : ℝ} {n : ℕ} (hY : 0 ≤ Y) (hq : 0 ≤ q)
    (hx : ∀ a, ‖x a‖ ≤ X) (hy : ∀ a, ‖y a‖ ≤ Y) (hXY : X ≤ q ^ n * Y) :
    ‖(∏ a ∈ S, x a) * ∏ a ∈ Finset.univ \ S, y a‖ ≤ Y ^ k * q ^ (n * S.card) := by
  classical
  have hcard : S.card ≤ k := by
    simpa using Finset.card_le_card (Finset.subset_univ S)
  have hdiff : (Finset.univ \ S).card = k - S.card := by
    rw [← Finset.compl_eq_univ_sdiff, Finset.card_compl, Fintype.card_fin]
  have houter : ‖∏ a ∈ S, x a‖ ≤ (q ^ n * Y) ^ S.card := by
    rw [norm_prod]
    calc ∏ a ∈ S, ‖x a‖ ≤ ∏ _a ∈ S, (q ^ n * Y) :=
          Finset.prod_le_prod₀ (fun a _ => norm_nonneg _)
            (fun a _ => (hx a).trans hXY)
      _ = (q ^ n * Y) ^ S.card := by rw [Finset.prod_const]
  have hlocal : ‖∏ a ∈ Finset.univ \ S, y a‖ ≤ Y ^ (k - S.card) := by
    rw [norm_prod]
    calc ∏ a ∈ Finset.univ \ S, ‖y a‖ ≤ ∏ _a ∈ Finset.univ \ S, Y :=
          Finset.prod_le_prod₀ (fun a _ => norm_nonneg _) (fun a _ => hy a)
      _ = Y ^ (k - S.card) := by rw [Finset.prod_const, hdiff]
  have hYpow : Y ^ S.card * Y ^ (k - S.card) = Y ^ k := by
    rw [← pow_add, Nat.add_sub_cancel' hcard]
  have hqpow : (q ^ n) ^ S.card = q ^ (n * S.card) := (pow_mul q n S.card).symm
  have hsplit : (q ^ n * Y) ^ S.card * Y ^ (k - S.card) = Y ^ k * q ^ (n * S.card) := by
    calc (q ^ n * Y) ^ S.card * Y ^ (k - S.card)
        = ((q ^ n) ^ S.card * Y ^ S.card) * Y ^ (k - S.card) := by rw [mul_pow]
      _ = (q ^ n) ^ S.card * (Y ^ S.card * Y ^ (k - S.card)) := by ring
      _ = q ^ (n * S.card) * Y ^ k := by rw [hqpow, hYpow]
      _ = Y ^ k * q ^ (n * S.card) := by ring
  calc ‖(∏ a ∈ S, x a) * ∏ a ∈ Finset.univ \ S, y a‖
      = ‖∏ a ∈ S, x a‖ * ‖∏ a ∈ Finset.univ \ S, y a‖ := norm_mul _ _
    _ ≤ (q ^ n * Y) ^ S.card * Y ^ (k - S.card) :=
        mul_le_mul houter hlocal (norm_nonneg _) (by positivity)
    _ = Y ^ k * q ^ (n * S.card) := hsplit

/-- **`eq:appNF-outer-bound`, the collapse.**  Every term with at least one outer variable is
bounded by `B q^{n|S|}`, and there are `2^k - 1` of them; since `q ≤ 1` and `|S| ≥ 1`, each is
at most `B q^n`, so the whole nonlocal contribution is `(2^k - 1) B q^n`.  This is what
`lem:appNF-outer` asserts: everything but the all-local term `T ∅` is exponentially smaller,
with the `2^k` count absorbed into a constant depending only on `k`. -/
theorem norm_sum_powerset_sub_empty_le {k n : ℕ} {T : Finset (Fin k) → ℂ} {B q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hB : 0 ≤ B)
    (hT : ∀ S : Finset (Fin k), S.Nonempty → ‖T S‖ ≤ B * q ^ (n * S.card)) :
    ‖(∑ S ∈ (Finset.univ : Finset (Fin k)).powerset, T S) - T ∅‖
      ≤ (2 ^ k - 1 : ℕ) * (B * q ^ n) := by
  classical
  have hmem : (∅ : Finset (Fin k)) ∈ (Finset.univ : Finset (Fin k)).powerset :=
    Finset.empty_mem_powerset _
  have hsplit : (∑ S ∈ (Finset.univ : Finset (Fin k)).powerset, T S) - T ∅
      = ∑ S ∈ ((Finset.univ : Finset (Fin k)).powerset).erase ∅, T S := by
    rw [← Finset.sum_erase_add _ _ hmem]
    ring
  have hcard : (((Finset.univ : Finset (Fin k)).powerset).erase ∅).card = 2 ^ k - 1 := by
    rw [Finset.card_erase_of_mem hmem, Finset.card_powerset, Finset.card_univ,
      Fintype.card_fin]
  have hterm : ∀ S ∈ ((Finset.univ : Finset (Fin k)).powerset).erase ∅,
      ‖T S‖ ≤ B * q ^ n := by
    intro S hS
    have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hS)
    have hone : 1 ≤ S.card := Finset.card_pos.mpr hne
    have hmono : q ^ (n * S.card) ≤ q ^ n :=
      pow_le_pow_of_le_one hq0 hq1 (Nat.le_mul_of_pos_right n hone)
    exact (hT S hne).trans (mul_le_mul_of_nonneg_left hmono hB)
  calc ‖(∑ S ∈ (Finset.univ : Finset (Fin k)).powerset, T S) - T ∅‖
      = ‖∑ S ∈ ((Finset.univ : Finset (Fin k)).powerset).erase ∅, T S‖ := by rw [hsplit]
    _ ≤ ∑ S ∈ ((Finset.univ : Finset (Fin k)).powerset).erase ∅, ‖T S‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _S ∈ ((Finset.univ : Finset (Fin k)).powerset).erase ∅, B * q ^ n :=
        Finset.sum_le_sum hterm
    _ = (2 ^ k - 1 : ℕ) * (B * q ^ n) := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]

/-- **The mixed Vandermonde factors are bounded, not estimated.**  `lem:appNF-outer` needs the
factors `t_b - t_a` joining an outer variable to a local one to be uniformly bounded, and that
is all: on any polycontour whose variables have modulus at most `R` the whole Vandermonde
product satisfies `|Δ(t)| ≤ (2R)^{k(k-1)/2}`, the exponent being Gauss' count of its factors.
No lower bound is claimed, and none is needed — the estimate is additive. -/
theorem norm_vandermondeProd_le {k : ℕ} {R : ℝ} {t : Fin k → ℂ} (ht : ∀ a, ‖t a‖ ≤ R) :
    ‖vandermondeProd t‖ ≤ (2 * R) ^ (k * (k - 1) / 2) := by
  rw [vandermondeProd, norm_prod]
  calc ∏ a, ‖∏ b ∈ Finset.Ioi a, (t b - t a)‖
      = ∏ a, ∏ b ∈ Finset.Ioi a, ‖t b - t a‖ :=
        Finset.prod_congr rfl fun a _ => norm_prod _ _
    _ ≤ ∏ a : Fin k, ∏ _b ∈ Finset.Ioi a, (2 * R) := by
        refine Finset.prod_le_prod₀ (fun a _ => Finset.prod_nonneg fun b _ => norm_nonneg _) ?_
        intro a _
        refine Finset.prod_le_prod₀ (fun b _ => norm_nonneg _) fun b _ => ?_
        exact (norm_sub_le _ _).trans (by linarith [ht b, ht a])
    _ = (2 * R) ^ (k * (k - 1) / 2) := by
        simp only [Finset.prod_const]
        rw [Finset.prod_pow_eq_pow_sum, sum_card_Ioi]

/-! ### T6.  `lem:appNF-outer` at the level of the integrals

T5 states the `2^k` bookkeeping for abstract terms.  It applies to the Andréief integral
itself, and without a mixed polycontour: the integrand of `eq:appNF-Andreief` **separates**.
Expanding `Δ(t)²` by `vandermondeProd_sq_expand` writes it as a finite sum of products of
one-variable functions, one summand per pair of permutations, so the `k`-fold integral is a
finite sum of products of *one-variable* contour integrals.  The deformation
`∫_{Γ₀} = ∫_{|t|=R} - ∫_{C_n}` then enters one variable at a time, and the `2^k` expansion is
`prod_sub_eq_sum_powerset` applied inside each summand.

What the separation buys is that no `k`-fold integral over a contour with different radii in
different variables is ever formed.  `circleIntegralPow` carries one radius for all `k`
variables, and that is now a limitation only on how the *statement* is phrased, not on what can
be proved: the outer and local contributions enter as the numbers `A m` and `B m` the
one-variable deformation produces. -/

/-- The Andréief integrand separates: `Δ(t)²∏_a f(t_a)` is a finite sum of products of
one-variable functions, one summand per pair of permutations.  This is `profileIntegrand_eq_sum`
with a general one-variable factor in place of `e^{z}H(z)/P(z)`. -/
theorem vandermondeSq_prod_eq_sum {k : ℕ} (f : ℂ → ℂ) (t : Fin k → ℂ) :
    vandermondeProd t ^ 2 * ∏ a, f (t a)
      = ∑ p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
          ((Equiv.Perm.sign p.1 : ℤ) : ℂ) * ((Equiv.Perm.sign p.2 : ℤ) : ℂ) *
            ∏ a, (t a ^ ((p.1 a : ℕ) + (p.2 a : ℕ)) * f (t a)) := by
  rw [vandermondeProd_sq_expand, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hd : (∏ a, t a ^ ((p.1 a : ℕ) + (p.2 a : ℕ))) * ∏ a, f (t a)
      = ∏ a, (t a ^ ((p.1 a : ℕ) + (p.2 a : ℕ)) * f (t a)) := Finset.prod_mul_distrib.symm
  rw [mul_assoc, hd]

set_option maxHeartbeats 1000000 in
-- The `k`-fold Fubini unfolds a product over `Fin k` inside a double sum over `Equiv.Perm (Fin k)`
-- with `simp` reassociating each summand, which exceeds the default budget.
/-- The `k`-fold Andréief integral, separated into one-variable contour integrals.  Every
summand is integrable, and Fubini turns each product into a product of one-variable integrals.
No hypothesis beyond continuity of `f` on the contour enters — in particular nothing about
zeros, so this holds at a collision. -/
theorem circleIntegralPow_vandermondeSq_prod {k : ℕ} {ρ : ℝ} (hρ : 0 < ρ) {f : ℂ → ℂ}
    (hf : ContinuousOn f (sphere (0 : ℂ) ρ)) :
    circleIntegralPow k ρ (fun t => vandermondeProd t ^ 2 * ∏ a, f (t a))
      = ∑ p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
          ((Equiv.Perm.sign p.1 : ℤ) : ℂ) * ((Equiv.Perm.sign p.2 : ℤ) : ℂ) *
            ∏ a, ∮ z in C((0 : ℂ), ρ), z ^ ((p.1 a : ℕ) + (p.2 a : ℕ)) * f z := by
  classical
  have hmapsTo : ∀ a : Fin k, Set.MapsTo (fun t : Fin k → ℂ => t a) (polyCircle k ρ)
      (sphere (0 : ℂ) ρ) := by
    intro a t ht
    rw [mem_sphere_zero_iff_norm, mem_polyCircle.mp ht a, abs_of_pos hρ]
  have hint : ∀ (m : Fin k → ℕ), CircleIntegrablePow k ρ
      (fun t => ∏ a, (t a ^ m a * f (t a))) := by
    intro m
    refine CircleIntegrablePow.of_continuousOn (continuousOn_finsetProd _ fun a _ => ?_)
    exact ((continuous_apply a).continuousOn.pow _).mul
      (hf.comp (continuous_apply a).continuousOn (hmapsTo a))
  rw [circleIntegralPow_congr (fun t _ => vandermondeSq_prod_eq_sum f t),
    circleIntegralPow_finset_sum _ _ (fun p _ =>
      (hint (fun a => (p.1 a : ℕ) + (p.2 a : ℕ))).const_mul _)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [circleIntegralPow_const_mul,
    circleIntegralPow_prod (k := k) ρ (fun a z => z ^ ((p.1 a : ℕ) + (p.2 a : ℕ)) * f z)]

/-- **`lem:appNF-outer`, the `2^k` expansion of the actual integral.**  Suppose the
one-variable deformation of `prop:app-Newton-expansion` holds: for every monomial weight, the
contour integral over `Γ₀` is the outer integral `A m` minus the local one `B m`.  Then the
`k`-fold Andréief integral is the appendix's sum over the subsets `S` of variables sent to the
outer circle, each term carrying the sign `(-1)^{|Sᶜ|}` of the local factors it selects.

The all-local term is `S = ∅`.  Bounding the rest is T5: `norm_prod_outer_local_le` gives one
factor `q^n` per outer variable, and `norm_sum_powerset_sub_empty_le` collapses the
`2^k - 1` of them. -/
theorem circleIntegralPow_vandermondeSq_prod_split {k : ℕ} {ρ : ℝ} (hρ : 0 < ρ) {f : ℂ → ℂ}
    (hf : ContinuousOn f (sphere (0 : ℂ) ρ)) {A B : ℕ → ℂ}
    (hdef : ∀ m : ℕ, (∮ z in C((0 : ℂ), ρ), z ^ m * f z) = A m - B m) :
    circleIntegralPow k ρ (fun t => vandermondeProd t ^ 2 * ∏ a, f (t a))
      = ∑ p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
          ((Equiv.Perm.sign p.1 : ℤ) : ℂ) * ((Equiv.Perm.sign p.2 : ℤ) : ℂ) *
            ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset,
              (-1 : ℂ) ^ (Finset.univ \ S).card *
                ((∏ a ∈ S, A ((p.1 a : ℕ) + (p.2 a : ℕ))) *
                  ∏ a ∈ Finset.univ \ S, B ((p.1 a : ℕ) + (p.2 a : ℕ))) := by
  rw [circleIntegralPow_vandermondeSq_prod hρ hf]
  refine Finset.sum_congr rfl fun p _ => congrArg _ ?_
  have hprod : (∏ a, ∮ z in C((0 : ℂ), ρ), z ^ ((p.1 a : ℕ) + (p.2 a : ℕ)) * f z)
      = ∏ a, (A ((p.1 a : ℕ) + (p.2 a : ℕ)) - B ((p.1 a : ℕ) + (p.2 a : ℕ))) :=
    Finset.prod_congr rfl fun a _ => hdef _
  rw [hprod, prod_sub_eq_sum_powerset]

/-- **`lem:appNF-outer` for the staircase determinant itself.**  Composing `appNF_andreief`
with the split: once the one-variable deformation of `prop:app-Newton-expansion` is available,
`𝒟_{n,k}` is the appendix's sum over the subsets of outer variables, with the sign of the local
ones and the constant `σ_k/(k!(2πi)^k)` in front.

This is `lem:appNF-outer` in the paper's own object.  What it consumes is exactly the
deformation `∫_{Γ₀} = ∫_{|t|=R} - ∫_{C_n}`, one variable at a time, as the hypothesis `hdef`;
what it produces is the `2^k` term list T5 then bounds. -/
theorem Dnk_split {k : ℕ} {ρ : ℝ} {F : ℂ → ℂ} (n : ℤ) (hρ : 0 < ρ)
    (hF : ContinuousOn F (sphere (0 : ℂ) ρ)) {c : ℤ → ℂ}
    (hc : ∀ m : ℤ, c m = (2 * Real.pi * Complex.I)⁻¹ * ∮ t in C((0 : ℂ), ρ),
      F t * t ^ (-m - 1)) {A B : ℕ → ℂ}
    (hdef : ∀ m : ℕ, (∮ z in C((0 : ℂ), ρ), z ^ m * (F z * z ^ (-n - (k : ℤ)))) = A m - B m) :
    Dnk c n k
      = sigmaSign k / ((Nat.factorial k : ℂ) * (2 * Real.pi * Complex.I) ^ k) *
          ∑ p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
            ((Equiv.Perm.sign p.1 : ℤ) : ℂ) * ((Equiv.Perm.sign p.2 : ℤ) : ℂ) *
              ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset,
                (-1 : ℂ) ^ (Finset.univ \ S).card *
                  ((∏ a ∈ S, A ((p.1 a : ℕ) + (p.2 a : ℕ))) *
                    ∏ a ∈ Finset.univ \ S, B ((p.1 a : ℕ) + (p.2 a : ℕ))) := by
  have hfc : ContinuousOn (fun z : ℂ => F z * z ^ (-n - (k : ℤ))) (sphere (0 : ℂ) ρ) := by
    refine hF.mul (ContinuousOn.zpow₀ continuousOn_id _ fun z hz => ?_)
    refine Or.inl ?_
    rw [mem_sphere_zero_iff_norm] at hz
    intro h0
    have : ‖z‖ = 0 := by rw [show z = 0 from h0, norm_zero]
    rw [hz] at this
    exact hρ.ne' this
  rw [appNF_andreief n hρ hF hc,
    circleIntegralPow_vandermondeSq_prod_split (f := fun z : ℂ => F z * z ^ (-n - (k : ℤ)))
      hρ hfc hdef]

end NewtonBoundary
