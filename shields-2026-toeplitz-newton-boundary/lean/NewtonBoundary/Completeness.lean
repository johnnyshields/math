import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic.Common

/-!
# The uniform tail of the adapted expansion

Formalizes `shields-2026-toeplitz-newton-boundary.tex`, appendix A «Finite Newton-face
classification» (`app:Newton-proof`), the tail estimate of
`prop:app-Newton-completeness`.

The proposition reads the limits `eq:appNF-adapted-limits` off the coefficients of the
analytic family one degree at a time.  Finitely many degrees are handled by the order
hypothesis `eq:appNF-adapted-orders`; the rest is a tail, and the paper's own words are:

> The tail needs a bound uniform in `j`, which analyticity of `eq:appNF-B` supplies: on a fixed
> smaller polydisc and compact `K ⊂ Σ`, Cauchy's estimate gives `|b_j(u_n)| ≤ C_K R₀^{-j}`, so
> for `|z| ≤ M` and any integer `J > ν♯` the terms `j > J` contribute
> `n^{ν♯}∑_{j>J}|b_j||z/n|^j = O_K(n^{ν♯-J-1})`.

Both halves are proved here.

* `norm_coeffAt_le` — Cauchy's estimate in the form the tail consumes: a function analytic
  on a disc of radius `R₀` and bounded by `C` there has Taylor coefficients bounded by
  `C R₀^{-j}`.  This is Mathlib's
  `Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le` divided by `j!`.
* `summable_geometric_tail`, `norm_tsum_tail_le` — the tail itself.  At the scale `z/n` the
  ratio is `‖z‖/(nR₀)`, so the terms past `J` sum geometrically to `C q^{J+1}/(1-q)`.
* `norm_scaled_tsum_tail_le` — the statement as the proposition uses it, with the
  normalization `n^ν` in front and the `O_K(n^{ν-J-1})` made explicit: the bound is
  `2C(M/R₀)^{J+1} · n^{ν-J-1}` once `n ≥ 2M/R₀`, and the constant depends only on `C`, `M`,
  `R₀` and `J` — not on `n` and not on the parameter, which is the uniformity the word
  "uniform in `j`" is about.

**Scope.**  This is the tail, not the proposition.  The finitely many degrees `j ≤ J` are
governed by `eq:appNF-adapted-orders`, whose orders `ρ_j`, `σ_j` are the paper's bookkeeping of
which monomials cancel on a stratum; none of that is formalized, and neither is the exposed-face
geometry `hyp:appNF-packet` is stated in.  What is proved is that the tail cannot interfere,
uniformly, which is the one analytic input the coefficient argument needs.

Sorry-free.
-/

namespace NewtonBoundary

open Complex Filter Metric

/-! ### Cauchy's estimate on the coefficients -/

/-- The `j`-th Taylor coefficient at the origin. -/
noncomputable def coeffAt (f : ℂ → ℂ) (j : ℕ) : ℂ := iteratedDeriv j f 0 / (Nat.factorial j : ℂ)

/-- **Cauchy's estimate on the coefficients.**  A function analytic on the disc `|z| < R₀`,
continuous up to the boundary and bounded there by `C`, has `‖c_j‖ ≤ C R₀^{-j}`.  This is the
`|b_j(u_n)| ≤ C_K R₀^{-j}` of `prop:app-Newton-completeness`; the `j!` of Mathlib's estimate on
the iterated derivative is exactly the `j!` in the coefficient. -/
theorem norm_coeffAt_le {f : ℂ → ℂ} {R₀ C : ℝ} (hR₀ : 0 < R₀)
    (hf : DiffContOnCl ℂ f (ball (0 : ℂ) R₀)) (hC : ∀ z ∈ sphere (0 : ℂ) R₀, ‖f z‖ ≤ C)
    (j : ℕ) : ‖coeffAt f j‖ ≤ C / R₀ ^ j := by
  have hfac : (0 : ℝ) < (Nat.factorial j : ℝ) := by
    exact_mod_cast Nat.factorial_pos j
  have hbase := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hR₀ hf hC
  rw [coeffAt, norm_div, Complex.norm_natCast]
  rw [div_le_div_iff₀ hfac (by positivity)]
  calc ‖iteratedDeriv j f 0‖ * R₀ ^ j
      ≤ ((Nat.factorial j : ℝ) * C / R₀ ^ j) * R₀ ^ j :=
        mul_le_mul_of_nonneg_right hbase (by positivity)
    _ = (Nat.factorial j : ℝ) * C := by field_simp
    _ = C * (Nat.factorial j : ℝ) := by ring

/-! ### The geometric tail -/

/-- The tail of the expansion is summable: past the ratio `q < 1` the terms are dominated by a
geometric series. -/
theorem summable_geometric_tail {b : ℕ → ℂ} {C R₀ q : ℝ} {w : ℂ} (J : ℕ) (hC : 0 ≤ C)
    (hR₀ : 0 < R₀) (hb : ∀ j, ‖b j‖ ≤ C / R₀ ^ j) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hw : ‖w‖ ≤ q * R₀) :
    Summable fun j : ℕ => ‖b (j + (J + 1)) * w ^ (j + (J + 1))‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_)
    (((summable_geometric_of_lt_one hq0 hq1).mul_left (C * q ^ (J + 1))))
  have hterm : ‖b (j + (J + 1)) * w ^ (j + (J + 1))‖ ≤ C * q ^ (j + (J + 1)) := by
    rw [norm_mul, norm_pow]
    have h1 : ‖b (j + (J + 1))‖ ≤ C / R₀ ^ (j + (J + 1)) := hb _
    have h2 : ‖w‖ ^ (j + (J + 1)) ≤ (q * R₀) ^ (j + (J + 1)) :=
      pow_le_pow_left₀ (norm_nonneg w) hw _
    calc ‖b (j + (J + 1))‖ * ‖w‖ ^ (j + (J + 1))
        ≤ (C / R₀ ^ (j + (J + 1))) * (q * R₀) ^ (j + (J + 1)) := by
          refine mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = C * q ^ (j + (J + 1)) := by
          rw [mul_pow]
          field_simp
  refine hterm.trans (le_of_eq ?_)
  rw [pow_add]
  ring

/-- **The tail bound.**  With `‖b_j‖ ≤ C R₀^{-j}` and `‖w‖ ≤ q R₀` for a ratio `q < 1`, the
terms of index past `J` sum to at most `C q^{J+1}/(1-q)`.  Nothing here depends on `j`
individually, which is the uniformity the proposition asks for. -/
theorem norm_tsum_tail_le {b : ℕ → ℂ} {C R₀ q : ℝ} {w : ℂ} (J : ℕ) (hC : 0 ≤ C)
    (hR₀ : 0 < R₀) (hb : ∀ j, ‖b j‖ ≤ C / R₀ ^ j) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hw : ‖w‖ ≤ q * R₀) :
    ‖∑' j : ℕ, b (j + (J + 1)) * w ^ (j + (J + 1))‖ ≤ C * q ^ (J + 1) / (1 - q) := by
  have hsum := summable_geometric_tail J hC hR₀ hb hq0 hq1 hw
  have hgeo : Summable fun j : ℕ => C * q ^ (J + 1) * q ^ j :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left (C * q ^ (J + 1))
  have hbound : ∀ j : ℕ, ‖b (j + (J + 1)) * w ^ (j + (J + 1))‖ ≤ C * q ^ (J + 1) * q ^ j := by
    intro j
    rw [norm_mul, norm_pow]
    have h1 : ‖b (j + (J + 1))‖ ≤ C / R₀ ^ (j + (J + 1)) := hb _
    have h2 : ‖w‖ ^ (j + (J + 1)) ≤ (q * R₀) ^ (j + (J + 1)) :=
      pow_le_pow_left₀ (norm_nonneg w) hw _
    calc ‖b (j + (J + 1))‖ * ‖w‖ ^ (j + (J + 1))
        ≤ (C / R₀ ^ (j + (J + 1))) * (q * R₀) ^ (j + (J + 1)) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = C * q ^ (j + (J + 1)) := by rw [mul_pow]; field_simp
      _ = C * q ^ (J + 1) * q ^ j := by rw [pow_add]; ring
  calc ‖∑' j : ℕ, b (j + (J + 1)) * w ^ (j + (J + 1))‖
      ≤ ∑' j : ℕ, ‖b (j + (J + 1)) * w ^ (j + (J + 1))‖ := norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' j : ℕ, C * q ^ (J + 1) * q ^ j := hsum.tsum_le_tsum hbound hgeo
    _ = C * q ^ (J + 1) / (1 - q) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1, mul_div_assoc]
        ring

/-! ### The statement `prop:app-Newton-completeness` uses -/

/-- **`prop:app-Newton-completeness`, the tail at the scale `z/n`.**  At `|z| ≤ M` and scale
`1/n` the ratio is `M/(nR₀)`, so for `n ≥ 2M/R₀` the normalized tail past `J` is at most
`2C(M/R₀)^{J+1}` times `n^{-(J+1)}` — the paper's `O_K(n^{ν-J-1})` after multiplying by
`n^ν`.  The constant depends on `C`, `M`, `R₀` and `J` alone: not on `n`, and not on the
parameter, since `C` is the compact-set bound Cauchy's estimate produces. -/
theorem norm_scaled_tsum_tail_le {b : ℕ → ℂ} {C R₀ M : ℝ} {z : ℂ} {n : ℕ} (J : ℕ)
    (hC : 0 ≤ C) (hR₀ : 0 < R₀) (hM : 0 ≤ M) (hb : ∀ j, ‖b j‖ ≤ C / R₀ ^ j)
    (hz : ‖z‖ ≤ M) (hn : 2 * M ≤ n * R₀) (hn0 : 0 < n) :
    ‖∑' j : ℕ, b (j + (J + 1)) * (z / (n : ℂ)) ^ (j + (J + 1))‖
      ≤ 2 * C * (M / R₀) ^ (J + 1) * ((n : ℝ) ^ (J + 1))⁻¹ := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn0
  set q : ℝ := M / ((n : ℝ) * R₀) with hqdef
  have hq0 : 0 ≤ q := by positivity
  have hq2 : q ≤ 1 / 2 := by
    rw [hqdef, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hq1 : q < 1 := by linarith
  have hw : ‖z / (n : ℂ)‖ ≤ q * R₀ := by
    rw [norm_div, Complex.norm_natCast]
    rw [hqdef]
    rw [div_le_iff₀ hnR]
    calc ‖z‖ ≤ M := hz
      _ = M / ((n : ℝ) * R₀) * R₀ * (n : ℝ) := by field_simp
  have hmain := norm_tsum_tail_le (b := b) (C := C) (R₀ := R₀) (q := q) (w := z / (n : ℂ))
    J hC hR₀ hb hq0 hq1 hw
  refine hmain.trans ?_
  have hden : (1 : ℝ) - q ≥ 1 / 2 := by linarith
  have hqpow : q ^ (J + 1) = (M / R₀) ^ (J + 1) * ((n : ℝ) ^ (J + 1))⁻¹ := by
    rw [hqdef]
    rw [show M / ((n : ℝ) * R₀) = (M / R₀) * ((n : ℝ))⁻¹ by field_simp]
    rw [mul_pow, inv_pow]
  rw [hqpow]
  have hnum : 0 ≤ C * ((M / R₀) ^ (J + 1) * ((n : ℝ) ^ (J + 1))⁻¹) := by positivity
  rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 - q)]
  nlinarith [hnum, hden, mul_nonneg hC (pow_nonneg (by positivity : (0 : ℝ) ≤ M / R₀) (J + 1))]

/-! ### The coefficient grouping -/

/-- **`prop:app-Newton-completeness`, the finite part.**  Grouping the scaled series by degree,
`n^r c_j (z/n)^j = (n^{r-j}c_j) z^j`, so the normalized polynomial differs from its candidate
limit by at most `∑_j ‖n^{r-j}c_j - γ_j‖ M^j` on `‖z‖ ≤ M`.  Every degree is handled by its own
coefficient and nothing is assumed about which of them survive: the indices with
`j + ρ_j = r` contribute `γ_j`, those with `j + ρ_j > r` contribute `0`, and both are instances
of the same bound. -/
theorem norm_scaled_poly_sub_le {c γ : ℕ → ℂ} {M : ℝ} {r n : ℕ} {z : ℂ}
    (hz : ‖z‖ ≤ M) (hn : 0 < n) :
    ‖((n : ℂ) ^ r * ∑ j ∈ Finset.range (r + 1), c j * (z / (n : ℂ)) ^ j)
        - ∑ j ∈ Finset.range (r + 1), γ j * z ^ j‖
      ≤ ∑ j ∈ Finset.range (r + 1), ‖(n : ℂ) ^ (r - j) * c j - γ j‖ * M ^ j := by
  have hn0 : ((n : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hterm : ∀ j ∈ Finset.range (r + 1),
      (n : ℂ) ^ r * (c j * (z / (n : ℂ)) ^ j) = ((n : ℂ) ^ (r - j) * c j) * z ^ j := by
    intro j hj
    have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hpow : (n : ℂ) ^ r = (n : ℂ) ^ (r - j) * (n : ℂ) ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hjr]
    rw [div_pow, hpow]
    field_simp
  have hrw : ((n : ℂ) ^ r * ∑ j ∈ Finset.range (r + 1), c j * (z / (n : ℂ)) ^ j)
      - ∑ j ∈ Finset.range (r + 1), γ j * z ^ j
      = ∑ j ∈ Finset.range (r + 1), ((n : ℂ) ^ (r - j) * c j - γ j) * z ^ j := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hterm j hj]
    ring
  rw [hrw]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz j) (norm_nonneg _)

/-- **The limit.**  If every normalized coefficient converges, the normalized polynomial
converges to the limiting one, uniformly on `‖z‖ ≤ M` — the constant in the bound does not
depend on `z`.  This is `eq:appNF-adapted-limits` for the finitely many degrees the orders
govern; the rest is `norm_scaled_tsum_tail_le`. -/
theorem tendsto_scaled_poly {c : ℕ → ℕ → ℂ} {γ : ℕ → ℂ} {M : ℝ} {r : ℕ}
    (hcoef : ∀ j ∈ Finset.range (r + 1),
      Filter.Tendsto (fun n : ℕ => (n : ℂ) ^ (r - j) * c n j) Filter.atTop (nhds (γ j))) :
    Filter.Tendsto
      (fun n : ℕ => ∑ j ∈ Finset.range (r + 1), ‖(n : ℂ) ^ (r - j) * c n j - γ j‖ * M ^ j)
      Filter.atTop (nhds 0) := by
  have hzero : ∀ j ∈ Finset.range (r + 1),
      Filter.Tendsto (fun n : ℕ => ‖(n : ℂ) ^ (r - j) * c n j - γ j‖ * M ^ j)
        Filter.atTop (nhds 0) := by
    intro j hj
    have hsub : Filter.Tendsto (fun n : ℕ => (n : ℂ) ^ (r - j) * c n j - γ j)
        Filter.atTop (nhds 0) := by
      simpa using (hcoef j hj).sub_const (γ j)
    have hnorm : Filter.Tendsto (fun n : ℕ => ‖(n : ℂ) ^ (r - j) * c n j - γ j‖)
        Filter.atTop (nhds 0) := by
      simpa using hsub.norm
    simpa using hnorm.mul_const (M ^ j)
  have := tendsto_finsetSum (Finset.range (r + 1)) hzero
  simpa using this

end NewtonBoundary
