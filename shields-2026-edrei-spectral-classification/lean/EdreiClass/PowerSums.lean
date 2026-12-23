import EdreiClass.LogKernel
import EdreiClass.RationalOrders
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Normalized power sums, Newton's identities, and the atomic rational limit

Formalizes `shields-2026-edrei-spectral-classification.tex`, §8 «Exterior inverse-root envelopes
and Riesz measures» (`sec:riesz`, `thm:riesz`, `eq:weak-exterior`) and Appendix A
(`prop:app-L1-rational`).

`EdreiClass.WeakLimit` reduces `eq:weak-exterior` to convergence of the normalized power sums
`(n-k)⁻¹ ∑_j (ρ^{(k)}_{n,j})^r` of the rank-`k` zeros, because on a compact interval weak
convergence and convergence of every moment are the same thing.  This file works on that
reduction from three sides.

**Newton's identities in the coefficients.**  `powerSum_newton` evaluates Mathlib's
`MvPolynomial.psum_eq_mul_esymm_sub_sum` at a real root family, `coeff_rootPoly` is Vieta for the
monic polynomial `rootPoly ρ = ∏_j (X - ρ_j)`, and `powerSum_eq_coeff_newton` combines them into

`p_r = -r·c_{m-r} - ∑_{0 < i < r} c_{m-i}·p_{r-i}`,  `c_j = (rootPoly ρ).coeff j`,

every sign of the elementary-symmetric form having canceled against Vieta's.
`integral_pow_empirical_eq_coeff_newton` is the same recursion on the moments of the empirical
zero measure: only the inhomogeneous term carries a factor `m⁻¹`.

This does **not** reduce moment convergence to convergence of normalized coefficients, and no
criterion of that shape can hold.  Two root families in `[0, 1]` — `m` zeros at `1/2`, against
`m/2` zeros at `1` and `m/2` at `0` — have the same limit for every `e_i/binom(m,i)` and every
`e_i/m^i`, and normalized power sums tending to `2^{-r}` and to `1/2` respectively.  The
coefficients enter only through the whole generating function, which is the analytic content the
paper's `prop:app-L1` supplies.  Checked in `scripts/verify_lean_power_sums.py`.

**Collapsing spectra.**  `tendsto_empirical_dirac_of_const` proves `eq:weak-exterior`
unconditionally when every rank-`k` zero of a given degree sits at one point: the normalized power
sums are then that point's powers.  This covers the terminal rank `k = R` in all three cases of
`thm:terminal-rank`, where `eq:terminal-general` makes `P_{n,R}` a constant times a power of one
linear factor — the limit is the `δ_0`, `δ_1` and `δ_{p_*}` of `cor:atomic-compactification`.
`eq_of_isRoot_pow` is the bridge from that factorization to the constant root family, and
`empirical_const` identifies the empirical measure with the Dirac mass.

**The atomic rational limit.**  Below the terminal rank `eq:app-full-factor` splits the rank-`k`
zeros into `δ_0(n,k)` copies of `0`, `δ_1(n,k)` copies of `1` and the `m_{n,k}` zeros of the
residual polynomial `\what{𝒟}_{n,k}`, which on power sums of positive order is
`powerSum_endpoint_split`.  `atomicMix` is `eq:atomic-measure`, and the two directions of the
transfer are `exists_tendsto_empirical_atomicMix` (residual to full, which also identifies the
limit as the mixture) and `exists_tendsto_residual_of_tendsto` (full to residual).  The second is
the **second conclusion of `prop:app-L1-rational`**, proved outright from the first:
`μ_{n,k} ⇒ μ_{f,k}` plus the three mass limits of `prop:app-atomic-masses` give
`ν_{n,k} ⇒ μ_{f,k}^{cont}` and `μ_{f,k}^{cont} = ω_k⁻¹(μ_{f,k} - θ_0δ_0 - θ_1δ_1)`.
`exists_tendsto_residual_rational` instantiates this on the stratum `b < k < a`, where the three
mass limits are already proved in the tree, and `exists_tendsto_residual_nonvacuous` exhibits a
model of the whole hypothesis bundle with a genuine endpoint atom and `ω = 1/2`, so nothing here
is vacuous.  `tendsto_integral_abs_logPotential_residual` carries the residual weak limit into
`eq:app-potential-L1` through `EdreiClass.LogKernel`.

What is NOT proved is the first conclusion of `prop:app-L1-rational`, `μ_{n,k} ⇒ μ_{f,k}` on the
rational strata, equivalently convergence of the normalized power sums below the terminal rank.
That limit is a genuine equilibrium measure with a nontrivial continuous part, and the refutation
above says the coefficient recursion alone cannot produce it.  `EdreiClass.LogKernel` does not
close the gap either: it runs from weak convergence to `L¹` convergence of potentials, while
`prop:app-L1` runs the other way.

Sorry-free.
-/

open MeasureTheory Filter Topology Set Finset
open scoped ENNReal NNReal Polynomial

namespace EdreiClass

namespace PowerSums

/-! ## Newton's identities on a real root family -/

/-- The `n`-th elementary symmetric function of a finite real root family. -/
noncomputable def esymmRoots {m : ℕ} (ρ : Fin m → ℝ) (n : ℕ) : ℝ :=
  ((Finset.univ : Finset (Fin m)).val.map ρ).esymm n

theorem esymmRoots_eq_aeval {m : ℕ} (ρ : Fin m → ℝ) (n : ℕ) :
    esymmRoots ρ n = MvPolynomial.aeval ρ (MvPolynomial.esymm (Fin m) ℝ n) :=
  (MvPolynomial.aeval_esymm_eq_multiset_esymm (Fin m) ℝ n ρ).symm

theorem powerSum_eq_aeval {m : ℕ} (ρ : Fin m → ℝ) (r : ℕ) :
    ∑ j, ρ j ^ r = MvPolynomial.aeval ρ (MvPolynomial.psum (Fin m) ℝ r) := by
  simp [MvPolynomial.psum]

/-- **Newton's identities** for a real root family, from `MvPolynomial.psum_eq_mul_esymm_sub_sum`
by evaluation. -/
theorem powerSum_newton {m : ℕ} (ρ : Fin m → ℝ) {r : ℕ} (hr : 0 < r) :
    ∑ j, ρ j ^ r
      = (-1) ^ (r + 1) * r * esymmRoots ρ r
        - ∑ a ∈ {a ∈ Finset.HasAntidiagonal.antidiagonal r | a.1 ∈ Set.Ioo 0 r},
            (-1) ^ a.1 * esymmRoots ρ a.1 * ∑ j, ρ j ^ a.2 := by
  have h := congrArg (MvPolynomial.aeval ρ) (MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin m) ℝ r hr)
  simp only [map_sub, map_mul, map_pow, map_neg, map_one, map_natCast, map_sum] at h
  rw [powerSum_eq_aeval, h]
  simp_rw [← esymmRoots_eq_aeval, ← powerSum_eq_aeval]

/-- The index set of Newton's identity, reparametrized by its first coordinate. -/
private theorem filter_antidiagonal_eq_image (r : ℕ) :
    {a ∈ Finset.HasAntidiagonal.antidiagonal r | a.1 ∈ Set.Ioo 0 r}
      = (Finset.Ico 1 r).image (fun i => (i, r - i)) := by
  ext ⟨p, q⟩
  simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal, Set.mem_Ioo,
    Finset.mem_image,
    Finset.mem_Ico, Prod.mk.injEq]
  constructor
  · rintro ⟨hpq, hp0, hpr⟩
    exact ⟨p, ⟨hp0, hpr⟩, rfl, by omega⟩
  · rintro ⟨i, ⟨hi1, hir⟩, rfl, rfl⟩
    exact ⟨by omega, by omega, by omega⟩

/-- Newton's identities with the summation index run over `Finset.Ico 1 r`. -/
theorem powerSum_newton_Ico {m : ℕ} (ρ : Fin m → ℝ) {r : ℕ} (hr : 0 < r) :
    ∑ j, ρ j ^ r
      = (-1) ^ (r + 1) * r * esymmRoots ρ r
        - ∑ i ∈ Finset.Ico 1 r, (-1) ^ i * esymmRoots ρ i * ∑ j, ρ j ^ (r - i) := by
  rw [powerSum_newton ρ hr, filter_antidiagonal_eq_image r,
    Finset.sum_image (by rintro x _ y _ h; exact (Prod.mk.injEq _ _ _ _ ▸ h).1)]

/-! ## The coefficients of the monic polynomial carrying the roots -/

/-- The monic polynomial whose root family is `ρ`. -/
noncomputable def rootPoly {m : ℕ} (ρ : Fin m → ℝ) : ℝ[X] :=
  ∏ j, (Polynomial.X - Polynomial.C (ρ j))

theorem rootPoly_eq_multiset_prod {m : ℕ} (ρ : Fin m → ℝ) :
    rootPoly ρ
      = ((((Finset.univ : Finset (Fin m)).val.map ρ)).map
          fun t => Polynomial.X - Polynomial.C t).prod := by
  rw [rootPoly, Finset.prod, Multiset.map_map]
  rfl

theorem card_map_univ {m : ℕ} (ρ : Fin m → ℝ) :
    Multiset.card ((Finset.univ : Finset (Fin m)).val.map ρ) = m := by
  simp

/-- **Vieta.**  The elementary symmetric functions of the roots are the coefficients of
`rootPoly`, up to sign. -/
theorem coeff_rootPoly {m : ℕ} (ρ : Fin m → ℝ) {i : ℕ} (hi : i ≤ m) :
    (rootPoly ρ).coeff (m - i) = (-1) ^ i * esymmRoots ρ i := by
  have hcard := card_map_univ ρ
  have hle : m - i ≤ Multiset.card ((Finset.univ : Finset (Fin m)).val.map ρ) := by omega
  have h := Multiset.prod_X_sub_C_coeff ((Finset.univ : Finset (Fin m)).val.map ρ) hle
  rw [rootPoly_eq_multiset_prod, h, hcard]
  have hmi : m - (m - i) = i := by omega
  rw [hmi]
  rfl

theorem esymmRoots_eq_coeff {m : ℕ} (ρ : Fin m → ℝ) {i : ℕ} (hi : i ≤ m) :
    esymmRoots ρ i = (-1) ^ i * (rootPoly ρ).coeff (m - i) := by
  rw [coeff_rootPoly ρ hi, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  norm_num

/-- **Newton's identities in the coefficients.**  For a real root family `ρ` of size `m` and
`0 < r ≤ m`, the `r`-th power sum is determined by the coefficients of the monic polynomial
`rootPoly ρ` and the lower power sums, with every sign absorbed:

`p_r = -r · c_{m-r} - ∑_{0 < i < r} c_{m-i} · p_{r-i}`,  `c_j = (rootPoly ρ).coeff j`.

This is the bridge from Mathlib's `MvPolynomial.psum_eq_mul_esymm_sub_sum` to the coefficients
of the polynomial whose zeros the paper's empirical measures charge. -/
theorem powerSum_eq_coeff_newton {m : ℕ} (ρ : Fin m → ℝ) {r : ℕ} (hr : 0 < r) (hrm : r ≤ m) :
    ∑ j, ρ j ^ r
      = -(r : ℝ) * (rootPoly ρ).coeff (m - r)
        - ∑ i ∈ Finset.Ico 1 r, (rootPoly ρ).coeff (m - i) * ∑ j, ρ j ^ (r - i) := by
  have hsq : ∀ i : ℕ, ((-1 : ℝ)) ^ i * ((-1 : ℝ)) ^ i = 1 := fun i => by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hodd : ((-1 : ℝ)) ^ (r + 1) * ((-1 : ℝ)) ^ r = -1 := by
    rw [← pow_add, show r + 1 + r = 2 * r + 1 by ring, pow_succ, pow_mul]
    norm_num
  rw [powerSum_newton_Ico ρ hr, esymmRoots_eq_coeff ρ hrm]
  congr 1
  · have hrw : ((-1 : ℝ)) ^ (r + 1) * (r : ℝ) * (((-1 : ℝ)) ^ r * (rootPoly ρ).coeff (m - r))
        = (((-1 : ℝ)) ^ (r + 1) * ((-1 : ℝ)) ^ r) * ((r : ℝ) * (rootPoly ρ).coeff (m - r)) := by
      ring
    rw [hrw, hodd]
    ring
  · refine Finset.sum_congr rfl fun i hi => ?_
    have him : i ≤ m := by
      rw [Finset.mem_Ico] at hi; omega
    rw [esymmRoots_eq_coeff ρ him,
      show ((-1 : ℝ)) ^ i * (((-1 : ℝ)) ^ i * (rootPoly ρ).coeff (m - i)) * ∑ j, ρ j ^ (r - i)
        = (((-1 : ℝ)) ^ i * ((-1 : ℝ)) ^ i)
            * ((rootPoly ρ).coeff (m - i) * ∑ j, ρ j ^ (r - i)) by ring,
      hsq i, one_mul]

/-- The same recursion on the moments of the empirical root measure of `thm:riesz`.  Only the
inhomogeneous term `m⁻¹ · r · c_{m-r}` carries a factor `m⁻¹`; the recursion coefficients are the
coefficients of `rootPoly ρ` themselves. -/
theorem integral_pow_empirical_eq_coeff_newton {m : ℕ} (ρ : Fin m → ℝ) {r : ℕ} (hr : 0 < r)
    (hrm : r ≤ m) :
    ∫ x, x ^ r ∂(empirical ρ)
      = (m : ℝ)⁻¹ * (-(r : ℝ) * (rootPoly ρ).coeff (m - r))
        - ∑ i ∈ Finset.Ico 1 r,
            (rootPoly ρ).coeff (m - i) * ∫ x, x ^ (r - i) ∂(empirical ρ) := by
  rw [integral_pow_empirical ρ r, powerSum_eq_coeff_newton ρ hr hrm, mul_sub, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_pow_empirical ρ (r - i)]
  ring

/-! ## Collapsing spectra: the terminal rank -/

/-- A root family with every member at the same point has the Dirac measure there. -/
theorem empirical_const {m : ℕ} (hm : m ≠ 0) (c : ℝ) :
    empirical (fun _ : Fin m => c) = Measure.dirac c := by
  ext s hs
  rw [empirical_apply _ hs, Measure.dirac_apply' _ hs]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast hm) (by simp), one_mul]

/-- A polynomial that is a nonzero constant times a single linear factor to a power has every
root at that point.  This is what turns `eq:terminal-general` — where `𝒟_{n,R}` is a constant
times `p^b` times a power of an affine factor — into a constant root family. -/
theorem eq_of_isRoot_pow {N : ℕ} {K c : ℝ} (hK : K ≠ 0) {P : ℝ[X]}
    (hP : P = Polynomial.C K * (Polynomial.X - Polynomial.C c) ^ N)
    {ι : Type*} {ρ : ι → ℝ} (hρ : ∀ j, P.IsRoot (ρ j)) (j : ι) : ρ j = c := by
  have h := hρ j
  rw [hP] at h
  simp only [Polynomial.IsRoot, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_X, mul_eq_zero] at h
  rcases h.resolve_left hK with h'
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp at h'
  · have := pow_eq_zero_iff (n := N) (by omega) |>.mp h'
    linarith [sub_eq_zero.mp this]

/-- **`eq:weak-exterior` on a collapsing spectrum.**  If for each `n` every rank-`k` zero sits at
one point `c n`, and `c n → c₀`, then the empirical zero measures converge weakly to the Dirac
mass at `c₀`.  At the terminal rank `k = R` this is unconditional: `eq:terminal-general` puts
every zero of `P_{n,R}` at `0` when `a > b`, at `1` when `b > a`, and at
`p_* = B_*/(A_*+B_*)` when `a = b = R` with `R` odd (`eq:balanced-collapse`), so `c n` is
constant and the limit is the `δ_0`, `δ_1`, `δ_{p_*}` of `cor:atomic-compactification`. -/
theorem tendsto_empirical_dirac_of_const {m : ℕ → ℕ} {ρ : ∀ n, Fin (m n) → ℝ}
    {μs : ℕ → ProbabilityMeasure ℝ} {c : ℕ → ℝ} {c₀ : ℝ}
    (hemp : ∀ n, (μs n : Measure ℝ) = empirical (ρ n)) (hm : ∀ n, m n ≠ 0)
    (hconst : ∀ n j, ρ n j = c n) (hc : ∀ n, c n ∈ Set.Icc (0 : ℝ) 1)
    (hc₀ : c₀ ∈ Set.Icc (0 : ℝ) 1) (hlim : Tendsto c atTop (𝓝 c₀)) :
    Tendsto μs atTop (𝓝 (⟨Measure.dirac c₀, inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  refine tendsto_empirical_of_tendsto_powerSum hemp (fun n j => by rw [hconst n j]; exact hc n)
    (dirac_measure_compl_eq_zero hc₀) fun k => ?_
  have hval : ∀ n, (m n : ℝ)⁻¹ * ∑ j, ρ n j ^ k = c n ^ k := by
    intro n
    simp only [hconst n, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (hm n)), one_mul]
  have hrhs : ∫ x, x ^ k ∂(Measure.dirac c₀) = c₀ ^ k := integral_dirac _ _
  simp only [ProbabilityMeasure.coe_mk, hrhs, hval]
  exact hlim.pow k

/-- **`eq:weak-exterior` at the terminal rank, from the factorization.**  If for every `n` the
rank-`k` polynomial is a nonzero constant times `(X - C c)^{m n}` — which is what
`eq:terminal-general` gives at `k = R` in each of the three cases of `thm:terminal-rank`, with
`c = 0` for `a > b`, `c = 1` for `b > a`, and `c = p_*` for `a = b = R` with `R` odd
(`eq:balanced-collapse`) — then the empirical zero measures converge weakly to `δ_c`.  No
hypothesis beyond the factorization. -/
theorem tendsto_empirical_dirac_of_factorization {m : ℕ → ℕ} {ρ : ∀ n, Fin (m n) → ℝ}
    {μs : ℕ → ProbabilityMeasure ℝ} {P : ℕ → ℝ[X]} {K : ℕ → ℝ} {c : ℝ}
    (hemp : ∀ n, (μs n : Measure ℝ) = empirical (ρ n)) (hm : ∀ n, m n ≠ 0) (hK : ∀ n, K n ≠ 0)
    (hfac : ∀ n, P n = Polynomial.C (K n) * (Polynomial.X - Polynomial.C c) ^ (m n))
    (hρ : ∀ n j, (P n).IsRoot (ρ n j)) (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto μs atTop (𝓝 (⟨Measure.dirac c, inferInstance⟩ : ProbabilityMeasure ℝ)) :=
  tendsto_empirical_dirac_of_const hemp hm
    (fun n j => eq_of_isRoot_pow (hK n) (hfac n) (hρ n) j) (fun _ => hc) hc tendsto_const_nhds

/-! ## The atomic rational limit

`eq:app-full-factor` splits the rank-`k` zero family below the terminal rank into `δ_0(n,k)`
copies of `0`, `δ_1(n,k)` copies of `1` and the `m_{n,k}` zeros of the residual polynomial
`\what{𝒟}_{n,k}`, and `prop:app-atomic-masses` sends the three normalized counts to `θ_0`, `θ_1`
and `ω_k`.  The two empirical measures of `prop:app-L1-rational` are therefore related by the
mixture `eq:atomic-measure`, and each of the two weak convergences forces the other. -/

/-- **`eq:atomic-measure`.**  The two endpoint atoms and the continuous part. -/
noncomputable def atomicMix (θ₀ θ₁ ω : ℝ) (ν : Measure ℝ) : Measure ℝ :=
  ENNReal.ofReal θ₀ • Measure.dirac 0 + ENNReal.ofReal θ₁ • Measure.dirac 1
    + ENNReal.ofReal ω • ν

theorem atomicMix_univ {θ₀ θ₁ ω : ℝ} (h0 : 0 ≤ θ₀) (h1 : 0 ≤ θ₁) (hω : 0 ≤ ω)
    (hsum : θ₀ + θ₁ + ω = 1) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    atomicMix θ₀ θ₁ ω ν Set.univ = 1 := by
  simp only [atomicMix, Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ,
    mul_one]
  rw [← ENNReal.ofReal_add h0 h1, ← ENNReal.ofReal_add (by linarith) hω, hsum,
    ENNReal.ofReal_one]

theorem isProbabilityMeasure_atomicMix {θ₀ θ₁ ω : ℝ} (h0 : 0 ≤ θ₀) (h1 : 0 ≤ θ₁) (hω : 0 ≤ ω)
    (hsum : θ₀ + θ₁ + ω = 1) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (atomicMix θ₀ θ₁ ω ν) :=
  ⟨atomicMix_univ h0 h1 hω hsum ν⟩

theorem atomicMix_compl_eq_zero {θ₀ θ₁ ω : ℝ} {ν : Measure ℝ}
    (hν : ν (Set.Icc (0 : ℝ) 1)ᶜ = 0) :
    atomicMix θ₀ θ₁ ω ν (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
  have hd0 : (Measure.dirac (0 : ℝ)) (Set.Icc (0 : ℝ) 1)ᶜ = 0 :=
    dirac_measure_compl_eq_zero ⟨le_rfl, zero_le_one⟩
  have hd1 : (Measure.dirac (1 : ℝ)) (Set.Icc (0 : ℝ) 1)ᶜ = 0 :=
    dirac_measure_compl_eq_zero ⟨zero_le_one, le_rfl⟩
  simp [atomicMix, Measure.add_apply, Measure.smul_apply, hd0, hd1, hν]

/-- The moments of `eq:atomic-measure`: the atom at `0` contributes only to the mass, the atom at
`1` contributes its weight to every moment. -/
theorem integral_pow_atomicMix {θ₀ θ₁ ω : ℝ} (h0 : 0 ≤ θ₀) (h1 : 0 ≤ θ₁) (hω : 0 ≤ ω)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : ν (Set.Icc (0 : ℝ) 1)ᶜ = 0) (r : ℕ) :
    ∫ x, x ^ r ∂(atomicMix θ₀ θ₁ ω ν) = θ₀ * (0 : ℝ) ^ r + θ₁ + ω * ∫ x, x ^ r ∂ν := by
  have hd0 : (Measure.dirac (0 : ℝ)) (Set.Icc (0 : ℝ) 1)ᶜ = 0 :=
    dirac_measure_compl_eq_zero ⟨le_rfl, zero_le_one⟩
  have hd1 : (Measure.dirac (1 : ℝ)) (Set.Icc (0 : ℝ) 1)ᶜ = 0 :=
    dirac_measure_compl_eq_zero ⟨zero_le_one, le_rfl⟩
  have hcont : Continuous fun x : ℝ => x ^ r := by fun_prop
  have i0 : Integrable (fun x : ℝ => x ^ r) (ENNReal.ofReal θ₀ • Measure.dirac (0 : ℝ)) :=
    (integrable_of_measure_compl_eq_zero hd0 hcont).smul_measure ENNReal.ofReal_ne_top
  have i1 : Integrable (fun x : ℝ => x ^ r) (ENNReal.ofReal θ₁ • Measure.dirac (1 : ℝ)) :=
    (integrable_of_measure_compl_eq_zero hd1 hcont).smul_measure ENNReal.ofReal_ne_top
  have i2 : Integrable (fun x : ℝ => x ^ r) (ENNReal.ofReal ω • ν) :=
    (integrable_of_measure_compl_eq_zero hν hcont).smul_measure ENNReal.ofReal_ne_top
  rw [atomicMix, integral_add_measure (i0.add_measure i1) i2, integral_add_measure i0 i1,
    integral_smul_measure, integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal h0, ENNReal.toReal_ofReal h1, ENNReal.toReal_ofReal hω,
    integral_dirac, integral_dirac]
  simp [smul_eq_mul]

/-! ### The finite-`n` split of the root family -/

/-- Two disjoint index sets and their complement exhaust the family. -/
theorem card_endpoint_split {N : ℕ} (s t : Finset (Fin N)) (hst : Disjoint s t) :
    N = s.card + t.card + ((s ∪ t)ᶜ).card := by
  classical
  have hcompl := Finset.card_compl (s ∪ t)
  have hun : (s ∪ t).card = s.card + t.card := Finset.card_union_of_disjoint hst
  have hle : (s ∪ t).card ≤ N := by
    simpa using Finset.card_le_univ (s ∪ t)
  simp only [Fintype.card_fin, hun] at hcompl hle
  omega

/-- **`eq:app-full-factor` on power sums.**  The structural zeros at `0` contribute nothing to a
power sum of positive order and those at `1` contribute one each, so a positive power sum of the
full rank-`k` family is `δ_1(n,k)` plus the power sum of the residual family. -/
theorem powerSum_endpoint_split {N : ℕ} (ρ : Fin N → ℝ) (s t : Finset (Fin N))
    (hs : ∀ j ∈ s, ρ j = 0) (ht : ∀ j ∈ t, ρ j = 1) (hst : Disjoint s t) {r : ℕ} (hr : 0 < r) :
    ∑ j, ρ j ^ r = (t.card : ℝ) + ∑ j ∈ (s ∪ t)ᶜ, ρ j ^ r := by
  classical
  rw [← Finset.sum_compl_add_sum (s ∪ t) (fun j => ρ j ^ r), Finset.sum_union hst]
  have h1 : ∑ j ∈ s, ρ j ^ r = 0 :=
    Finset.sum_eq_zero fun j hj => by rw [hs j hj, zero_pow hr.ne']
  have h2 : ∑ j ∈ t, ρ j ^ r = (t.card : ℝ) := by
    rw [Finset.sum_congr rfl fun j hj => by rw [ht j hj, one_pow], Finset.sum_const,
      nsmul_eq_mul, mul_one]
  rw [h1, h2]
  ring

/-- The same with the residual family listed by an injection, which is the form the transfer
theorems below consume. -/
theorem powerSum_endpoint_split_enum {N mres : ℕ} (ρ : Fin N → ℝ) (s t : Finset (Fin N))
    (hs : ∀ j ∈ s, ρ j = 0) (ht : ∀ j ∈ t, ρ j = 1) (hst : Disjoint s t)
    (g : Fin mres → Fin N) (hg : Function.Injective g) (hgmem : ∀ i, g i ∈ (s ∪ t)ᶜ)
    (hgcard : mres = ((s ∪ t)ᶜ).card) {r : ℕ} (hr : 0 < r) :
    ∑ j, ρ j ^ r = (t.card : ℝ) + ∑ i, ρ (g i) ^ r := by
  classical
  have himg : (Finset.univ.image g) = (s ∪ t)ᶜ := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      exact hgmem i
    · rw [Finset.card_image_of_injective _ hg, Finset.card_univ, Fintype.card_fin, hgcard]
  have hsum : ∑ i, ρ (g i) ^ r = ∑ j ∈ (s ∪ t)ᶜ, ρ j ^ r := by
    rw [← himg, Finset.sum_image fun x _ y _ h => hg h]
  rw [hsum]
  exact powerSum_endpoint_split ρ s t hs ht hst hr

/-! ### The transfer between the two empirical measures -/

section Atomic

variable {m mres d₀ d₁ : ℕ → ℕ} {ρ : ∀ n, Fin (m n) → ℝ} {σ : ∀ n, Fin (mres n) → ℝ}
  {μs νs : ℕ → ProbabilityMeasure ℝ} {θ₀ θ₁ ω : ℝ}

/-- The three normalized counts sum to one at every `n`, so their limits sum to one. -/
theorem mass_sum_eq_one (hcard : ∀ n, m n = d₀ n + d₁ n + mres n) (hm : ∀ n, m n ≠ 0)
    (h0 : Tendsto (fun n => (d₀ n : ℝ) / (m n : ℝ)) atTop (𝓝 θ₀))
    (h1 : Tendsto (fun n => (d₁ n : ℝ) / (m n : ℝ)) atTop (𝓝 θ₁))
    (hω : Tendsto (fun n => (mres n : ℝ) / (m n : ℝ)) atTop (𝓝 ω)) :
    θ₀ + θ₁ + ω = 1 := by
  have hconst : ∀ n,
      (d₀ n : ℝ) / (m n : ℝ) + (d₁ n : ℝ) / (m n : ℝ) + (mres n : ℝ) / (m n : ℝ) = 1 := by
    intro n
    have hmn : (m n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hm n)
    field_simp
    exact_mod_cast (hcard n).symm
  exact tendsto_nhds_unique ((tendsto_congr hconst).mp ((h0.add h1).add hω)) tendsto_const_nhds

theorem mass_nonneg {f : ℕ → ℕ} {c : ℝ}
    (h : Tendsto (fun n => (f n : ℝ) / (m n : ℝ)) atTop (𝓝 c)) : 0 ≤ c :=
  ge_of_tendsto h (Eventually.of_forall fun n => by positivity)

/-- The moment identity behind `prop:app-L1-rational`, at every finite `n`. -/
theorem moment_transfer
    (hsplit : ∀ n r, 0 < r → ∑ j, ρ n j ^ r = (d₁ n : ℝ) + ∑ j, σ n j ^ r)
    (hm : ∀ n, m n ≠ 0) (hmres : ∀ n, mres n ≠ 0) {r : ℕ} (hr : 0 < r) (n : ℕ) :
    (m n : ℝ)⁻¹ * ∑ j, ρ n j ^ r
      = (d₁ n : ℝ) / (m n : ℝ)
        + ((mres n : ℝ) / (m n : ℝ)) * ((mres n : ℝ)⁻¹ * ∑ j, σ n j ^ r) := by
  have hmn : (m n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hm n)
  have hmr : (mres n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hmres n)
  rw [hsplit n r hr]
  field_simp

/-- **`prop:app-L1-rational`, the residual-to-full direction, with `eq:atomic-measure`.**  Given
the finite-`n` split of the rank-`k` zeros and the three mass limits of
`prop:app-atomic-masses`, weak convergence of the residual measures `ν_{n,k}` carries weak
convergence of the full measures `μ_{n,k}`, and identifies the limit as the mixture
`eq:atomic-measure`.

No analytic input is used: the split is `eq:app-full-factor` read on power sums, and the limit is
taken through `WeakLimit`'s moment criterion. -/
theorem exists_tendsto_empirical_atomicMix
    (hemp : ∀ n, (μs n : Measure ℝ) = empirical (ρ n))
    (hnemp : ∀ n, (νs n : Measure ℝ) = empirical (σ n))
    (hcard : ∀ n, m n = d₀ n + d₁ n + mres n)
    (hsplit : ∀ n r, 0 < r → ∑ j, ρ n j ^ r = (d₁ n : ℝ) + ∑ j, σ n j ^ r)
    (hm : ∀ n, m n ≠ 0) (hmres : ∀ n, mres n ≠ 0)
    (hroot : ∀ n j, ρ n j ∈ Set.Icc (0 : ℝ) 1) (hres : ∀ n j, σ n j ∈ Set.Icc (0 : ℝ) 1)
    (h0 : Tendsto (fun n => (d₀ n : ℝ) / (m n : ℝ)) atTop (𝓝 θ₀))
    (h1 : Tendsto (fun n => (d₁ n : ℝ) / (m n : ℝ)) atTop (𝓝 θ₁))
    (hω : Tendsto (fun n => (mres n : ℝ) / (m n : ℝ)) atTop (𝓝 ω))
    {ν : ProbabilityMeasure ℝ} (hν : (ν : Measure ℝ) (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (hlim : Tendsto νs atTop (𝓝 ν)) :
    ∃ μ : ProbabilityMeasure ℝ, (μ : Measure ℝ) = atomicMix θ₀ θ₁ ω (ν : Measure ℝ) ∧
      (μ : Measure ℝ) (Set.Icc (0 : ℝ) 1)ᶜ = 0 ∧ Tendsto μs atTop (𝓝 μ) := by
  have hsum := mass_sum_eq_one hcard hm h0 h1 hω
  have hn0 : 0 ≤ θ₀ := mass_nonneg h0
  have hn1 : 0 ≤ θ₁ := mass_nonneg h1
  have hnω : 0 ≤ ω := mass_nonneg hω
  have hpm := isProbabilityMeasure_atomicMix hn0 hn1 hnω hsum (ν : Measure ℝ)
  have hcompl := atomicMix_compl_eq_zero (θ₀ := θ₀) (θ₁ := θ₁) (ω := ω) hν
  refine ⟨⟨atomicMix θ₀ θ₁ ω (ν : Measure ℝ), hpm⟩, rfl, hcompl, ?_⟩
  have hνconc : ∀ n, (νs n : Measure ℝ) (Set.Icc (0 : ℝ) 1)ᶜ = 0 := fun n => by
    rw [hnemp n]; exact empirical_compl_eq_zero measurableSet_Icc (hres n)
  refine tendsto_empirical_of_tendsto_powerSum hemp hroot (by simpa using hcompl) fun r => ?_
  have hmom : ∫ x, x ^ r ∂(atomicMix θ₀ θ₁ ω (ν : Measure ℝ))
      = θ₀ * (0 : ℝ) ^ r + θ₁ + ω * ∫ x, x ^ r ∂(ν : Measure ℝ) :=
    integral_pow_atomicMix hn0 hn1 hnω hν r
  simp only [ProbabilityMeasure.coe_mk, hmom]
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have hone : ∀ n, (m n : ℝ)⁻¹ * ∑ _j : Fin (m n), (1 : ℝ) = 1 := by
      intro n
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (hm n))]
    simp only [pow_zero, hone]
    have hint1 : ∫ _x : ℝ, (1 : ℝ) ∂(ν : Measure ℝ) = 1 := by simp
    have : θ₀ * (1 : ℝ) + θ₁ + ω * ∫ _x : ℝ, (1 : ℝ) ∂(ν : Measure ℝ) = 1 := by
      rw [hint1]; linarith
    rw [this]
    exact tendsto_const_nhds
  · have hzero : (0 : ℝ) ^ r = 0 := zero_pow hr.ne'
    have hY : Tendsto (fun n => (mres n : ℝ)⁻¹ * ∑ j, σ n j ^ r) atTop
        (𝓝 (∫ x, x ^ r ∂(ν : Measure ℝ))) := by
      have := tendsto_integral_of_tendsto (a := 0) (b := 1) zero_le_one hνconc hν hlim
        (g := fun x : ℝ => x ^ r) (by fun_prop)
      simpa only [hnemp, integral_pow_empirical] using this
    simp only [hzero, mul_zero, zero_add]
    exact (tendsto_congr (moment_transfer hsplit hm hmres hr)).mpr (h1.add (hω.mul hY))

/-- **`prop:app-L1-rational`, the full-to-residual direction.**  This is the proposition's second
conclusion: given the first, `μ_{n,k} ⇒ μ_{f,k}`, the residual measures converge weakly to a
probability measure on the unit interval and `eq:atomic-measure` holds, so
`μ_{f,k}^{cont} = ω_k⁻¹(μ_{f,k} - θ_0δ_0 - θ_1δ_1)`.

The hypothesis `mres n ≠ 0` is the proposition's `m_{n,k} > 0`, which `ω_k > 0` supplies for all
large `n` (`RationalOrders.omega_pos`); the statement is applied to that tail. -/
theorem exists_tendsto_residual_of_tendsto
    (hemp : ∀ n, (μs n : Measure ℝ) = empirical (ρ n))
    (hnemp : ∀ n, (νs n : Measure ℝ) = empirical (σ n))
    (hcard : ∀ n, m n = d₀ n + d₁ n + mres n)
    (hsplit : ∀ n r, 0 < r → ∑ j, ρ n j ^ r = (d₁ n : ℝ) + ∑ j, σ n j ^ r)
    (hm : ∀ n, m n ≠ 0) (hmres : ∀ n, mres n ≠ 0)
    (hroot : ∀ n j, ρ n j ∈ Set.Icc (0 : ℝ) 1) (hres : ∀ n j, σ n j ∈ Set.Icc (0 : ℝ) 1)
    (h0 : Tendsto (fun n => (d₀ n : ℝ) / (m n : ℝ)) atTop (𝓝 θ₀))
    (h1 : Tendsto (fun n => (d₁ n : ℝ) / (m n : ℝ)) atTop (𝓝 θ₁))
    (hω : Tendsto (fun n => (mres n : ℝ) / (m n : ℝ)) atTop (𝓝 ω)) (hωpos : 0 < ω)
    {μ : ProbabilityMeasure ℝ} (hμ : (μ : Measure ℝ) (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (hlim : Tendsto μs atTop (𝓝 μ)) :
    ∃ ν : ProbabilityMeasure ℝ, (ν : Measure ℝ) (Set.Icc (0 : ℝ) 1)ᶜ = 0 ∧
      Tendsto νs atTop (𝓝 ν) ∧ (μ : Measure ℝ) = atomicMix θ₀ θ₁ ω (ν : Measure ℝ) := by
  have hμconc : ∀ n, (μs n : Measure ℝ) (Set.Icc (0 : ℝ) 1)ᶜ = 0 := fun n => by
    rw [hemp n]; exact empirical_compl_eq_zero measurableSet_Icc (hroot n)
  have hpow : ∀ r : ℕ, ∃ c : ℝ,
      Tendsto (fun n => (mres n : ℝ)⁻¹ * ∑ j, σ n j ^ r) atTop (𝓝 c) := by
    intro r
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · refine ⟨1, ?_⟩
      have hone : ∀ n, (mres n : ℝ)⁻¹ * ∑ _j : Fin (mres n), (1 : ℝ) = 1 := by
        intro n
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (hmres n))]
      simp only [pow_zero, hone]
      exact tendsto_const_nhds
    · have hX : Tendsto (fun n => (m n : ℝ)⁻¹ * ∑ j, ρ n j ^ r) atTop
          (𝓝 (∫ x, x ^ r ∂(μ : Measure ℝ))) := by
        have := tendsto_integral_of_tendsto (a := 0) (b := 1) zero_le_one hμconc hμ hlim
          (g := fun x : ℝ => x ^ r) (by fun_prop)
        simpa only [hemp, integral_pow_empirical] using this
      refine ⟨(∫ x, x ^ r ∂(μ : Measure ℝ) - θ₁) / ω, ?_⟩
      have hsolve : ∀ n, (mres n : ℝ)⁻¹ * ∑ j, σ n j ^ r
          = ((m n : ℝ)⁻¹ * ∑ j, ρ n j ^ r - (d₁ n : ℝ) / (m n : ℝ))
              / ((mres n : ℝ) / (m n : ℝ)) := by
        intro n
        have hmn : (0 : ℝ) < (m n : ℝ) := by
          exact_mod_cast Nat.pos_of_ne_zero (hm n)
        have hmr : (0 : ℝ) < (mres n : ℝ) := by
          exact_mod_cast Nat.pos_of_ne_zero (hmres n)
        rw [moment_transfer hsplit hm hmres hr n]
        field_simp
        ring
      exact (tendsto_congr hsolve).mpr ((hX.sub h1).div hω (ne_of_gt hωpos))
  obtain ⟨ν, hν, hνlim⟩ := exists_tendsto_empirical_of_tendsto_powerSum hnemp hres hpow
  obtain ⟨μ', hμ'eq, -, hμ'lim⟩ := exists_tendsto_empirical_atomicMix hemp hnemp hcard hsplit
    hm hmres hroot hres h0 h1 hω hν hνlim
  refine ⟨ν, hν, hνlim, ?_⟩
  rw [tendsto_nhds_unique hlim hμ'lim, hμ'eq]

/-- **`prop:app-L1-rational` on the stratum where the first parameter count dominates.**  For
`b < k < a` the three mass limits of `prop:app-atomic-masses` are already in the tree —
`RationalOrders.tendsto_delta0_density`, `RationalOrders.tendsto_delta1_density_zero`,
`RationalOrders.residualDeg_density_of_lt` and `RationalOrders.omega_pos` — so the only
remaining input is the first conclusion of the proposition, `μ_{n,k} ⇒ μ_{f,k}`.  Given it, the
residual measures converge weakly and `eq:atomic-measure` holds with `θ_0 = (k-b)/(a-b)`,
`θ_1 = 0` and `ω_k = 1 - (k-b)/(a-b) > 0`. -/
theorem exists_tendsto_residual_rational {k a b : ℕ} (hba : b < a) (hbk : b < k) (hka : k < a)
    (hemp : ∀ n, (μs n : Measure ℝ) = empirical (ρ n))
    (hnemp : ∀ n, (νs n : Measure ℝ) = empirical (σ n))
    (hcard : ∀ n, m n = d₀ n + d₁ n + mres n)
    (hsplit : ∀ n r, 0 < r → ∑ j, ρ n j ^ r = (d₁ n : ℝ) + ∑ j, σ n j ^ r)
    (hm : ∀ n, m n ≠ 0) (hmres : ∀ n, mres n ≠ 0)
    (hroot : ∀ n j, ρ n j ∈ Set.Icc (0 : ℝ) 1) (hres : ∀ n j, σ n j ∈ Set.Icc (0 : ℝ) 1)
    (hmval : ∀ n, (m n : ℝ) = (n : ℝ) - k)
    (hd0 : ∀ n, (d₀ n : ℝ) = (Packing.delta0 n k a b : ℝ)) (hd1 : ∀ n, d₁ n = 0)
    (hmresval : ∀ n, (mres n : ℝ) = (RationalOrders.residualDeg n k a b : ℝ))
    {μ : ProbabilityMeasure ℝ} (hμ : (μ : Measure ℝ) (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (hlim : Tendsto μs atTop (𝓝 μ)) :
    ∃ ν : ProbabilityMeasure ℝ, (ν : Measure ℝ) (Set.Icc (0 : ℝ) 1)ᶜ = 0 ∧
      Tendsto νs atTop (𝓝 ν) ∧ (μ : Measure ℝ)
        = atomicMix (((k : ℝ) - b) / ((a : ℝ) - b)) 0
            (1 - ((k : ℝ) - b) / ((a : ℝ) - b)) (ν : Measure ℝ) := by
  have h0 : Tendsto (fun n => (d₀ n : ℝ) / (m n : ℝ)) atTop
      (𝓝 (((k : ℝ) - b) / ((a : ℝ) - b))) :=
    (RationalOrders.tendsto_delta0_density hba hbk).congr fun n => by rw [hd0 n, hmval n]
  have h1 : Tendsto (fun n => (d₁ n : ℝ) / (m n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun n => by rw [hd1 n]; simp
  have hω : Tendsto (fun n => (mres n : ℝ) / (m n : ℝ)) atTop
      (𝓝 (1 - ((k : ℝ) - b) / ((a : ℝ) - b))) :=
    (RationalOrders.residualDeg_density_of_lt hba hbk).congr fun n => by
      rw [hmresval n, hmval n]
  exact exists_tendsto_residual_of_tendsto hemp hnemp hcard hsplit hm hmres hroot hres h0 h1 hω
    (RationalOrders.omega_pos hba hka) hμ hlim

/-! ### Non-vacuity -/

/-- The hypothesis bundle of `exists_tendsto_residual_of_tendsto` is satisfiable, with a genuine
endpoint atom and a strictly positive residual mass, so it is not a disguised contradiction that
would discharge everything downstream: `n+1` zeros at `1` and `n+1` at `1/2`, giving
`θ_0 = 0`, `θ_1 = 1/2` and `ω = 1/2`. -/
theorem exists_tendsto_residual_nonvacuous :
    ∃ (m mres d₀ d₁ : ℕ → ℕ) (ρ : ∀ n, Fin (m n) → ℝ) (σ : ∀ n, Fin (mres n) → ℝ)
      (μs νs : ℕ → ProbabilityMeasure ℝ) (θ₀ θ₁ ω : ℝ) (μ : ProbabilityMeasure ℝ),
      (∀ n, (μs n : Measure ℝ) = empirical (ρ n)) ∧
      (∀ n, (νs n : Measure ℝ) = empirical (σ n)) ∧
      (∀ n, m n = d₀ n + d₁ n + mres n) ∧
      (∀ n r, 0 < r → ∑ j, ρ n j ^ r = (d₁ n : ℝ) + ∑ j, σ n j ^ r) ∧
      (∀ n, m n ≠ 0) ∧ (∀ n, mres n ≠ 0) ∧
      (∀ n j, ρ n j ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ n j, σ n j ∈ Set.Icc (0 : ℝ) 1) ∧
      Tendsto (fun n => (d₀ n : ℝ) / (m n : ℝ)) atTop (𝓝 θ₀) ∧
      Tendsto (fun n => (d₁ n : ℝ) / (m n : ℝ)) atTop (𝓝 θ₁) ∧
      Tendsto (fun n => (mres n : ℝ) / (m n : ℝ)) atTop (𝓝 ω) ∧ 0 < ω ∧ 0 < θ₁ ∧
      (μ : Measure ℝ) (Set.Icc (0 : ℝ) 1)ᶜ = 0 ∧ Tendsto μs atTop (𝓝 μ) := by
  set P : ∀ n : ℕ, Fin ((n + 1) + (n + 1)) → ℝ := fun n =>
    Fin.append (fun _ : Fin (n + 1) => (1 : ℝ)) (fun _ : Fin (n + 1) => (1 / 2 : ℝ)) with hP
  set Q : ∀ n : ℕ, Fin (n + 1) → ℝ := fun _ _ => (1 / 2 : ℝ) with hQ
  have hMne : ∀ n : ℕ, (n + 1) + (n + 1) ≠ 0 := fun n => by omega
  have hRne : ∀ n : ℕ, n + 1 ≠ 0 := fun n => by omega
  have hprobP : ∀ n, IsProbabilityMeasure (empirical (P n)) := fun n =>
    isProbabilityMeasure_empirical (hMne n) _
  have hhalf : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  set μs : ℕ → ProbabilityMeasure ℝ := fun n => ⟨empirical (P n), hprobP n⟩ with hμs
  set νs : ℕ → ProbabilityMeasure ℝ := fun _ => ⟨Measure.dirac (1 / 2 : ℝ), inferInstance⟩
    with hνs
  have hnemp : ∀ n, (νs n : Measure ℝ) = empirical (Q n) := fun n =>
    (empirical_const (hRne n) _).symm
  have hroot : ∀ n j, P n j ∈ Set.Icc (0 : ℝ) 1 := by
    intro n j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [hP]
      rw [Fin.append_left]
      norm_num
    · simp only [hP]
      rw [Fin.append_right]
      norm_num
  have hres : ∀ n j, Q n j ∈ Set.Icc (0 : ℝ) 1 := fun _ _ => hhalf
  have hsplit : ∀ n r, 0 < r → ∑ j, P n j ^ r = ((n + 1 : ℕ) : ℝ) + ∑ j, Q n j ^ r := by
    intro n r _
    rw [Fin.sum_univ_add]
    have hL : ∀ i : Fin (n + 1), P n (Fin.castAdd (n + 1) i) ^ r = (1 : ℝ) := by
      intro i
      simp only [hP]
      rw [Fin.append_left]
      exact one_pow r
    have hR : ∀ i : Fin (n + 1), P n (Fin.natAdd (n + 1) i) ^ r = ((1 : ℝ) / 2) ^ r := by
      intro i
      simp only [hP]
      rw [Fin.append_right]
    rw [Finset.sum_congr rfl fun i _ => hL i, Finset.sum_congr rfl fun i _ => hR i, hQ]
    simp
  have hcardsplit : ∀ n : ℕ, (n + 1) + (n + 1) = 0 + (n + 1) + (n + 1) := fun n => by omega
  have hhalfratio : ∀ n : ℕ, (1 / 2 : ℝ) = ((n + 1 : ℕ) : ℝ) / (((n + 1) + (n + 1) : ℕ) : ℝ) := by
    intro n
    have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  have h0 : Tendsto (fun n : ℕ => ((0 : ℕ) : ℝ) / (((n + 1) + (n + 1) : ℕ) : ℝ)) atTop (𝓝 0) := by
    simp only [Nat.cast_zero, zero_div]
    exact tendsto_const_nhds
  have h1 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) / (((n + 1) + (n + 1) : ℕ) : ℝ)) atTop
      (𝓝 (1 / 2 : ℝ)) := tendsto_const_nhds.congr hhalfratio
  have hνlim : Tendsto νs atTop (𝓝 (νs 0)) := tendsto_const_nhds
  have hν : ((νs 0 : ProbabilityMeasure ℝ) : Measure ℝ) (Set.Icc (0 : ℝ) 1)ᶜ = 0 :=
    dirac_measure_compl_eq_zero hhalf
  obtain ⟨μ, -, hμ, hμlim⟩ := exists_tendsto_empirical_atomicMix (m := fun n => (n + 1) + (n + 1))
    (mres := fun n => n + 1) (d₀ := fun _ => 0) (d₁ := fun n => n + 1) (ρ := P) (σ := Q)
    (μs := μs) (νs := νs) (fun _ => rfl) hnemp hcardsplit hsplit hMne hRne hroot hres h0 h1 h1
    hν hνlim
  exact ⟨fun n => (n + 1) + (n + 1), fun n => n + 1, fun _ => 0, fun n => n + 1, P, Q, μs, νs,
    0, 1 / 2, 1 / 2, μ, fun _ => rfl, hnemp, hcardsplit, hsplit, hMne, hRne, hroot, hres, h0, h1,
    h1, by norm_num, by norm_num, hμ, hμlim⟩

/-! ### The residual potentials -/

/-- `eq:app-potential-L1` for the residual measures of `prop:app-L1-rational`.  Once
`ν_{n,k} ⇒ μ_{f,k}^{cont}`, the logarithmic potentials converge in `L¹(Q)` on every compact
`Q ⊆ ℂ`, the part of `Q` meeting `[0,1]` included, by `LogKernel`. -/
theorem tendsto_integral_abs_logPotential_residual
    (hnemp : ∀ n, (νs n : Measure ℝ) = empirical (σ n))
    (hres : ∀ n j, σ n j ∈ Set.Icc (0 : ℝ) 1)
    {ν : ProbabilityMeasure ℝ} (hν : (ν : Measure ℝ) (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (hlim : Tendsto νs atTop (𝓝 ν)) {Q : Set ℂ} (hQ : IsCompact Q) :
    Tendsto (fun n => ∫ z in Q, |logPotential (νs n) z - logPotential ν z|) atTop (𝓝 0) :=
  tendsto_integral_abs_logPotential_sub
    (fun n => by rw [hnemp n]; exact empirical_compl_eq_zero measurableSet_Icc (hres n)) hν hlim hQ

end Atomic

end PowerSums

end EdreiClass
