# Lean 4 formalization — Exterior inverse laws and sinc-edge hierarchies

Formalizes the closed-form content of
`../shields-2026-exterior-sinc-hierarchies.tex` against Mathlib
(`leanprover/lean4:v4.34.1`, namespace `ExtSinc`).  `lake build` is green.
The elementary, algebraic and local-analytic content of the paper — the sinc edge
profile and its zero lattice, the edge-scale identity, the finite harmonic-sum
identity, the Bessel/neutral constant reductions, the pencil recurrence and the
staircase minor, the rank-one exact identities, Cauchy–Binet and the Andréief
expansion, the analytic Morse lemma, the argument principle and Rouché, the Toda
identity at every rank, the strict Sturm array of `thm:odd-staircase` *with a
witness for its hypotheses*, the whole of §4 (the radial level count at every
radius, the modulus ranks, the first-level isolation, and that every level is
attained infinitely often), `lem:packet-regularization` in full, and the §6
contour machinery — the integral Andréief identity, deformation past a cluster of
simple poles, the `k`-fold residue decomposition, the geometric tail it leaves,
the uniform rate on a compact set and the derivative estimate — is proven with
**no `sorry` and no project-specific `axiom`**.

`ClusterResidue` assembles that machinery into the `k`-fold residue
decomposition of `thm:exterior-cluster` (iii), and `RankOneExterior` remains the
independent rank-one route: it imports only `ResidueDeform` and takes its ML
bound from Mathlib, so `ClusterResidue.cluster_split_rankOne` — the general
decomposition run at `k = 1` — is a cross-check between two derivations that
share nothing past `circleIntegral_deform_of_simplePoles`.

§6 no longer stops at an abstract coefficient sequence.  `TaylorCoeff` and
`PencilCoefficients` identify the contour coefficients with the paper's `B_m(p)`
— algebraically, through the triangular system both satisfy, with no convergence
estimate and no majorant — so `det_staircase_cluster_pencil` states
`thm:exterior-cluster` (iii) on `D_{n,k}(p)` **itself**, and
`exists_det_staircase_cluster_of_level_set` produces the cluster from the level
set alone.  The collision is handled uniformly by `dslope`: the one-packet
evaluation, the one-slot deformation, the subset decomposition and the
residue--Vandermonde weight at any cluster size are each collision-safe, and
`RelativeTail` reconciles the tail's scale with the leading term's.

Every named result of the paper carries a row in the table below.  Three of those
rows are **partial**, and each says in place which half is proved; § What remains
collects them and names what they reduce to.

**The development contains no `sorry` at all**, and declares no `axiom`.
`MathlibGaps` is the inventory of what Mathlib does not supply and where each
substitute is built; it is in the root re-export like any other module.

That does **not** make the paper's main theorem unconditional, though only
`main_edge_sinc` still takes the bundle — one of the ten `main_*`, or one of the
seven counting the three non-vacuity companions as part of the statements they
inhabit.  The edge-scale identity, the zero
lattice and the first edge zero need only positivity of `p_r`, `τ̂_r` and
`f''(τ̂_r)`; `main_endpoint_pos` is stated over the symbol coefficients `d` and
four facts about them, of which two are theorems at `e^t` and one is the paper's
§7 input; and
`main_edge_sinc_of_critical_point` proves the microscopic sinc law from a quadratic
critical point of `f` and an analytic nonvanishing weight, with the Morse coordinate
and the `ε_n` presentation both constructed rather than assumed
(`main_edge_sinc_of_critical_point_nonvacuous` inhabits its hypotheses).  What
remains conditional is the last of those four symbol facts — the confinement of the
parameter zeros below `p_r`, which is §7 `thm:hierarchy`, and which
`SturmEdge.staircase_edge_iff` shows is *equivalent* to the endpoint positivity it
is used to prove, so the §3 Sturm structure cannot supply it — and the passage from the
profile law to `eq:staircase-sinc`, which is the §6 residue decomposition and which
`main_edge_sinc` stands in for by taking `(H : SincInputs)`.  **The perturbation is
no longer part of that gap**: `TrueProfile` constructs `ε_n` for the paper's own
`Φ_n` and bounds it.
Reality of a totally nonnegative spectrum
(`Smoothing.charpoly_roots_card_of_minorsNonneg`, the reality half of Pinkus
Cor. 5.5) is one link of the §3–§7 chain, and the identification that consumes it
is formalized too: `PencilSpectrum.pencilMap` is `-T_{n,k}^{-1}S_n^k`,
`splits_charpoly_pencilMap` makes its sign conjugate totally nonnegative and its
characteristic polynomial split, and `staircasePoly_eq_prod` factors `D_{n,k}` as
`det T_{n,k}·∏((1+μ)X - μ)` over that spectrum, so the parameter zeros *are* the
`μ/(1+μ)`.  Real-rootedness, the confinement to `[0,1)` and the positive leading
coefficient follow (`card_roots_staircaseReduced`,
`roots_staircaseReduced_mem_Ico`, `leadingCoeff_staircaseReduced_pos`).  What is
not formalized is the last link — that those zeros lie below `p_r`, which is §7
`thm:hierarchy` — so the chain **reduces** `Dpr_pos` rather than discharging it:
`SincInputs.Dpr_pos_of_edge_above_roots` derives the field from total
nonnegativity of the Toeplitz windows, `det T_{n,k} > 0` (`eq:strict-rect`) and
that confinement.  **The first two are theorems** at `f(-t) = e^t` (`ExpSymbol`),
so at that symbol the reduction leaves the confinement alone:
`SincInputs.Dpr_pos_of_expSymbol` and `Main.main_endpoint_pos_expSymbol`.

Two claims in this area are stated where they are *proved* rather than assumed,
because each is easy to state in a form that is false — a hypothesis weakened to
make the claim stateable stops standing for what the paper asserts:

- **`FinitePF.not_staircase_pos_of_isFinitePF`** refutes `D_{n,k}(p) > 0` over
  the finite Pólya-frequency class outright.  For
  `f(t) = (1−t)²` the pencil denominator `1 − 2pt + pt²` has a complex-conjugate
  root pair at `p = 1/2`, so `B_n(1/2)` oscillates: `1, 1, 1/2, 0, −1/4`.  The
  refutation is consistent with the paper rather than in tension with it —
  `thm:odd-staircase` puts `n−k` zeros of `P_{n,k}` inside `(0,1)`, so positivity
  holds only to the right of the largest.  The finite class also fails a second
  way: a symbol with `N` zeros makes every `(N+1)×(N+1)` staircase minor vanish
  identically (`../scripts/check_finite_symbol_staircase_sign.py`).
- **`StaircaseFactor.staircaseMinor_pos_of_no_root_ge`** is the positivity
  statement that does hold: `D_{n,k}(p_r) > 0` follows from a positive leading
  coefficient of `P_{n,k}` plus the absence of a parameter zero at or above
  `p_r`, and from nothing else.  Real-rootedness is **not** among the inputs —
  which matters, because real-rootedness is the expensive one, the thing
  `prop:degree-parity` extracts from the spectrum of a totally nonnegative
  matrix.  (`staircaseMinor_pos_of_roots_lt` gives the same conclusion from the
  stronger splitting hypothesis, for use where that is what is on hand.)
- **`Sinhc.tendsto_edgeRatio_exact`** proves the sinc limit for the exact
  exponential model of `lem:weighted-divdiff`, with no error term.

`IsFinitePF` is a real definition — `d` are the elementary symmetric functions of
positive reciprocals, i.e. `f(t) = ∏(1 − t/x_ν)` — and `d_zero` (`f(0) = 1`) and
`d_one_nonneg` (`d₁ = ∑x_ν⁻¹ ≥ 0`) are proved from it.  It lives in `FinitePF`,
whose subject is that this class is the *wrong* hypothesis: the paper's infinitude
of zeros and its placement of `p` at the hard edge are both load-bearing.

The modules are anchored to the development's shared objects:
`Staircase` consumes `Andreief` (`det_mul_nonneg_of_minors_nonneg`
isolates exactly what Cauchy–Binet gives toward `lem:strict-pf`), `ScalarRankOne`
consumes `Staircase` (`rankOne_minor`: the rank-one minor *is* `B_n`, so
`cor:exact-centroid` averages zeros of the same `D_{n,k}` family), and `Morse`
consumes `CriticalConstants` (`morse_kappa_eq_kappa`: at real curvature the Morse
coefficient is `kappa`, which is what `scaleConst` and `betaPure` are built from).

`CriticalConstants` is split by what each constant needs: `kappa` and the `β`
family are rational expressions stated over an arbitrary field, `omega` and
`scaleConst` are real.  So `Morse.exists_morse_inverse_kappa` states the local
model with the paper's own constant — `f(ψ(w)) = m + kappa(f''(τ))·w²` — as a
literal identity over `ℂ`, not a transfer across a coercion.

**`Morse` is no longer a leaf.**  `MorseShift` and `TrueProfile` both consume it —
`exists_morse_inverse` is what produces the `ψ` with `ψ(0) = τ` and `ψ'(0) = 1`
that `tendsto_morseProfileEdgeRatio` needs — so the analytic Morse lemma now feeds
the §5 sinc limit rather than terminating.  **`ScalarRankOne` still is one**: it
consumes shared definitions and only the root re-export and `AxiomCheck` consume
it.  That is not a wiring defect; it is an endpoint, and the path from it to
`eq:staircase-sinc` runs through the link from `D_{n,k}` to the divided-difference
ratio, which no module builds.  `ReversedInverse` is a second endpoint at the same
section, and for the same reason.

The analytic supply the paper draws on is **not** uniformly carried by the bundle,
and the split matters.  Rouché and the argument principle are proved here
(`ArgumentPrinciple`), unconditionally; so is the `k`-fold residue decomposition of
§6 `thm:exterior-cluster` (iii), with its geometric error bound at fixed `z`
(`ClusterResidue`); so is real-rootedness of `P_{n,k}` from the totally nonnegative
spectrum (`PencilSpectrum`, `Smoothing`).  What `SincInputs` carries is the
residue left over: the endpoint positivity `Dpr_pos`, itself reducible to
symbol-level data, and the edge ratio and its limit.  Neither is posited as a
global `axiom`, so `#print axioms` on *every* result — the `main_*` theorems
included — reports only Lean/Mathlib's three standard axioms.

## Build

```
lake exe cache get   # fetch the pinned Mathlib build cache (once)
lake build
```

## What is proven (unconditionally)

The following are proven with no `sorry` and no project-specific axioms;
`#print axioms` reports only Lean/Mathlib's `[propext, Classical.choice,
Quot.sound]`.

| Result | Paper | Lean |
|---|---|---|
| Zeros of `sinc` are the nonzero zeros of `sin` | §5 `thm:double-pole`, `eq:local-sinc` | `Sinc.sinc_eq_zero_iff` |
| `λ = j²𝒞` are zeros of the edge profile `sinc(π√(λ/𝒞))` | §7 `eq:staircase-shifted-edge` | `Sinc.edge_zero_at` |
| Positive zeros of the edge profile are **exactly** `{j²𝒞 : j ≥ 1}` | §7 `eq:staircase-shifted-edge` | `Sinc.edge_zero_iff` |
| Edge scale `𝒞 = π²/ω² = (π²/2) p_c² f''(τ) τ²` | §5 `thm:double-pole` (the `𝒞` form; `ω` is not a paper constant, so the identity is a cross-check route) | `CriticalConstants.scaleConst_eq` |
| Pure shift `β = 1 + τf'''/(3f'')` is the weighted shift at `H≡1` | §5 `lem:weighted-divdiff` | `CriticalConstants.betaWeighted_H_one` |
| Staircase shift `β_r` from the weighted shift at `α = 2−k` | §7 `thm:hierarchy`, `eq:staircase-beta` | `CriticalConstants.betaStaircase_eq` |
| Harmonic identity `∑_{s=1}^{r-1} 1/((s−r)(s+r−1)) = −H_{2r−2}/(2r−1)` | §11 `cor:neutral-staircase-global` | `HarmonicSum.neutralPFSum_eq` |
| `φ''(τ) = −m/τ` from the `{}_0F_1` ODE | §11 `cor:0f1-hierarchy` | `BesselNeutral.bessel_f2_of_ODE` |
| `τφ'''(τ) = −(a+1)φ''(τ)` from the differentiated ODE | §11 `cor:0f1-hierarchy` | `BesselNeutral.bessel_f3_of_ODE` |
| `𝒞_{a,r} = (π²/2) p² (−m) τ` | §11 `cor:0f1-hierarchy` | `BesselNeutral.scaleConst_bessel` |
| `β_{a,1} = (2−a)/3` | §11 `cor:0f1-hierarchy` | `BesselNeutral.beta1_bessel` |
| Gap factorization `τ_s − τ_r = π²(s−r)(s+r−1)` | §11 `cor:neutral-staircase-global` | `BesselNeutral.neutralA_sq_sub` |
| Neutral scale `𝒞_r = π² a_r²/8` | §11 `cor:neutral-staircase-global` | `BesselNeutral.neutral_scaleConst` |
| Neutral shift `β^{neu}_r = 2r − 3/2 − (2r−1)H_{2r−2}` | §11 `eq:neutral-staircase-beta` | `BesselNeutral.neutral_beta` |
| **Rouché's theorem**: `‖g‖ < ‖f‖` on the circle gives `f` and `f + g` the same number of zeros inside, counted with multiplicity | §4 `thm:level-count`, `thm:modulus-ranks` — the primitive both root counts are built on | `ArgumentPrinciple.rouche`, `rouche_of_analytic` |
| **Argument principle**: `∮ f'/f = 2πi·#zeros` for any `f` analytic on the closed disk and nonvanishing on the circle | §4 | `ArgumentPrinciple.exists_factoredOn`, `circleIntegral_logDeriv_eq_of_factoredOn`, `argumentPrinciple` |
| Every such `f` factors as `(∏_{j<n}(z−a_j))·G` with `G` zero-free, the identity holding at every point of the plane — `dslope` divides out one zero at a time, and the zeros in the closed disk are finite | §4 | `exists_pow_factor`, `finite_zeros_of_ne_zero_on_sphere`, `exists_factoredOn` |
| Rouché's four steps: the family stays zero-free, each count is an integer, the count is continuous in `t`, a continuous integer count cannot jump | §4 | `add_smul_ne_zero_of_norm_lt`, `circleIntegral_logDeriv_eq_of_factoredOn`, `continuous_circleIntegral_param'`, `count_eq_of_continuous` |
| Each simple pole contributes `2πi`; a zero-free factor contributes `0` | §4 | `ArgumentPrinciple.circleIntegral_sum_sub_inv`, `circleIntegral_logDeriv_eq_zero` |
| **Hurwitz's theorem**: approximants analytic on the closed disk and converging uniformly to `f` on the *circle* eventually carry `f`'s zero count inside, with multiplicity — no convergence of derivatives assumed | §7 `thm:hierarchy`, the Hurwitz step of `eq:staircase-shifted-edge` | `Hurwitz.eventually_factoredOn_of_tendstoUniformlyOn` |
| A simple zero of the limit at the centre, and no other zero on the disk, is inherited: each approximant eventually has exactly one zero there | §7 `thm:hierarchy` | `Hurwitz.factoredOn_one_of_simple_zero`, `eventually_existsUnique_zero_of_simple_zero` |
| One zero in each of finitely many disks and none on a compact set where the limit is zero-free — the paper's "exactly `N₀` scaled zeros with `0 ≤ λ ≤ M`" | §7 `thm:hierarchy` | `Hurwitz.eventually_zero_count`, `eventually_zero_free_of_tendstoUniformlyOn` |
| **The limiting profile itself**: `csinc` is entire with zero set `πℤ ∖ {0}`, even (so `sinc(π√(λ/𝒞_r))` is single-valued in `λ` with no branch chosen), and its lattice zeros are simple | §7 `eq:staircase-sinc`, the profile the disks live on | `SincComplex.csinc`, `differentiable_csinc`, `csinc_eq_zero_iff`, `csinc_neg`, `deriv_csinc_intCast_mul_pi_ne_zero` |
| The §7 count over the profile, no longer a hypothesis: exactly one zero of the approximant in each disk of radius `r < π` about `jπ`, and none on a compact set missing the lattice | §7 `thm:hierarchy` | `SincComplex.eventually_existsUnique_zero_csinc`, `eventually_zero_free_csinc`, `eventually_zero_count_csinc` |
| The zero count survives any perturbation smaller than `f` on the circle; in particular the number of solutions of `h(t) = w` inside a circle is locally constant in `w` | §6 `thm:exterior-cluster` (i), the Rouché input to continuity of the ordered moduli | `Hurwitz.factoredOn_of_norm_sub_lt`, `eventually_factoredOn_sub_const` |
| **One constant and one rate for a whole compact set**: given a common annulus, `‖D_{n,k}/(𝒜_k𝔯_k^{−n}) − 1‖ ≤ C·q_K^{n+k}` for every `z ∈ K` and every `n`, with `q_K = s/R < 1` | §6 `thm:exterior-cluster` (iii), the uniformity clause of `eq:exterior-determinant-asymptotic` | `ClusterUniform.relative_error_le_geom_uniform` |
| The rate is produced, not assumed: pointwise `‖a_i(z)‖ < R` on a compact set yields one `s < R` serving all of `K` | §6 `eq:uniform-exterior-gap`, the compactness half | `ClusterUniform.exists_uniform_cluster_radius`, `exists_le_lt_of_isCompact`, `exists_pos_le_of_isCompact` |
| `det T_{n,k} = D_{n,k}(1)`: the `eq:strict-rect` hypothesis read as a value of the staircase minor | §3 `eq:Pk-endpoints` | `PencilSpectrum.det_symbolWindow_eq` |
| **The parameter zeros are a spectrum**: `A_{n,k} = -T_{n,k}^{-1}S_n^k` has `Σ A_{n,k} Σ = K_{n,k}S_n^k` totally nonnegative, so its charpoly splits over `ℝ` with nonnegative roots — for odd `k`, on a totally nonnegative window of positive determinant | §3 `prop:degree-parity`, the reality input | `PencilSpectrum.pencilMap`, `splits_charpoly_pencilMap`, `roots_charpoly_pencilMap_nonneg` |
| **`D_{n,k}` in Möbius form**: `D_{n,k} = det T_{n,k}·∏_μ((1+μ)X − μ)` over that spectrum, one factor per eigenvalue, the parameter zero `p = μ/(1+μ)` cleared of its denominator | §3 `eq:pencil-det-general` | `PencilSpectrum.staircasePoly_eq_prod` |
| **Real-rootedness of `P_{n,k}`**: `card (P_{n,k}).roots = deg P_{n,k}`, for `d_0 = 1`, `k ≤ n`, odd `k`, every Toeplitz-window minor nonnegative and `det T_{n,k} > 0`.  This is exactly the `hsplit` that `staircaseMinor_pos_of_roots_lt` asks for | §3 `prop:degree-parity`, `thm:odd-staircase`'s real-rootedness clause | `PencilSpectrum.splits_staircaseReduced`, `card_roots_staircaseReduced` |
| Under the same hypotheses: every parameter zero lies in `[0,1)`, and the leading coefficient is positive.  `Parity` sharpens `[0,1)` to the paper's open `(0,1)`, at the cost of the strict-positivity hypothesis at the index-exchanged window | §3 `prop:degree-parity` | `PencilSpectrum.roots_staircaseReduced_mem_Ico`, `leadingCoeff_staircaseReduced_pos` |
| **`D_{n,k}(p_r) > 0` with the total-positivity half discharged**: on that same window, only the edge hypothesis `p_r >` every parameter zero is left | §7 `cor:staircase-critical-positive` | `PencilSpectrum.staircaseMinor_pos_of_edge_above_roots`, `Dpr_pos_of_edge_above_roots` |
| **The window inherits finite ASWE**: every minor of the `n × n` Toeplitz window of `∏(1+y_ν t)`, `y_ν ≥ 0`, is nonnegative — so `hTN` above is not an empty hypothesis | §3 `lem:strict-pf`, finite case | `PencilSpectrum.minorsNonneg_symbolWindow_rootProd`, `symbolWindow_eq_submatrix`, `MinorsNonneg.submatrix` |
| **`P_{n,1}` splits over `ℝ`, its zeros lie in `[0,1)`, its leading coefficient is positive** — unconditionally, for the one-root symbol `f(-t) = 1 + yt` | §3 `prop:degree-parity` at the smallest symbol that inhabits the scope | `PencilSpectrum.oneRoot_splits`, `oneRoot_roots_mem_Ico`, `oneRoot_leadingCoeff_pos` |
| `D_{n,1}(X) = y^n X^n` for that symbol, so `P_{n,1} = y^n X^{n-1}` — **every parameter zero is at the origin**, and any `p_r > 0` clears them all | §3 `prop:degree-parity`; §7 `thm:hierarchy`'s edge separation, here a computation | `PencilSpectrum.staircasePoly_oneRootSymbol`, `staircaseReduced_oneRootSymbol`, `oneRoot_roots_lt` |
| `D_{n,k}(p_r) > 0` **with no edge hypothesis at all**, on the ray `p_r ≥ 1` — so the §7 input is consumed only because the paper's edge lies below `1` | §7 `cor:staircase-critical-positive` vs §3 `eq:Pk-endpoints` | `PencilSpectrum.Dpr_pos_of_one_le` |
| **`lem:reversed-inverse`, `eq:reversed-inverse-congruence`**: `[t^n]h^{n-j} = [w^j](p^{n+1}χ')`, the residue substitution `w = h(t)`, `t = χ(w)`.  The paper's `w^{n+1}χ'/χ^{n+1}` with the `X^{n+1}` of `χ^{n+1} = X^{n+1}q^{n+1}` cancelled, so both sides are power series | §10 `lem:reversed-inverse` | `ReversedInverse.coeff_pow_eq_coeff_reversed` |
| **`eq:scalar-moments`**: `m_ℓ = [w^{ℓ-1}](q'p) = [t^ℓ]v^ℓ`, the paper's `ℓ[w^ℓ]log(d₁χ(w)/w) = [t^ℓ](t/(1-f(t)))^ℓ` | §10 `eq:scalar-moments` | `ReversedInverse.coeff_logDeriv_q_eq` |
| **`eq:exact-power-sums`**: `∑_j ρ_{n,j}^ℓ = n m_ℓ + γ_ℓ` for `1 ≤ ℓ ≤ n`, given the reversed array in factored form.  The range is exactly sharp (`../scripts/check_scalar_power_sums.py`) | §10 `thm:scalar-exact` | `ReversedInverse.power_sum_eq` |
| Newton's identity in logarithmic-derivative form: `[w^{ℓ-1}](Q̃'Q̃⁻¹) = -∑_j ρ_j^ℓ` for `Q̃ = ∏(1-ρ_jX)` | §10 | `ReversedInverse.coeff_logDeriv_prod_one_sub` |
| A congruence through degree `m` passes to the logarithmic derivatives through degree `m-1` — which is what bounds `eq:exact-power-sums` to `ℓ ≤ n` | §10 | `ReversedInverse.coeff_logDeriv_congr` |
| **`lem:critical-rigidity`, the gap count**: exactly one critical point in each `(x_j, x_{j+1})`, and none below `x_1`.  Strict decrease of `L` needs no termwise differentiation — every *term* `t ↦ (x_ν - t)⁻¹` already increases across a gap — and existence is Rolle between consecutive zeros, not the endpoint limits | §4 `lem:critical-rigidity` | `CriticalGap.exists_unique_critical_gap`, `deriv_ne_zero_of_lt_head` |
| **`eq:critical-second-sign`, the sign**: `f''(τ_j)/f(τ_j) < 0`, indeed `≤ -(x_j - τ_j)⁻²`.  The difference quotient of `L` is *exact*, so no series is differentiated; the `j`-th term alone forces the sign | §4 `eq:critical-second-sign` | `Curvature.second_deriv_div_lt_zero`, `deriv_logDerivReal_le` |
| **`cor:quadratic-rigidity`**: for finite `p ≠ 0`, a multiple zero of `1 - p + pf` in a gap has multiplicity exactly two | §4 `cor:quadratic-rigidity` | `Curvature.quadratic_rigidity` |
| **The zeros are simple**, by peeling the `m`-th factor — setting `a_m := 0` turns it into `1`, since `z/0 = 0`, so the family with one root removed is again a canonical product | §1 `eq:product-intro` | `SimpleZeros.deriv_lpReal_ne_zero_at_root`, `Shields.deriv_canonicalProduct_ne_zero` |
| **`lem:critical-rigidity`, "and no others"**: every critical point lies in a gap.  Simplicity is what excludes the zero set, which is the only part of the axis the gap count left | §4 `lem:critical-rigidity` | `SimpleZeros.exists_gap_of_deriv_eq_zero`, `critical_iff` |
| The symbol is real on the axis, and its real and complex derivatives agree | §4 `sec:geometry` | `RealAxis.conj_lpSymbol`, `ofReal_lpReal`, `SimpleZeros.ofReal_deriv_lpReal` |
| **`thm:level-count` away from `τ_j`**: for `τ_j < r < R < x_{j+1}` (and the mirror case), the level set of `f(R)` and the zero set of `f` are equinumerous inside the auxiliary radius, and the annulus up to `R` is empty.  The contour moves; the roots do not | §4 `thm:level-count` | `LevelCount.exists_level_count_upper`, `exists_level_count_lower`, `no_level_in_annulus_upper`, `no_level_in_annulus_lower` |
| **`thm:level-count`, boundary clause**: the only solution of `f(z) = f(R)` on `|z| = R` is `z = R`, simple away from `τ_j` and double at it | §4 `thm:level-count` | `LevelCount.eq_of_level_on_sphere`, `level_simple_at_radius`, `level_double_at_critical` |
| `|f|` is strictly monotone on each half of a gap; and the deformed level `s f(τ_j)`, `0 < s < 1`, is attained once in each half | §4, proof of `thm:level-count` | `LevelCount.abs_lpReal_lt_left`, `abs_lpReal_lt_right`, `exists_straddling_roots` |
| **The count belongs to the disk, not the factorization**; a concentric subdisk inherits one, with the roots outside absorbed into the cofactor; and the multiplicity of a point is the same in any factorization over any disk containing it | §4, arithmetic behind `thm:level-count` | `NestedCount.FactoredOn.card_eq`, `restrict`, `count_eq`, `count_eq_one_of_deriv_ne_zero` |
| **The zeros of `f` inside a circle through the `j`-th gap number `j + 1`** — the paper's `x_1, …, x_j` — each displayed once because they are simple | §4, proof of `thm:level-count` | `LevelCountExact.zero_count_eq`, `zeroCountOn_lpSymbol` |
| **`thm:level-count`, the numbers, off the critical radius**: exactly `j` solutions of `f(z) = f(R)` in `|z| < R` for `x_j < R < τ_j`, and `j + 1` for `τ_j < R < x_{j+1}` (the paper's `j - 1` and `j`) | §4 `thm:level-count` | `LevelCountExact.zeroCountOn_level_lt`, `zeroCountOn_level_gt` |
| **`thm:level-count` at the critical radius**: exactly `j` solutions in `|z| < τ_j`.  Three Rouché comparisons at one fixed `s` — on `\|z\| = τ_j`, on `\|z\| = r`, and on a disk centered at `τ_j` — replace the paper's `s ↑ 1` root tracking | §4 `thm:level-count` at `R = τ_j` | `LevelCountExact.zeroCountOn_level_critical` |
| **`thm:modulus-ranks`**: `j` solutions below modulus `τ_j`, and the solution *at* `τ_j` exactly double, so it occupies the next two modulus ranks | §4 `thm:modulus-ranks` | `LevelCountExact.modulus_ranks`, `exists_double_root_at_critical` |
| **`cor:first-level-isolation`**, both halves: an isolating `R > τ_0` exists at the first critical point, and no `R > τ_j` isolates for `j ≥ 1` | §4 `cor:first-level-isolation` | `LevelCountExact.exists_isolating_radius`, `not_exists_isolating_radius` |
| **An entire function with finitely many zeros is a polynomial times a nonvanishing entire function**; a nonvanishing entire function is `e^h` with `h` entire, by a global primitive of `g'/g` rather than a branch of the logarithm | §4, machinery for `lem:infinite-levels` | `InfiniteLevels.exists_poly_mul_of_finite_zeros`, `exists_global_log` |
| **Order at most one plus nonvanishing gives `c·e^{Az}`** — the Hadamard consequence the paper cites, obtained instead from Borel--Carathéodory plus a Cauchy estimate on a disk of radius proportional to `‖z‖`, which bounds `h' = g'/g` uniformly, and Liouville | §4, in place of Hadamard | `InfiniteLevels.exists_const_mul_exp_of_exp_bound` |
| The symbol has order at most one, with the explicit constant `γ + ∑ x_ν⁻¹` | §1 `eq:product-intro` | `InfiniteLevels.norm_lpSymbol_le` |
| **`lem:infinite-levels`**: for every `a ∈ ℂ`, `f(z) = a` has infinitely many solutions.  The paper's asymptotics are replaced by explicit ceilings on `x_ν`, and the closing step is that a set of reals at a fixed distance from `a` has at most two elements while `f` takes `1`, `0` and `1/2` | §4 `lem:infinite-levels` | `InfiniteLevels.infinite_level` |
| **The finite-subcover step of §6**: a geometric bound holding near each point of a compact `K`, each patch with its own rate below one, holds on all of `K` with one constant and one rate `q_K < 1` | §6 `thm:exterior-cluster` (iii), uniformity | `ClusterUniform.exists_uniform_of_locally_uniform`, `exists_uniform_relative_error_of_local` |
| **The derivative estimate `ε_{n,k}' = O(q_K^n)`**: a Cauchy estimate carries the geometric bound from the holomorphic error to its derivative, same rate | §6 `thm:exterior-cluster` (iii) | `ClusterUniform.norm_deriv_le_geom` |
| **A witness for the §3 Sturm hypotheses**: the symbol `d_m = 1/m!`, that is `f(-t) = e^t`.  Every window determinant is `∏_{i<i'}(i'-i)/∏_{i<n}(k+i)!`, positive — scaling row `i` by `(k+i)!` turns the entries into descending factorials, monic of the right degrees, so the determinant is a Vandermonde | §3 `eq:strict-rect` | `ExpSymbol.det_symbolWindow_expSymbol`, `det_symbolWindow_expSymbol_pos` |
| Every minor of every window of `e^t` is nonnegative, as a limit of `(1 + t/N)^N`, which *is* a finite Pólya-frequency symbol | §3 `lem:strict-pf` | `ExpSymbol.minorsNonneg_symbolWindow_expSymbol`, `binomSymbol_apply`, `tendsto_binomSymbol` |
| **`thm:odd-staircase` unconditionally**, for `e^t`: the staircase array and the splitting, with no hypothesis left standing | §3 `thm:odd-staircase` | `ExpSymbol.isStaircaseArray_expSymbol`, `expSymbol_splits` |
| **`main_endpoint_pos` at a symbol in the paper's class**: at `e^t` the two window hypotheses are theorems, so the endpoint positivity — and the `Dpr_pos` field of `SincInputs` — reduce to the §7 edge confinement alone | §2 `thm:main-hierarchy`, §3, §7 | `Main.main_endpoint_pos_expSymbol`, `SincInputs.Dpr_pos_of_expSymbol` |
| **`eq:packet-residue-derivative`**: `f'(ξ_±) = u(ξ_±)(ξ_± - ξ_∓)`, by differentiating the two-root factorization.  This is the analytic step `PacketSum` names and leaves open, so `eq:packet-omit-one` and `eq:packet-discriminant` now come with their hypotheses discharged | §6 `lem:packet-regularization` (ii) | `PacketRegularization.deriv_eq_cofactor_mul_sub`, `packet_omit_one_of_factoredOn`, `packet_discriminant_of_factoredOn` |
| At a coalesced packet `f'(σ) = 0` and `f''(σ) = 2u(σ) ≠ 0` — quadratic order is exactly zero-freeness of the cofactor | §6 `lem:packet-regularization` (ii) | `PacketRegularization.deriv_eq_zero_of_double`, `second_deriv_eq_two_mul`, `second_deriv_ne_zero_of_double` |
| **`lem:packet-regularization` (iii)**: a geometric bound on the circle is one on the disk, and on the concentric disk of radius `ρ` the derivative is bounded by `Cq^n/(R-ρ)` — sharper than the paper's `R(R-ρ)^{-2}Cq^n`, which follows | §6 `lem:packet-regularization` (iii) | `PacketRegularization.norm_le_of_norm_le_on_sphere`, `norm_deriv_le_of_norm_le_on_sphere`, `norm_deriv_le_paper_bound` |
| **Holomorphy in the level** of a contour integral whose level dependence is `1/(f(t)-c)` — the analytic input of `eq:packet-power-sums`, obtained without differentiating under the integral sign: the difference quotient is itself a contour integral, and subtracting the candidate derivative leaves a further factor of `c - c_0` | §6 `lem:packet-regularization` (i) | `LevelHolomorphy.hasDerivAt_circleIntegral_inv_sub`, `differentiableAt_circleIntegral_inv_sub`, `hasDerivAt_circleIntegral_powerSum` |
| **The argument principle with a weight**: `(2πi)^{-1}∮ g·F'/F = ∑_j g(a_j)`, the simple-pole term now being Cauchy's integral formula.  The unweighted count is the case `g = 1` | §6 `eq:packet-power-sums` | `WeightedArgument.circleIntegral_weight_logDeriv_eq_of_factoredOn`, `circleIntegral_weight_sub_inv`, `circleIntegral_weight_logDeriv_one` |
| **`eq:packet-power-sums` and its holomorphy together**: the level power sums are the power sums of the weight's values on the solutions, *and* holomorphic in the level — with no branch of the solutions chosen, since the roots appear only in the evaluation at a fixed level | §6 `lem:packet-regularization` (i) | `PacketPolynomial.levelPowerSum_eq_sum`, `differentiableAt_levelPowerSum` |
| **The packet polynomial has holomorphic coefficients**, which is what the proof of (i) draws from the power sums.  At a two-solution packet Newton is one line each: `e₁ = p₁`, `e₂ = (p₁²-p₂)/2`, `(ξ₊-ξ₋)² = 2p₂-p₁²`, and the same at the weight `f'` gives `f'(ξ₊)f'(ξ₋)`.  Both halves of `𝒱` are therefore holomorphic in the level, and their ratio is `-1/(u(ξ₊)u(ξ₋))` | §6 `lem:packet-regularization` (i) | `PacketPolynomial.packetPoly_eq`, `packetDisc_eq`, `packetDerivProd_eq`, `packet_weight_eq`, `differentiableAt_packetE1`…`differentiableAt_packetDerivProd` |
| **Moments determine a probability measure on a compact interval**, and **moment convergence is weak convergence** — the two measure-theoretic steps of §8's proof.  Neither uses tightness, Prokhorov, or compactness of the space of measures: on a compact interval Weierstrass supplies a uniform polynomial approximation, and a polynomial integral is a finite combination of moments | §8 `thm:global-staircase`, the convergence step | `MomentDeterminacy.ext_of_moment_eq`, `tendsto_of_moment_tendsto`, `integral_polynomial_eq` |
| **`lem:packet-regularization` (i), completed**: `𝒱 = Δ²/∏f'` extends holomorphically and without zeros across the collision.  The two halves differ exactly by the cofactor product — collisions included, no distinctness hypothesis — and the maximum modulus principle applied to the cofactor *and to its reciprocal* pins that product between `(δ/(R+r)²)²` and `(M_f/(R-r)²)².  A ratio trapped between two positive multiples has a removable singularity, and the lower bound survives to the filled-in value by continuity | §6 `lem:packet-regularization` (i) | `PacketWeight.packetDerivProd_eq_neg_mul`, `norm_packetDerivProd_le`, `le_norm_packetDerivProd`, `exists_extension_of_norm_bounds`, `exists_packet_weight_extension`, `exists_packet_weight_extension'` |
| **The packet integral, through the collision**: `∮ H/(f-c) = 2πi·dslope(H/u)(ξ₋,ξ₊)`, with **no distinctness hypothesis**.  Distinct solutions: partial fractions plus Cauchy's integral formula twice.  Coalesced: the same integral is Cauchy's formula for the *derivative*, which is what `dslope` fills in.  One statement, not two, and nothing in it separates the two poles | §6, the collision case of `thm:exterior-cluster` at one packet | `PacketIntegral.circleIntegral_div_packet`, `circleIntegral_div_packet_of_ne`, `circleIntegral_div_packet_of_eq` |
| **The residue--Vandermonde factor at any cluster size**: for `F = ∏_i(z-a_i)·u`, `∏_i F'(a_i) = (-1)^{k(k-1)/2}Δ(a)²∏_i u(a_i)`, with **no distinctness hypothesis** — both sides vanish together at a collision.  Away from one it evaluates the amplitude's weight `Δ(a)²/∏_iF'(a_i)` as `(-1)^{k(k-1)/2}/∏_iu(a_i)`, in which no difference of nodes appears, so the extension through a simultaneous confluence is that expression rather than a limit of quotients.  `packet_discriminant_of_factoredOn` is the case `k = 2` | §6 `lem:packet-regularization`, `eq:exterior-amplitude`; §7 `lem:confluent-inner` | `ClusterDiscriminant.prod_deriv_eq`, `deriv_factored_at_node`, `prod_erase_sub_eq`, `vandermondeSq_div_prod_deriv`, `FactoredOn.prod_deriv_eq` |
| **Deforming a contour past a packet**: `∮_ρ = ∮_R − 2πi[α,β]W`, with **no distinctness hypothesis**.  The mechanism is `ResidueDeform`'s — subtract a principal part, leave a regular remainder, apply Cauchy--Goursat on the annulus — but the principal part is the Hermite interpolant at the two nodes and the remainder is the second divided difference, so the decomposition `W = W(α) + (z−α)[α,β]W + (z−α)(z−β)[α,β,z]W` divides by no difference of nodes and holds for every function at every point.  Against a monomial weight this is the collision-safe counterpart of `ClusterResidue.circleIntegral_zpow_deform`, which subtracts one principal part per pole and cannot be applied when two merge | §6, the deformation of `thm:exterior-cluster` (iii) at a collision | `PacketDeform.circleIntegral_packet_deform`, `circleIntegral_zpow_deform_packet`, `packet_newton`, `dslope_packetInterp`, `analyticOnNhd_dslope`, `analyticOnNhd_packetQuot` |
| **`lem:two-pole`, `eq:residue-extraction`**: `B_n(p)` is the boundary pair's total residue plus the outer-contour integral, the residue appearing as a divided difference — so the lemma's "on the simple-pole locus the sum over the two poles, and at the collision the residue there, equivalently the analytic continuation" is one statement, not a continuation argument.  The `O(R_0^{-n})` is the ML bound with its constant exhibited | §5 `lem:two-pole` | `TwoPole.pencilCoeff_two_pole`, `norm_outer_coeff_le`, `norm_pencilCoeff_sub_residue_le` |
| **The subset decomposition does not need simple poles**: the `k`-fold split over the subsets of variables left on the outer contour consumes the one-variable deformation only through its *shape* — an outer integral plus a term depending on the exponent alone — so it holds for any slot deformation.  With the simple-pole one it reproduces `circleIntegralPow_cluster_split`; with the packet one it holds **through a collision**, each residue sum replaced by one divided difference.  What is left open at a collision is the closed form of the leading term, which is combinatorics rather than analysis | §6 `thm:exterior-cluster` (iii), the deformation | `ClusterSplit.circleIntegralPow_split_of_slot`, `circleIntegralPow_split_residue`, `circleIntegralPow_packet_split` |
| **The leading term is a Hankel determinant**, for *every* `Λ`: substituting `τ = ρσ` in the Andréief double sum collapses the sign pair, reindexes the product along `σ`, and leaves an expression free of `σ` — so `permPairSum_e(Λ) = k!·det[Λ(i+j+e)]`.  That is where `permPairSum_residue` needed `k` distinct poles and does not, and it gives the collision case its missing leading term: a Hankel determinant of divided differences.  Comparing the two evaluations returns the classical `det[∑_ib_ia_i^{p+q+e}] = Δ(a)²∏_ib_ia_i^e` as a corollary.  With `circleIntegralPow_packet_full` the whole of `thm:exterior-cluster` (iii) reads through a collision, **no distinctness hypothesis anywhere** | §6 `thm:exterior-cluster` (iii), `eq:exterior-amplitude` | `HankelLeading.permPairSum_const`, `permPairSum_const_smul`, `hankel_det_of_residue_sum`, `circleIntegralPow_packet_leading`, `circleIntegralPow_packet_full` |
| **`thm:exterior-cluster` (iii) over §4's geometry**: the six separate cluster hypotheses of `det_staircase_cluster_amplitude` — enumeration, annulus membership, being a solution, differentiability, *simplicity*, and regularity of `(1-zh)^{-1}` off the cluster — all follow from one `FactoredOn` for `h - 1/z` on the disk of radius `R`, zero-freeness on the disk of radius `ρ`, and distinctness.  Simplicity is not assumed: `h'(a_i) = G(a_i)∏_{j≠i}(a_i-a_j)` is nonzero because the zero count keeps the cofactor off zero | §4 → §6, the join | `ClusterWiring.det_staircase_cluster_of_factoredOn`, `FactoredOn.cluster_deriv_ne_zero`, `cluster_mem_annulus`, `cluster_isRoot`, `pencil_ne_zero`, `pencil_continuousOn`, `pencil_differentiableOn` |
| **`D_{n,k}(p)` *is* the contour determinant**: §6 is proved on the contour coefficients of the resolvent, §1 defines the minor from the formal coefficients of `(1−p·h)^{-1}` inverted in `PowerSeries`, and these are the same numbers.  The contour integral is the Taylor coefficient by Cauchy's formula; the Taylor coefficient is the formal one because both solve the same triangular system with unit diagonal — **no convergence estimate, no majorant**, the identification being algebraic.  The paper's `B_m = 0` for `m < 0` is Cauchy's theorem | §1 `eq:staircase-intro` → §6 | `TaylorCoeff.taylorCoeff_eq_coeff_of_mul_eq_one`, `taylorCoeff_mul`, `taylorCoeff_eq_circleIntegral`, `circleIntegral_mul_zpow_eq_zero_of_neg`, `PencilCoefficients.pencilCoeff_eq_circleIntegral`, `staircaseMinor_eq_det_pencilCoeff` |
| **`thm:exterior-cluster` (iii) on `D_{n,k}(p)` itself**: no abstract `B`, `G`, `a`, `b` left in the statement.  The hypotheses are the symbol (`h` entire with the paper's coefficients), `p ≠ 0`, a zero count for `h − 1/p` on the disk of radius `R`, no solution in the disk of radius `ρ`, and distinctness; the coefficient sequence, the cluster, its residues and the resolvent's regularity are all produced.  Inhabited at the degenerate symbol | §6 `thm:exterior-cluster` (iii), `eq:exterior-amplitude` | `PencilCoefficients.det_staircase_cluster_pencil`, `exists_cluster_pencil_hypotheses` |
| **The tail is geometric *relative to the leading term***: the tail's bound carries the smallest selected modulus `s₀` per slot and the leading term carries `∏_i‖a_i‖^{-n}`, so the asymptotic needs a comparison of the two scales.  `(1+x)^k − 1 ≤ (2^k−1)x` makes the bracket linear in the geometric factor, and the scales then reconcile at ratio `q = (s/s₀)^k(s₀/R)` with a constant free of `n` — below `1` exactly when the modulus gap dominates the cluster's spread, which is what the paper's `q < 1` asserts | §6 `thm:exterior-cluster` (ii), (iii) | `RelativeTail.relative_tail_bound`, `one_add_pow_sub_one_le`, `relative_tail_ratio_tight` |
| **`eq:exterior-determinant-asymptotic` on `D_{n,k}(p)`**: the identity, the geometric tail bound and the scale comparison composed — `‖D_{n,k}(p) − 𝒜_k𝔯_k^{-n}‖ ≤ Kq^n‖𝔯_k^{-n}‖` with `K` explicit and free of `n`.  And every constant is *produced*: the extreme moduli from the cluster, the resolvent bound from compactness of the outer circle, the residue mass from itself, the slot-ratio smallness from `s₀ < R`.  So the asymptotic holds over the zero count, the modulus gap and distinctness alone — the same three hypotheses the identity takes.  What is returned as *data* is the ratio `q = (s/s₀)^k(s₀/R)`, decided in the next row | §6 `thm:exterior-cluster` (ii) | `ClusterAsymptotic.norm_staircaseMinor_sub_amplitude_le`, `norm_coeff_prefactor`, `ClusterSupply.eventually_norm_staircaseMinor_sub_amplitude_le`, `exists_cluster_moduli`, `exists_resolvent_bound` |
| **The ratio `q < 1`, decided rather than assumed**: `q = (s/s₀)^k(s₀/R)` is below `1` **iff** `(s/s₀)^k < R/s₀`, so the gap enters only through its reciprocal and the whole condition is a bound on the cluster's spread raised to its size — which is the exponent `k` in `eq:bulk-gap` and why the estimate degrades with cluster size.  Confinement makes it checkable: a cluster inside an annulus `σ ≤ ‖a_i‖ ≤ τ` has `q` at most `(τ/σ)^k(τ/R)`, the extremes being attained at nodes; and a cluster on **one circle** of radius `m < R` always admits such an annulus, explicitly `m/c ≤ ‖a_i‖ ≤ mc` with `c^{2k+1} < R/m`, at every cluster size and with no limiting argument.  So the asymptotic is a genuine decay statement, not a bound by a possibly-vacuous ratio — and §9's boundary pair is exactly such a cluster, `RankPlacement` having put a nonreal solution and its conjugate at one modulus, so its asymptotic decays with nothing left to supply | §6 `thm:exterior-cluster` (ii), (iii); §9 `eq:bulk-gap` | `ClusterRatio.ratio_lt_one_iff`, `ratio_lt_one_of_confined`, `exists_confining_radii`, `exists_one_lt_pow_lt`, `eventually_norm_staircaseMinor_sub_amplitude_le_geometric`, `eventually_norm_staircaseMinor_sub_amplitude_le_of_circle`, `eventually_norm_staircaseMinor_sub_amplitude_le_of_equal_moduli`, `eventually_norm_staircaseMinor_sub_amplitude_le_of_conjPair` |
| **The cluster machinery, instantiated at the paper's symbol**: three identifications, none of them a choice.  `h = 1-f`, because `eq:GF-intro`'s `1-p+pf` is `1-p(1-f)` and the resolvent is `(1-ph)^{-1}`; `d` is the coefficient sequence of `f(-t)`, the Pólya-frequency sequence `eq:product-intro` names, because `hSeries`'s alternation `(-1)^{j+1}d_j` and the alternation between `f` and `f(-t)` cancel to the `-c_j` that `1-f` carries, with `f(0)=1` making both sides vanish at `j=0`; and the level is `w = 1-1/p`, so `h - 1/p = -(f-w)` and the level count transfers by a sign on the cofactor, the paper's regime `0<p<1` being exactly `w<0`.  The zero-free inner disk is then a consequence rather than a hypothesis — `f(0)=1` and `w<0`, so continuity keeps `f` off the level near the origin.  **At rank one nothing is left to assume**: one node is trivially distinct and trivially on a circle, so `LevelCountExact`'s count alone gives `B_n(p) = D_{n,1}(p)` the asymptotic with a ratio strictly below `1` | §1 `eq:GF-intro`, `eq:product-intro`; §4 `thm:level-count`; §6 `thm:exterior-cluster` (ii) | `SymbolPencil.taylorCoeff_pencilSymbol`, `factoredOn_pencilSymbol`, `FactoredOn.neg`, `exists_inner_zeroFree`, `param_ne_zero`, `exists_asymptotic_lpSymbol`, `exists_geometric_asymptotic_lpSymbol`, `exists_geometric_asymptotic_rankOne`, `exists_geometric_asymptotic_rankOne_of_count` |
| **Green's identity on an annulus**, which Mathlib does not carry — its divergence theorem is stated on a box.  Built instead from the polar form of the Laplacian, where polar coordinates make the annulus a rectangle and no change of variables has to be performed: `{e^{iθ}, ie^{iθ}}` is the standard orthonormal basis rotated, so `Δu` is the sum of the two second differentials at **every** angle; the angular second derivative integrates to zero over a turn by periodicity, which is the cancellation the `r^{-1}∂_r` term performs; differentiation under the integral sign gives the circle integral a radial derivative twice, so the flux `Φ(r) = r∫Du[e^{iθ}]dθ` differentiates to `r∫Δu dθ`; and the fundamental theorem of calculus turns that into `∫_ε^R(s∫Δu dθ)ds = Φ(R) − Φ(ε)`.  Tested against `log r` — the shape the Riesz identity consumes — integration by parts leaves `log R·Φ(R) − log ε·Φ(ε) − 2π(M(R) − M(ε))`, `log'r = 1/r` cancelling the radius the flux carries and leaving the circle average's own derivative.  The flux is `2πr` times the circle average's radial derivative — the form `RieszPotential.circleFlux_rootPotential` computes for the root potential, and where the `(2π)^{-1}` of the Riesz identity comes from.  Stated for an arbitrary `C²` function on the plane, so it is upstream-shaped rather than specific to this paper | §11 `cor:exterior-potential` | `PolarLaplacian.polar_laplacian`, `laplacian_apply_rotated`, `hasDerivAt_radial_fderiv`, `hasDerivAt_angular_fderiv`, `CircleFlux.integral_angular_second`, `integral_radial_eq_angular`, `hasDerivAt_circleIntegral`, `hasDerivAt_radialIntegral`, `hasDerivAt_circleFlux`, `green_annulus`, `circleFlux_eq_deriv_circleAverage`, `green_annulus_log` |
| **The Riesz delta**: `∫_{ε<‖z−a‖<R} log‖z−a‖ Δφ dA → 2πφ(a)` as `ε ↓ 0`, for a `C²` test function vanishing outside a disk about `a`.  This is `cor:exterior-potential`'s `μ = (2π)^{-1}Δ𝒰` at a single pole, and it is what the classical half — harmonicity off the roots, and the flux form of the constant — was missing.  Three inputs, none of them a Mathlib absence: Green's identity tested against `log r` (previous row); the two limits, where the outer boundary contributes nothing because `φ` and `Dφ` vanish past the support, the inner flux term dies like `ε log ε` because `Φ(ε) = ε∫Dφ[e^{iθ}]dθ` carries a factor of the radius, and the circle average converges to the centre value by differentiability in the radius; and the polar change of variables, which is Mathlib's own `Complex.integral_comp_polarCoord_symm` plus the centring, the radius cut, and the `2π`-periodic shift from the chart's `(-π, π)` to the circle average's `(0, 2π)`.  The `ε log ε` is where the pole's strength enters, and is why the logarithm is exactly the borderline kernel for which the mass is finite | §11 `cor:exterior-potential` | `RieszDelta.riesz_delta_polar`, `tendsto_log_mul_circleFlux`, `tendsto_circleAverage_nhdsGT`, `circleFlux_eq_zero_of_supp`, `circleAverage_zero_radius`, `fderiv_eq_zero_of_supp`, `AnnulusPolar.integral_annulus_polar`, `polarCoord_symm_eq_circleMap`, `riesz_delta` |
| — and **from the level set alone**: no solution on the outer circle, none inside the inner disk, every solution simple.  The factorization is unconditional (`exists_factoredOn`), so the cluster and its size are *produced*; simplicity discharges distinctness, a repeated node making the off-diagonal product and hence the derivative vanish | §4 → §6 | `PencilCoefficients.exists_cluster_of_level_set`, `exists_det_staircase_cluster_of_level_set`, `FactoredOn.injective_of_deriv_ne_zero` |
| **`lem:circular-rigidity`**: on a circle, `‖f‖` strictly decreases in `Re z`.  Equivalent to the paper's monotonicity of `θ ↦ |f(Re^{iθ})|` on `[0,π]`, `cos` being strictly decreasing there, and free of `arg` | §4 `lem:circular-rigidity` | `CircularRigidity.norm_lpSymbol_lt_of_re_lt` |
| **`eq:equal-level-equal-radius`**: equal `‖f‖` at equal `|z|` forces `z' = z` or `z' = conj z`.  The hypothesis is on the moduli, as the paper states it, with no side condition on the value | §4 `eq:equal-level-equal-radius` | `CircularRigidity.eq_or_eq_conj_of_norm_eq` |
| **`cor:radial-min`**: the minimum of `‖f‖` on `|z| = R` is attained, uniquely, at `z = R` | §4 `cor:radial-min` | `CircularRigidity.norm_lpSymbol_radial_min` |
| The logarithmic derivative of the symbol, `f'/f = -γ - ∑(x_ν - z)⁻¹`, and its imaginary part `-Im(z)∑|x_ν - z|⁻²` | §4, proof of `lem:critical-rigidity` | `CriticalRigidity.logDeriv_lpSymbol`, `im_logDeriv_lpSymbol` |
| **`lem:critical-rigidity`, first assertion**: every critical point of `f` is real | §4 `lem:critical-rigidity` | `CriticalRigidity.im_eq_zero_of_deriv_eq_zero` |
| **Jacobi's complementary-minor identity**: `det (A⁻¹)_{f,g} · det A · (-1)^{Σf+Σg} = det A_{g',f'}` | §3, proof of `prop:degree-parity` | `JacobiMinor.jacobi_minor` |
| The sign of a block-monotone permutation is `(-1)^{Σ_{i<k}(ρ(i)-i)}` | §3 (the checkerboard in Jacobi's identity) | `BlockPerm.BlockMono.sign` |
| **`Σ A⁻¹ Σ` is totally nonnegative** when `A` is and `det A > 0` | §3, `\cite[Thm.~1.3.3]{Fallat2011TotallyNonnegative}` | `JacobiMinor.minorsNonneg_sigmaConj_inv` |
| **Dual Jacobi–Trudi**: `det[c_{k+j-i}]_{n×n} = det[B_{n-i+j}]_{k×k}`, up to the sign the denominator carries | §3 `lem:jt-toda`, `eq:dual-JT` | `DualJT.staircaseMinor_mul_sign` |
| **`D_{n,k}(p) = det(p T_{n,k} + (1-p) S_n^k)`** for `d_0 = 1` | §3 `eq:pencil-general` | `DualJT.staircaseMinor_eq_det_pencilWindow` |
| The `k`-fold shift is totally nonnegative; `Σ S_n^k Σ = (-1)^k S_n^k` | §3 `prop:degree-parity` | `PencilSpectrum.minorsNonneg_shiftPow`, `sigmaConj_shiftPow` |
| The real edge ratio `(p_c/p)·sinc(N_n y_n/τ)` of the exact exponential model converges to `sinc(π√(λ/𝒞))` at **every** `λ` | §5 `eq:weighted-sinc` | `Sinhc.tendsto_edgeRatioExp` |
| **The sinc limit survives an `O(n^{-1})` relative perturbation**: for `Φ_n = A_n e^{-N_nw/τ}(1+ε_n)` with `ε_n` analytic on `|w| ≤ R/n` and `‖ε_n‖ ≤ K/n` there, the divided-difference ratio still converges to `sinc(π√(λ/𝒞))` | §5 `eq:weighted-sinc`, §7 `thm:hierarchy` — the step the paper gets from Cauchy's estimate | `EdgePerturbation.tendsto_perturbedEdgeRatio` |
| Cauchy's estimate on the shrinking disk: `‖ε_n'(0)‖ ≤ K/R`, uniformly in `n` | §5, the only analytic input to the above | `EdgePerturbation.norm_deriv_le_of_closedBall` |
| **The presentation itself, for the paper's own profile**: `Φ_n(w) = ψ'(w)ψ(w)^{-N_n}H(ψ(w),p(w))` equals `A_ne^{-c_nw}(1+ε_n)` with `A_n = τ^{-N_n}H(τ,p_c)`, `c_n = N_n/τ`, and `ε_n` analytic on `|w| ≤ R/n` with `‖ε_n‖ ≤ K/n` there, for every `R` and all large `n` | §5 `lem:weighted-divdiff` — the input `tendsto_perturbedEdgeRatio` names | `TrueProfile.perturbed_profileEps`, `TrueProfile.exists_profileEps_bound` |
| **The sinc limit for the true profile**, not for a hypothesised presentation of one | §5 `eq:weighted-sinc` | `TrueProfile.tendsto_trueProfileEdgeRatio` |
| The same, with `ψ` produced from a quadratic critical point of `f` at a positive real `τ` with `f''(τ) = 2κ > 0` — no hypothesis on the profile left standing | §5 `thm:double-pole` and `lem:weighted-divdiff`, joined | `TrueProfile.tendsto_morseProfileEdgeRatio` |
| The weight along the chart: `w ↦ H(ψ(w),p(w))` is analytic at `0` with value `H(τ,p_c)`, for `H` analytic at `(τ,p_c)` and `p(w) = 1/(p_c^{-1} − κw²)` | §5 `lem:weighted-divdiff` | `TrueProfile.analyticAt_weightComp`, `TrueProfile.analyticAt_paramChart` |
| **The critical value**: `Q_n(0) = H(τ,p_c)(n + β_H)/(κp_cτ^{N_n+1})` with `β_H = α − τψ''(0) − τH'(0)/H(0)`, and the chart's `p'(0) = 0` that makes `H'(0)` the paper's `∂_tH(τ,p_c)` | §5 `eq:weighted-critical`, `eq:weighted-beta` (first form) | `TrueProfile.oddQuot_trueProfile_zero`, `TrueProfile.deriv_paramChart_zero` |
| **`ψ''(0) = −f'''(τ)/(3f''(τ))`** on the Morse coordinate, so the two forms of `β_H` agree and the critical value's constant is `CriticalConstants.betaWeighted` | §5 `eq:weighted-beta` (both forms) | `MorseShift.morse_deriv3_relation`, `MorseShift.morse_deriv2_eq`, `MorseShift.betaWeighted_eq_of_morse` |
| **Packet pair**: the level `f(t)=m+κw²` has the two distinct solutions `ψ(±w)` for small `w≠0` | §6 `lem:packet-regularization` | `Morse.exists_packet_pair` |
| **Analytic Morse lemma**: `f(ψ(w)) = m + κw²` with `ψ` analytic, `ψ 0 = τ`, at a quadratic critical point | §5 `thm:double-pole`, `lem:weighted-divdiff` | `Morse.exists_morse_inverse` |
| Order-two factorization `f − m = (t−τ)²·g`, with **`g τ = f''(τ)/2` proved** — so `κ` is the paper's `κ`, not an opaque constant | §5 `thm:double-pole` | `Morse.exists_quadratic_factor` |
| Morse square `f − m = κ·H²`, `H τ = 0`, `H' τ = 1` | §5 `thm:double-pole` | `Morse.exists_morse_square` |
| **`D_{n,k} = p^k P_{n,k}`**: the staircase minor is divisible by `p^k` for `n ≥ k`, with `P_{n,k}` an actual `Polynomial` | §3 `prop:degree-parity` | `StaircaseFactor.staircaseMinor_eq_eval`, `staircasePoly_eq` |
| **The `n × n` Toeplitz form of the staircase minor**: `det[c_{k+j−i}(p)]_{i,j<n}` with `c_0 = 1`, `c_m = p d_m`, equals `D_{n,k}(p)` for `d_0 = 1` — the matrix being the transpose of the linear pencil | §3 `eq:pencil-general` | `StaircaseLink.candMinor_eq_staircaseMinor`, `candMatrix_eq_transpose`, `candPoly_eq` |
| **`deg P_{n,k} ≤ n − k`**, read off that form, whose matrix is linear in the spectral parameter.  The `k × k` form bounds the determinant only by `k·n`, its entry `B_{n−i+j}` already having degree `n−i+j` | §3 `prop:degree-parity` | `StaircaseLink.natDegree_staircaseReduced_le`, `natDegree_candPoly_le` |
| **`eq:Toda` at every rank**: `D_{n,k}² = D_{n+1,k}D_{n−1,k} + D_{n,k−1}D_{n,k+1}` for `k ≥ 1`, `n ≥ 1`, over an arbitrary commutative ring and an arbitrary coefficient sequence — no positivity, no nonvanishing, no property of the pencil.  Condensation is applied to the `(k+1)×(k+1)` staircase window, whose five corner deletions are the five minors | §3 `lem:jt-toda`, `eq:Toda` | `Parity.toda`, `toda_cand`, `desnanot_jacobi_submatrix` |
| Desnanot–Jacobi in corner-minor form, hypothesis-free — the shape `toda` consumes, and the link from `Shields.desnanot_jacobi_adjugate` to `staircaseMinor` | §3 | `Parity.desnanot_jacobi_submatrix` |
| **The left endpoint of `eq:Pk-endpoints`**: `P_{n,k}(0) = (−1)^{(n+1)k} det T_{k,n}` over the index-exchanged window — the paper's sign `(−1)^{k(n−k)}`, the two exponents differing by the always-even `k(k+1)`.  And `D_{n,k}` is divisible by `X^k` and not `X^{k+1}` exactly when `det T_{k,n} ≠ 0` | §3 `eq:Pk-endpoints`, `prop:degree-parity` | `Parity.staircaseReduced_eval_zero`, `staircasePoly_order_exactly`, `det_symbolWindow_dual` |
| **`deg P_{n,k} = n − k` exactly at odd rank**, and every zero in the *open* `(0,1)` — the lower bound `StaircaseLink` leaves, and the exclusion of the endpoint `0` | §3 `prop:degree-parity` | `Parity.natDegree_staircaseReduced_odd`, `roots_staircaseReduced_mem_Ioo`, `degree_parity_new_odd` |
| **`eq:D-even-positive`**: at even rank the staircase minor is strictly positive throughout `(0,1)` — the checkerboard conjugation fixes `S_n^k`, so it is `T_{n,k}^{-1}S_n^k` whose conjugate is totally nonnegative | §3 `eq:D-even-positive` | `Parity.degree_parity_new_even` |
| `eq:pencil-det-general` in the Möbius variable `q = (1−p)/p` | §3 `eq:pencil-det-general` | `Parity.staircaseMinor_eq_pencil_factor` |
| **Strict interlacing for an abstract Sturm family**: for any family of real polynomials satisfying the three sign facts on `(u,v)`, `Q_m` has `m` simple zeros there and the `m+1` zeros of `Q_{m+1}` strictly separate them.  Stated for an arbitrary family — it mentions no Toeplitz minor and no symbol | §3, the induction inside `thm:odd-staircase` | `SturmArray.IsSturmFamily`, `exists_isSturmRoots`, `exists_strict_interlacing`, `IsSturmFamily.card_roots` |
| **`thm:odd-staircase`, the zeros**: at odd `k` and `n ≥ k`, `P_{n,k}` has degree `n−k`, exactly `n−k` zeros counted with multiplicity, every one **simple** and in the open `(0,1)` | §3 `thm:odd-staircase` | `StaircaseSturm.odd_staircase_roots`, `isStaircaseArray_of_staircase` |
| **`thm:odd-staircase`, the interlacing**: the `n+1−k` zeros of `P_{n+1,k}` strictly separate the `n−k` zeros of `P_{n,k}` | §3 `thm:odd-staircase` | `StaircaseSturm.odd_staircase_interlacing` |
| **The edge hypothesis and the endpoint positivity are the same statement**: on the Sturm hypotheses and `p ∈ (0,1)`, `(∀ n ≥ k, every zero of P_{n,k} is < p)` **iff** `(∀ n ≥ k, D_{n,k}(p) > 0)`.  So `main_endpoint_pos`'s `hedge` is exactly as strong as the `cor:staircase-critical-positive` it is used to prove, and no further work inside the Sturm structure can remove it | §3, §7 `cor:staircase-critical-positive` | `SturmEdge.staircase_edge_iff`, `SturmArray.roots_lt_iff_eval_pos`, `roots_lt_of_eval_pos`, `eval_pos_of_roots_lt` |
| **The edge exists, confines, and is least**: the largest parameter zero is strictly increasing in `n` by interlacing and bounded by `1`, so its supremum `edge` exists for any Sturm family; every zero of every member lies strictly below it, the strictness coming from the monotonicity and not from an estimate; and no smaller number bounds them all.  `confinement_iff` then reads `hedge` as the single inequality `edge ≤ p_r`, and `roots_lt_of_roots_le` upgrades a **non-strict** uniform bound to the strict one — which is what makes the reduction usable, a limit delivering only `ℓ_n ≤ p_r` | §7 `thm:hierarchy`, the confinement paragraph; `cor:staircase-critical-positive` | `EdgeMonotone.exists_staircase_edge`, `SturmArray.edge`, `roots_lt_edge`, `lt_edge_imp_exists_root_gt`, `confinement_iff`, `roots_lt_of_roots_le`, `strictMono_topRoot` |
| The two analytic inputs that locate the edge, isolated: eventual zero-freeness above `p` bounds it above, zeros tending to `p` bound it below, and the two together fix it | §7, `lem:staircase-supercritical` and the locally selected edge zeros | `SturmArray.edge_le_of_eventually_no_root`, `le_edge_of_tendsto_root`, `edge_eq` |
| **The supercritical asymptotic closes the upper half**: on a compact `J` a continuous nonvanishing amplitude has a positive minimum, so once `Cq^n` falls below it the error cannot cancel the leading term anywhere on `J` at once — one threshold for the whole interval, which is the quantifier order `lem:staircase-supercritical` states.  Chained to the edge it gives `edge ≤ p`, the confinement, and `cor:staircase-critical-positive` at every degree | §7 `lem:staircase-supercritical` → `thm:hierarchy` → `cor:staircase-critical-positive` | `EdgeAsymptotic.eventually_zero_free_of_uniform_asymptotic`, `eventually_ne_zero_of_asymptotic`, `SturmArray.edge_le_of_eventually_zero_free`, `staircase_positive_of_asymptotic` |
| **The empirical measure of the parameter zeros, and `thm:global-staircase` over the power sums**: for a Sturm family the zeros are enumerated at every level and lie in `(u,v)`, so `μ_m = m^{-1}∑_iδ_{x_i}` is a probability measure on the compact `[u,v]` whose moments are exactly the normalized power sums.  Chained to `MomentDeterminacy`, convergence of those power sums *is* weak convergence of the empirical measures — no tightness, no subsequence extraction, no Prokhorov | §8 `thm:global-staircase` | `SturmArray.empirical`, `moment_empirical`, `tendsto_empiricalProb`, `isProbabilityMeasure_empirical`, `empirical_eq_of_moment_eq` |
| **The normalized logarithmic derivative *is* the Stieltjes transform of the empirical measure** — the sentence `thm:global-staircase`'s proof turns on, and an identity at every level with nothing asymptotic in it.  A Sturm member has as many roots as its degree, each simple, so it *is* its leading coefficient times its linear factors; the log-derivative of that product is `∑_i(z-x_i)^{-1}`; and the empirical measure integrates any measurable function to the normalized sum of its values | §8 `thm:global-staircase` | `SturmArray.stieltjes_empirical_eq_logDeriv`, `eq_C_leadingCoeff_mul_prod`, `roots_eq_map`, `logDeriv_eval_eq_sum`, `integral_empirical` |
| **`cor:exterior-potential`, the moment-transform step**: `(M(w)−1)/w` is the logarithmic derivative of `𝔛_k(w)/(a_kw)`, proved through `logDeriv` so that no branch of the logarithm is chosen; dividing the moment expansion by `w` shifts the index, and `m_ℓw^{ℓ-1}` integrates to `m_ℓw^ℓ/ℓ`.  The corollary's **second** half — that the limit is the Riesz measure `(2π)^{-1}Δ𝒰` — is *not* proved: it is a statement about a distributional Laplacian, and that substrate is not assembled here | §8 `cor:exterior-potential`, `eq:exterior-log-product` | `ExteriorPotential.logDeriv_div_linear`, `hasSum_moment_quotient`, `hasDerivAt_moment_term` |
| **`cor:exterior-potential`'s two identities, at every finite level**: the potential of the empirical measure *is* the normalized log-modulus of `P_{n,k}` (the first identity), and its circle average exceeds its centre value by exactly the `log⁺`-weighted enclosed mass (the Riesz identity, in Jensen's mean-value form).  Mathlib supplies the two-dimensional fundamental solution as a circle average; the empirical measure being a finite sum, no Fubini is needed.  The measure is recovered from the potential: at a radius carrying no zero the circle average is differentiable in the radius, with derivative the enclosed mass over `R`.  And the potential is **harmonic off the roots**, so the Laplacian vanishes wherever the measure does — Mathlib's `AnalyticAt.harmonicAt_log_norm` applied to the root product.  The first identity also survives `n → ∞` **off the support**, where the kernel is bounded, so weak convergence carries it with no uniform integrability involved.  What is not proved is the distributional form — Mathlib has distributions and a Laplacian on them but not the Riesz measure of a subharmonic function | §8 `cor:exterior-potential`, `eq:exterior-riesz` | `RieszPotential.rootPotential_ofReal_eq`, `circleAverage_rootPotential`, `circleAverage_rootPotential_sub`, `rootPotential_eq_log_norm_prod`, `tendsto_logPotential_of_tendsto`, `posLog_defect_term`, `hasDerivAt_logPosLog`, `hasDerivAt_circleAverage_rootPotential`, `harmonicAt_rootPotential`, `circleFlux_rootPotential` |
| **`lem:bulk-clock`**, on the generic data the paper states it for: `G_n = cos Ψ_n + E_n`, `Ψ_n = nϑ + δ`, `-ϑ' ≥ c > 0`, `E_n, E_n' = O(q^n)`.  One estimate carries it — at a zero the cosine is `-E_n`, so the sine is bounded away from `0`, and `|G_n'| ≥ (nc-K)/2 - Cq^n` — giving **simplicity** of the zeros and, by Rolle, **at most one** on any stretch where the cosine stays small; **at least one per cell** is the intermediate value theorem against the alternation of `cos` at consecutive points of `Ψ_n^{-1}(πℤ)`.  The spacing identity and its `O(1/n)` scale are proved; the `O(n^{-2})` refinement is not | §9 `lem:bulk-clock` | `ClockData.eventually_zeros_simple`, `exists_zero_of_cell`, `eventually_injOn_of_abs_cos_le`, `abs_clockDeriv_ge`, `exists_spacing`, `sub_le_of_psi_diff`, `pureClock` |
| — and its **`O(n^{-2})` spacing**, which completes the lemma: replacing the mean value theorem's intermediate point by the left endpoint costs `Δ(nL(y−x)+K)` over `(nc−K)(nc)`, an `O(1)` numerator over an `O(n²)` denominator once the phase difference is bounded.  `abs_spacing_sub_le_sq` exhibits the constant | §9 `lem:bulk-clock`, the spacing law | `ClockSpacing.abs_spacing_sub_le`, `abs_spacing_sub_le_sq` |
| **The uniform content of `lem:bulk-two-channel`**: `eq:bulk-gap`'s *single* `q_0 < 1` for the whole compact interval (the ratios are below `1` pointwise by the geometry; compactness makes one bound serve), the common bounded disk, the conjugacy `𝒜_{k,-} = \overline{𝒜_{k,+}}` of the one-sided boundary values of a reflecting amplitude, and the polar form `A_re^{iδ_r}` with `A_r > 0`.  The *input* — the pointwise gaps and the reflection, which are facts about the level set of `f(t) = 1 − 1/p` on the negative lobes — is **not** proved and enters as hypotheses | §9 `lem:bulk-two-channel`, `eq:bulk-gap` | `BulkGap.exists_uniform_ratio_lt_one`, `exists_uniform_bound`, `tendsto_conj_boundary`, `polar_boundary` |
| **The packet's residue selection, with no distinctness**: `[α,β](Vz^e)·[α,β](Vz^{e+2}) − [α,β](Vz^{e+1})² = −V(α)V(β)α^eβ^e`.  This is `ClusterResidue.permPairSum_residue`'s `Δ(a)²∏b_ia_i^e` at a packet, written so that **nothing divides by `α−β`** — the `(α−β)²` of the Vandermonde and the `(α−β)^{-1}` from each residue cancel exactly, which is why the collision-safe form can be free of node differences while `permPairSum_residue` is not.  The two cases are proved separately and neither is a limit of the other: off the diagonal it is field algebra; on it, `dslope` is the derivative and the identity is two coefficient cancellations, `(e+2)+e−2(e+1) = 0` killing the `V'V` term and `e(e+2)−(e+1)² = −1` producing the `−V²`.  `thm:exterior-cluster` (iii)'s "finite nonzero continuation through every collision" is then immediate at the packet: finite because no difference of nodes appears, nonzero because the right side is a product of nonzero factors | §6 `thm:exterior-cluster` (iii), the collision case at one packet | `PacketSelection.packetSelection`, `packetSelection_of_eq`, `packetSelection_ne_zero`, `dslope_zpow_mul_of_ne`, `deriv_mul_zpow` |
| **And three slots at one packet contribute nothing**: the sequence `m ↦ [α,β](Vz^m)` spans only two dimensions — `α^m, β^m` off the diagonal, `α^m, mα^m` on it — so its Hankel matrix has rank at most two and every `3×3` minor vanishes.  This is `permPairSum_residue`'s "a repeated pole is annihilated" in collision-safe form, and the rank is *exactly* two, which is why two slots survive | §6 `thm:exterior-cluster` (iii), the collision case at one packet | `PacketSelection.packetAnnihilation`, `packetDiff`, `det3_geom_eq_zero`, `det3_confluent_eq_zero` |
| **Vitali's convergence theorem**: a family holomorphic and bounded by one `M` on `ball c R`, converging *pointwise* on `closedBall c r` with `r < R`, converges *uniformly* there.  Against Mathlib `8e45b054` there is no Vitali and no Montel — `Analysis/LocallyConvex/Montel.lean` is Montel *spaces*, an unrelated notion, and `LocallyUniformLimit.lean` is the Weierstrass direction — and no open PR supplies either; but everything the textbook proof consumes is present, so it is assembled: Cauchy's estimate on a disk of radius `(R−r)/2` about each point bounds every derivative by `2M/(R−r)`, the mean value inequality on the convex closed ball turns that into one Lipschitz constant for the whole family which the limit inherits, and compactness plus `ε/3` finishes.  **The hypothesis is a bound, not uniformity** — which is the point, since a bound on the staircase ratios over a disk of parameters is far weaker than what `Hurwitz` asks for.  What it does still ask is the pointwise limit at *every* point of the closed ball; the strong form, pointwise on a set with an accumulation point, needs Montel and the identity theorem and is not proved | §7 `thm:hierarchy`, the passage from pointwise `eq:staircase-sinc` to the phase count | `VitaliConvergence.tendstoUniformlyOn_of_bddOn_of_tendsto`, `tendstoUniformlyOn_sphere_of_bddOn_of_tendsto`, `norm_deriv_le_of_bddOn`, `norm_sub_le_of_bddOn`, `eventually_zero_count_edgeProfile_of_bddOn` |
| **The limiting profile in the parameter**: `SincComplex` counts zeros in `s`, where the lattice is `jπ`; `thm:hierarchy` counts in `λ`, where the limit is `λ ↦ sinc(π√(λ/𝒞))` and the zeros are the `j²𝒞`.  Branch choice is not the issue — `csinc(πs)` sees only `s²`, so the profile is single-valued — but analyticity is, so the principal root `exp((log z)/2)` is used and the slit plane is where the profile lives, which excludes `λ = 0` at no cost since the zeros are the `j²𝒞` with `j ≥ 1`.  The zeros, their simplicity (the paper's two clauses: `csinc` simple at `jπ`, chart derivative nonzero) and the window radius `(2j−1)𝒞` are all proved, and the count is `Hurwitz` at the profile | §7 `thm:hierarchy`, the phase count of `eq:staircase-shifted-edge` | `EdgeProfile.edgeProfile`, `edgeProfile_eq_zero_iff`, `deriv_edgeProfile_ne_zero`, `edgeProfile_ne_zero_of_mem_closedBall`, `eventually_zero_count_edgeProfile`, `csqrtP_sq`, `analyticAt_csqrtP` |
| **`eq:staircase-sinc` from `lem:edge-packet`**: with `D_{n,k}(p) = C_E(p)Π_E(p)^{-n}(𝒬_n(p) + ℰ_n(p))` and `C_E, Π_E` analytic and nonvanishing at `p_r`, the staircase ratio at `p = p_r − λ/n²` reaches whatever the profile ratio `𝒬` reaches — which `TrueProfile.tendsto_morseProfileEdgeRatio` makes `sinc(π√(λ/𝒞_r))`.  The whole of it is one observation about the `n`-th power: an analytic nonvanishing factor deviates by `O(‖p−p_r‖) = O(n^{-2})` at the edge scale, and `(1+K/n²)^n ≤ exp(K/n)` bounds what the power does to that.  **No logarithm and no branch choice enters**, where the paper's own phrasing goes through `\log Π_E`.  The prefactor is continuity and the error is quotiented against the critical size, which is the form `eq:edge-packet-error` supplies | §7 `thm:hierarchy`, `eq:staircase-sinc` | `EdgePacketRatio.tendsto_edgePacketRatio`, `tendsto_pow_of_analyticAt`, `norm_pow_sub_one_le` |
| **`eq:staircase-bulk-phase`'s cosine is an identity, not an approximation**: the two dominant contributions are conjugate, so their sum is twice a real part, and a real part in polar form *is* an amplitude times `cos(δ + nφ)`.  Normalized, it is exactly the `cos Ψ_n` that `BulkClock`'s `ClockData` consumes.  And `lem:staircase-boundary-pair`'s `Π_{k-1}(p) > 0` is that a multiset of positive reals and complete conjugate pairs has product `∏(reals)·|∏(pair half)|²` | §9 `lem:bulk-two-channel`, `eq:staircase-bulk-phase`; `lem:staircase-boundary-pair` | `TwoChannel.two_channel_cos`, `two_channel_clockFn`, `prod_real_and_conj_pairs`, `prod_real_and_conj_pairs_pos` |
| **The reflection clauses of `lem:edge-packet` and `lem:staircase-boundary-pair`**: `EdgePerturbation.oddQuot`, the bracket of `eq:edge-packet`, *is* the divided difference `dslope Φ (−w) w` up to the prefactor — so its explicit `if` at `w = 0` is the same removable-value convention `PacketIntegral` and `PacketDeform` use; it is **even**; and where `Φ` commutes with conjugation and the prefactor is real it is **real on the imaginary axis**.  For the boundary pair: a conjugation-invariant multiset has a real product (a ring hom commutes with the product), a conjugate pair contributes `|ζ|² > 0`, and the two one-sided exterior products are conjugate.  The *geometry* — that the level set has a unique simple conjugate pair at ranks `k, k+1` and a conjugation-invariant inner multiset — is **not** proved and enters as hypotheses | §7 `lem:edge-packet`; §9 `lem:staircase-boundary-pair` | `ConjugateSymmetry.oddQuot_eq_dslope`, `oddQuot_even`, `oddQuot_im_eq_zero`, `prod_isReal_of_conj_invariant`, `conj_pair_prod_pos`, `conj_boundary_products` |
| **`lem:staircase-boundary-pair`'s rigidity clause**: a nonreal solution of a real level comes with its conjugate, at the same modulus and distinct from it, both simple, and **no other point of that modulus circle** is a solution.  The paper's three reasons are each already in the tree — real coefficients (`conj_lpSymbol`), circular rigidity (`eq_or_eq_conj_of_norm_eq`), and every critical point being real (`im_eq_zero_of_deriv_eq_zero`).  The zero count inherits it: the displayed nodes are conjugation-closed, so at distinct nodes their product is real — `Π_{k-1}(p) ∈ ℝ`.  And `lpReal_gt_of_conj_pair` is the inequality the rank bookkeeping turns on, from `cor:radial-min` | §9 `lem:staircase-boundary-pair` | `BoundaryPair.exists_unique_conj_pair`, `conj_mem_level`, `deriv_ne_zero_of_im_ne_zero`, `level_eq_or_eq_conj`, `lpReal_gt_of_conj_pair`, `FactoredOn.conj_node_mem`, `FactoredOn.prod_nodes_isReal` |
| **A lobe is crossed exactly twice**, and the **parity** that follows: on a gap a level strictly between `0` and the critical value is attained once on each side of the critical point — Rolle rules out a second crossing there, the intermediate value theorem supplies the first, and no sign of `f'` is ever computed.  With no real solution the enclosed count is even, conjugation pairing the nodes off.  | §4 `lem:critical-rigidity` → §9 `lem:staircase-boundary-pair` | `LobeCrossing.exists_two_crossings`, `exists_unique_crossing_left`, `exists_unique_crossing_right`, `BoundaryPair.FactoredOn.even_card_of_nonreal`, `even_card_of_involutive_no_fixed` |
| **The enclosed count is even**, which is the rank placement itself.  A simple real solution of a negative level is one of the two crossings of a *unique* lobe — it cannot sit below the first zero, where `f` is positive, so it sits in a gap, and there the gap's single critical point undershoots the level, which is what makes the level a genuine two-crossing lobe.  Uniqueness of the lobe makes the partner a function of the solution, and a lobe never straddles a radius at which `f` exceeds the level, so the pairing survives the restriction to the disk.  The nonreal solutions pair off under conjugation on the same disk.  Adding the two parities: the displayed solutions of modulus strictly below such a radius are even in number, so the boundary pair occupies ranks `k, k+1` with `k` even — the paper's "every conjugate pair occupies ranks `2s+1, 2s+2`" | §9 `lem:staircase-boundary-pair` | `RealSolutions.FactoredOn.even_card_lt_radius`, `even_card_of_real_solutions`, `exists_lobeData`, `LobeData.eq_of_shared`, `LobeData.lt_iff_lt_of_gt`, `exists_gap_of_neg_level`, `lpReal_pos_of_lt_head`, `crit_lt_of_solution` |
| **`lem:bulk-two-channel`'s opening chain**: at most two solutions share a modulus, since circular rigidity sends a third to one of the first two; exactly two at a nonreal solution's, since the conjugate is a node and differs from it; and the count strictly inside that circle is even.  So a conjugate pair occupies ranks `k, k+1` with `k` odd, every node inside its circle sits at a strictly lower rank, and every node outside sits at least two ranks higher — which read on the ordered moduli is `s_{k-1}(p) < s_k(p) = s_{k+1}(p) < s_{k+2}(p)`.  Ranks are counts here, not the values of a sorted enumeration | §9 `lem:bulk-two-channel`, `eq:bulk-gap` | `RankPlacement.FactoredOn.conj_pair_placement`, `card_norm_eq_le_two`, `card_norm_eq_conj_pair`, `even_modulusRank_of_nonreal`, `modulusRank_lt_of_norm_lt`, `modulusRank_add_two_le_of_norm_lt` |
| **`eq:bulk-gap`'s constant, produced rather than assumed**: a pointwise modulus gap gives a solution-free annulus on the middle third of the gap, since every solution in the disk is a node; the annulus survives a small change of level, because on it `h − w₀` is continuous, nonvanishing and hence bounded below; so every solution of a nearby level inside the outer disk is inside the inner one, the count in the inner disk is unchanged, and the ratio of an inner to an outer modulus stays below `ρ/σ < 1` throughout a neighbourhood.  A finite subcover then turns local bounds below `1` into one `q₀ < 1` on a compact set.  What is not wired is the paper's parametrization `w(p) = 1 − 1/p`, which needs the per-parameter zero count | §9 `lem:bulk-two-channel`, `eq:bulk-gap` | `ModulusGap.exists_eventually_ratio_lt`, `exists_annulus_solution_free`, `eventually_annulus_solution_free`, `eventually_modulus_gap`, `eventually_gap_and_count`, `eventually_modulus_ratio_lt`, `exists_uniform_of_local_lt_one` |
| **`cor:scalar-rigidity`'s transform**, for the transform itself rather than for a hypothesis about it: `Ξ_μ(w) = w exp{−∫log(1−wp)dμ}` satisfies `wΞ'(w) = Ξ(w)∫(1−wp)^{−1}dμ` and is normalized, `Ξ(0) = 0` with `Ξ'(0) = 1`.  The derivative passes under the integral because on `\|w\|b < 1/2` the integrand sits in `[1/2, 3/2]`, so `\|p/(1−wp)\| ≤ 2b` — a constant, integrable against a probability measure with no further argument; the same bound gives `\|log(1−wp)\| ≤ log 2` for the limit at the origin.  Neither depends on §8; what waits on §8 is the identification of `Ξ_{μ_{f,1}}` with `d₁χ` | §10 `cor:scalar-rigidity` | `ScalarRigidity.xiTransform`, `hasDerivAt_integral_log`, `xi_logDeriv`, `xi_mul_deriv`, `hasDerivAt_xiTransform_zero`, `tendsto_integral_log` |
| **`cor:scalar-rigidity`'s rigidity**: `Ξ_μ = Ξ_ν` near the origin forces `μ = ν`.  The moment transform is its moment series — the geometric series is dominated by the constant-in-`p` sequence `(\|w\|b)^ℓ`, so the sum passes through the integral — hence analytic at the origin with the moments as Taylor coefficients; equal transforms therefore give equal series, equal moments, and, by `MomentDeterminacy`, equal measures.  Equality of `Ξ` reduces to equality of moment transforms because `Ξ(w)/w` is the exponential factor, which never vanishes.  The corollary's `μ_{f,1} = μ_{g,1} ⟺ g(ct) = f(t)` is this once §8 identifies `Ξ_{μ_{f,1}}` with `d₁χ` | §10 `cor:scalar-rigidity` | `ScalarRigidity.ext_of_xiTransform_eq`, `ext_of_momentTransform_eq`, `hasFPowerSeriesAt_momentTransform`, `hasSum_momentTransform`, `abs_moment_le` |
| **§8 `thm:global-staircase` at rank one, over `eq:exact-power-sums` alone.**  The paper reaches the limit measure through `thm:exterior-cluster`; at `k = 1` that is not needed, because the scalar power sums are *exactly* affine in `n` rather than affine up to `O(q^n)`.  Dividing `∑ρ^ℓ = nm_ℓ + γ_ℓ` by the number `n-1` of zeros gives `m_ℓ + (m_ℓ+γ_ℓ)/(n-1)`, so the normalized power sums converge with no asymptotic input at all, and `EmpiricalMeasure` turns that into weak convergence.  Existence of the limit is compactness of the probability measures on a compact interval plus weak continuity of each moment: the cluster point's `ℓ`th moment is a cluster point of a convergent real sequence, hence its limit.  No subsequence survives into the statement | §8 `thm:global-staircase` at `r = 1`; the input `cor:scalar-rigidity` waits on | `ScalarLimit.exists_scalarLimit`, `exists_limit_of_moment_tendsto`, `continuous_moment`, `tendsto_normalized_affine` |
| **`Ξ_μ(w) = w·exp(∑_{ℓ≥1} m_ℓ w^ℓ/ℓ)`**, which is `eq:exterior-log-product` read as a formula for the transform rather than for `𝔛_k`.  The interchange is uniform, not dominated: Mathlib's truncation bound for the logarithm's series gives `\|∑_{i<N}(wp)^{i+1}/(i+1) + log(1-wp)\| ≤ \|wp\|^{N+1}/(1-\|wp\|)`, and `\|wp\| ≤ \|w\|b` for every `p` in the support, so one geometric bound serves at every point and survives integration.  Hence a germ presented as `w·exp(L)` whose exponent carries the measure's log-moment series **is** `Ξ_μ` — applied to `d₁χ`, whose log-moment series is `eq:scalar-moments`, that is `Ξ_{μ_{f,1}} = d₁χ` | §10 `cor:scalar-rigidity`, the identification | `ScalarLimit.hasSum_log_moment`, `xiTransform_eq_exp_tsum`, `eq_xiTransform_of_hasSum`, `xiTransform_eq_of_moment_eq`, `summable_logMoment` |
| **`cor:scalar-rigidity`'s dilation equivalence**, with the measures replaced by the moments that determine them.  It collapses to one observation: `m_ℓ = [w^{ℓ-1}](q'p)` is a *logarithmic* derivative, and a logarithmic derivative does not see a constant factor — `(cq)'(cq)^{-1} = q'q^{-1}` exactly, so the moments are dilation invariant with no computation.  Conversely equal logarithmic derivatives make `q_gp_f` have zero derivative, hence constant over a torsion-free ring, giving `χ_g = cχ_f`; and `χ_g = cχ_f` and `h_f = rescale c h_g` are the same statement, by uniqueness of the compositional inverse.  The constant produced is the paper's `c = d₁(f)/d₁(g)` | §10 `cor:scalar-rigidity`, the equivalence | `ScalarDilation.moment_eq_iff_exists_dilation`, `logDeriv_eq_of_C_mul`, `C_mul_of_logDeriv_eq`, `inverse_eq_smul_of_rescale`, `rescale_of_inverse_eq_smul`, `subst_eq_of_subst_eq_X`, `eq_C_of_derivative_eq_zero` |
| **The germ-agreement step of `cor:scalar-rigidity`**: two functions with the same logarithmic derivative on an interval and the same normalization at its endpoint are equal there.  The quotient has zero derivative, so the mean value theorem makes it constant, and the limit pins the constant.  This is what "the two germs `Ξ_{μ_{f,1}}` and `d₁χ` agree" asserts, once §8 supplies that they *have* the same logarithmic derivative | §10 `cor:scalar-rigidity` | `ScalarRigidity.eq_of_logDeriv_eq_on_Ioo` |
| **The selected cluster, and its stability**: a zero count's displayed roots **exhaust** the solutions of modulus below the radius, so the cluster it selects is the smallest-modulus one; and both the count and the cluster survive a small change of level — Rouché carries the factorization, and the compact annulus above the witness radius carries no solution of any nearby level.  Through `w(p) = 1 − 1/p` the same holds in the paper's parameter | §6 `thm:exterior-cluster`, §9 `lem:bulk-two-channel` | `LevelStability.ZeroCountOn.nodes_exhaust`, `exists_eventually_zeroCountOn`, `exists_eventually_zeroCountOn_param` |
| **The count is the same at every parameter of a connected set.**  A count whose zero-free annulus is closed at the outer radius survives a change of level *at that radius*, so the count is a locally constant function of the parameter; a locally constant `ℕ`-valued function on a preconnected set is constant, the two level sets being covered by their own open neighbourhoods and a point of both carrying two values.  That is the uniform-over-an-interval statement, with connectedness doing what a finite subcover would | §6 `thm:exterior-cluster`, §9 `lem:bulk-two-channel` | `LevelStability.count_eq_of_isPreconnected`, `ZeroCountOnCl`, `eventually_zeroCountOnCl`, `eq_of_locallyConstant` |
| **A simple solution moves continuously with the level**, and a **continuous root selection exists**: around a simple solution alone in a closed disk, every nearby level has exactly one solution there — Rouché, with the perturbation a constant — so choosing it gives a function continuous at that parameter, since the count at radius `min ε r₀` produces a solution the uniqueness at `r₀` forces to be the chosen one.  Feeding those nodes to the cluster weight gives the **amplitude continuous, positive, and bounded below on a compact set** | §6 `thm:exterior-cluster` | `LevelStability.eventually_exists_root_near`, `exists_continuousAt_root`, `ClusterUniform.exists_pos_le_clusterWeight` |
| **`D_{n,k}(p_r) > 0` without real-rootedness**: positive leading coefficient of `P_{n,k}` plus no parameter zero at or above `p_r` — the reduction that needs least | §7 `cor:staircase-critical-positive` | `StaircaseFactor.staircaseMinor_pos_of_no_root_ge`, `eval_pos_of_no_root_ge` |
| **`D_{n,k}(p_r) > 0` reduced to two inputs**: `P_{n,k}` splits with positive leading coefficient, and every root is below `p_r` | §7 `cor:staircase-critical-positive` | `StaircaseFactor.staircaseMinor_pos_of_roots_lt` |
| A real polynomial splitting with positive leading coefficient is positive right of its largest root | §7, the elementary half | `StaircaseFactor.eval_pos_of_roots_lt` |
| Every pencil coefficient of positive index carries a factor `p`; base change commutes with the pencil inverse | §10 `sec:scalar`; §3 | `StaircaseFactor.coeff_pencilInv_eq_mul`, `pencilInv_map` |
| **Positivity fails on the finite Pólya-frequency class**: `D_{4,1}(1/2) = −1/4` for `f(t) = (1−t)²` | §1 `eq:product-intro` vs §7 — why the paper's hypotheses are load-bearing | `FinitePF.not_staircase_pos_of_isFinitePF`, `Fex_four` |
| **A totally nonnegative matrix has no negative eigenvalue** — `det(1+sA) ≥ 1` for `s ≥ 0`, so `det(tI+A) > 0` for `t > 0` | §3 `prop:degree-parity`, the nonnegativity half of Pinkus Cor. 5.5 | `TotallyNonneg.charpoly_roots_nonneg`, `det_smul_one_add_pos` |
| **Compound matrices** `∧^r A` and their multiplicativity `∧^r(AB) = (∧^r A)(∧^r B)` — Cauchy–Binet, and the object the reality half runs Perron–Frobenius on | §3 `prop:degree-parity` | `TotallyNonneg.compound`, `compound_mul`, `compound_entry_nonneg` |
| **Perron–Frobenius, existence**: a strictly positive matrix has a strictly positive eigenvalue with a strictly positive eigenvector.  By Collatz–Wielandt and compactness — **no fixed point theorem**, which Mathlib does not have | §3 `prop:degree-parity`, the primitive the reality half consumes | `PerronFrobenius.exists_perron_eigenvector` |
| Its machinery: the Collatz–Wielandt witness pairs are closed in `[0,M] × Δ`, so the scalars attain their supremum | §3 | `PerronFrobenius.isClosed_cwPairs`, `isCompact_cwSet`, `cw_le_entrySum` |
| **The Perron root is the spectral radius**: every complex eigenvalue has `‖λ‖ ≤ r`, by Collatz–Wielandt on the modulus vector | §3 | `PerronFrobenius.norm_le_perronRoot` |
| **Geometric simplicity**: the real eigenspace at the Perron root is the line through the positive eigenvector | §3 | `PerronFrobenius.perron_eigenvector_unique` |
| **Strict dominance**: the Perron root is the *only* eigenvalue of maximal modulus | §3 | `PerronFrobenius.eq_perronRoot_of_norm_eq` |
| At the Perron root a Collatz–Wielandt inequality is forced to be an equality | §3 | `PerronFrobenius.mulVec_eq_perronRoot_smul` |
| **Equality case of the triangle inequality over `ℂ`**: `‖∑u‖ = ∑‖u‖` makes every term a nonnegative real multiple of the total | §3, via real parts rather than `SameRay` | `PerronFrobenius.norm_smul_eq_of_norm_sum_eq` |
| A positive matrix sends a nonzero nonnegative vector to a strictly positive one | §3 | `PerronFrobenius.mulVec_pos_of_nonneg_ne_zero` |
| The compound of a totally positive matrix has a Perron root | §3, the step Perron–Frobenius was needed for | `PerronFrobenius.exists_perron_compound` |
| **The compound of a triangular matrix is triangular**, with the `r`-fold products of the diagonal on its diagonal | §3, the mathematical content of the compound-spectrum step | `TotallyNonneg.compound_upperTriangular`, `compound_diag` |
| Off-diagonal minors of a triangular matrix vanish; diagonal minors are the products | §3 | `TotallyNonneg.det_submatrix_eq_zero_of_lt`, `det_submatrix_diag_of_upperTriangular` |
| **The spectrum of a triangular compound**: `charpoly (∧^r T)` splits with the `r`-fold products of `T`'s diagonal as its roots, one per increasing selection | §3, the eigenvalue statement the reality argument runs on | `TotallyNonneg.charpoly_compound_of_upperTriangular` |
| A selection-triangular matrix has determinant the product of its diagonal, and its charpoly splits — the order transport `det_of_upperTriangular` would need is avoidable | §3 | `TotallyNonneg.det_eq_prod_diag_of_selection_triangular`, `charpoly_of_selection_triangular` |
| **The compound is a monoid map**, so `charpoly (∧^r A)` is a similarity invariant | §3 | `TotallyNonneg.compound_one`, `charpoly_compound_conj` |
| Reality of the spectrum at `n = 2`, from `(a−d)² + 4bc ≥ 0` | §3, the smallest instance, proved directly | `TotallyNonneg.charpoly_roots_card_two` |
| **Reality of totally nonnegative spectra**: the characteristic polynomial of a totally nonnegative real matrix splits over `ℝ`, at every rank.  With the nonnegativity row above, this is Pinkus Cor. 5.5 in full | §3 `prop:degree-parity` | `Smoothing.charpoly_roots_card_of_minorsNonneg`, `MathlibGaps.eigenvalues_real_nonneg` |
| **Generalized Vandermonde positivity**: `det[x_i^{k_j}] > 0` for `0 < x_1 < ⋯ < x_m` and `k_1 < ⋯ < k_m`, and the matrix is totally positive — via Mathlib's Descartes' rule of signs, since Mathlib has no Schur polynomials and no Jacobi–Trudi | §3, the totally positive family everything downstream is tested against | `GenVandermonde.det_genVandermonde_pos`, `minorsPos_genVandermonde`, `det_genVandermonde_pos_iff` |
| Its two supports: the determinant is nonvanishing on the cone, and the cone of increasing positive nodes is convex, so one evaluation pins the sign; and `signVariations P < P.support.card`, the Descartes bridge lemma Mathlib does not state | §3 | `GenVandermonde.det_genVandermonde_ne_zero`, `convex_incCone`, `continuous_det_genVandermonde`, `signVariations_lt_card_support` |
| **The strictly-positive machinery is inhabited**: a generalized Vandermonde matrix has a Perron root at every compound order | §3, non-vacuity of `MinorsPos` | `Smoothing.genVandermonde_perron_nonvacuous`, `GenVandermonde.minorsNonneg_genVandermonde` |
| **The smoothing kernel `[t^{(i-j)²}]` is strictly totally positive** for `0 < t < 1` — a positive diagonal conjugate of the generalized Vandermonde `[(q^i)^j]` at `q = t^{-2}` — and tends entrywise to the identity | §3, the kernel the reality proof smooths with | `Smoothing.minorsPos_gaussKernel`, `gaussKernel_eq_diagConj`, `tendsto_gaussKernel` |
| **The compound dichotomy**: every compound of `G_t A G_t` is entrywise positive as soon as it is nonzero, whatever the rank of `A` — which is what makes Whitney's density theorem unnecessary | §3, the step that replaces the density argument | `Smoothing.compound_smoothed_pos`, `pos_of_pos_mul_mul_pos` |
| **One triangular form serving every compound order at once**, which is what comparing orders needs — the triangularization does not depend on `r`, so the quantifier belongs inside the existential | §3 | `TotallyNonneg.charpoly_compound_complex` |
| **Non-vacuity**: the generalized Vandermonde family is totally nonnegative at every order, so the reality theorem has instances at every size | §3 | `Smoothing.genVandermonde_charpoly_roots_card` |
| **The ordering argument**: with eigenvalues sorted by decreasing modulus, no `r`-fold product beats the first `r`, so strict dominance of the Perron root makes each product real | §3, the last step of Gantmacher–Krein | `GantmacherKrein.prod_le_prod_topSel`, `exists_charpoly_eq_prod_of_compound_pos` |
| A root of a characteristic polynomial has an eigenvector; the charpoly of a triangular matrix is `∏(X − T i i)` | §3 | `GantmacherKrein.exists_eigenvector_of_charpoly_root`, `charpoly_eq_prod_diag_of_upperTriangular` |
| **The coefficients of `Matrix.charpoly` are continuous in the matrix**, `coeff_mul` being a finite sum | §3, what carries an entrywise matrix limit to the polynomials | `SplitLimit.coeffContinuous_charpoly`, `CoeffContinuous.prod` |
| **A coefficientwise limit of split polynomials splits** — the split monic degree-`n` real polynomials are closed — over Mathlib's `Polynomial.cauchyBound` for the uniform root bound and `IsCompact.tendsto_subseq` for the extraction | §3, the limiting step | `SplitLimit.card_roots_of_tendsto_coeff` |
| Every principal minor of a totally nonnegative matrix is nonnegative | §3 | `TotallyNonneg.principal_det_nonneg` |
| **`sinhc(xi) = sinc x`**, and `sinhc` is continuous (`sinc`'s continuity is Mathlib's `Real.continuous_sinc`) | §5 `lem:weighted-divdiff` | `Sinhc.sinhc_mul_I`, `Sinhc.continuous_sinhc` |
| **The symmetrized divided difference of `Ae^{−cw}` is `−2Ac·sinhc(cw)`** — the mechanism behind the sinc profile | §5 `lem:weighted-divdiff` | `Sinhc.oddPart_exp`, `weightedQuot_eq` |
| **`Q(w)/Q(0) = (p_c/p)·sinhc(cw)`** exactly, for the exponential model | §5 `eq:weighted-critical`, `eq:weighted-sinc` | `Sinhc.weightedQuot_div_crit` |
| Chart inversion `p(iy) = p_c − λ/n²` at `y = y_n(λ)`, and `N_n y_n/τ → π√(λ/𝒞)` | §5 `lem:weighted-divdiff` | `Sinhc.paramChartIm_edgeHeight`, `tendsto_edgeHeight_scaled` |
| **`eq:weighted-sinc` for the exact exponential model**: the edge ratio `→ sinc(π√(λ/𝒞))` | §5 `eq:weighted-sinc`, §7 `eq:staircase-sinc` | `Sinhc.tendsto_edgeRatio_exact` |
| **Finite ASWE**: the Toeplitz matrix of `∏(1+y_ν t)`, `y_ν ≥ 0`, has every increasing-selection minor nonnegative | §3 `lem:strict-pf`, finite case | `ToeplitzMul.minorsNonneg_rootProd` |
| Every minor of one root factor is nonnegative (only the identity permutation contributes) | §3, the bidiagonal step | `Bidiagonal.rootFactor_minor_nonneg` |
| Identity has nonnegative minors; strictly monotone maps with equal image coincide | §3, the finite-ASWE base case | `Bidiagonal.minorsNonneg_one`, `strictMono_eq_of_image_eq` |
| `T(∏_ν(1+y_ν t)) = ∏_ν` root factor, and Cauchy–Binet closure `MinorsNonneg` under products | §3 `lem:strict-pf`, the finite-ASWE chain | `ToeplitzMul.toeplitzLower_rootProd`, `Bidiagonal.MinorsNonneg.mul` |
| **Toeplitz of a product** `T(a)·T(b) = T(a⋆b)`, exactly on the finite truncation, and `T(1+xt)` is the root factor | §3 `lem:strict-pf`, the finite-ASWE route | `ToeplitzMul.toeplitzLower_mul`, `toeplitzLower_rootFactor` |
| Root factor `1 + xt` is totally nonnegative: unit determinant, nonnegative entries and `2×2` minors | §3 `lem:strict-pf`, the finite-ASWE route | `Bidiagonal.det_rootFactor`, `rootFactor_two_minor_nonneg` |
| **`eq:exp-vandermonde` at general `n`**: `det[a_{k+j−i}] = γ^{nk}·∏_{i<j}(j−i)/∏_j(k+j)!` for `n ≤ k+1` | §3 `eq:exp-vandermonde` | `ExpVandermonde.expVandermonde` |
| Monic family of degree `i` has the Vandermonde determinant — the "clearing factorials" step in general form | §3 `eq:exp-vandermonde` | `ExpVandermonde.det_monic_eval_eq_pow` |
| Vandermonde value at consecutive nodes `∏_{i<j<n}(j−i) = ∏_{j<n} j!` — the numerator of `eq:exp-vandermonde` | §3 `eq:exp-vandermonde` | `ExpVandermonde.prod_gaps_eq_prod_factorial` |
| Exponential Toeplitz determinant `det[a_{k+j−i}] = γ^{nk}∏j!/∏(k+j)!` at `n = 1, 2`, and its positivity at `γ > 0` | §3 `eq:exp-vandermonde`, `eq:strict-rect` | `ExpVandermonde.expVandermonde_two`, `expCoeff_pos` |
| Empirical Stieltjes transform `∑_j (z−ρ_j)⁻¹ = logDeriv ∏_j (w−ρ_j)`, in both sign conventions | §8 `eq:staircase-Stieltjes`, finite form | `Stieltjes.logDeriv_prod_sub`, `neg_logDeriv_prod_sub` |
| One-packet divided difference `H(ξ₊)/f'(ξ₊) + H(ξ₋)/f'(ξ₋) = (H/u)[ξ₊,ξ₋]`, and its identity with `dslope` | §6 `eq:packet-omit-one`, `prop:packet-sum` (i) at one packet | `PacketSum.packet_omit_one`, `packet_omit_one_eq_dslope` |
| Desnanot–Jacobi condensation at `3×3` | §3 `eq:Toda`, base case | `Condensation.det_condensation_three` |
| **Desnanot–Jacobi condensation**, general `n`: the `2×2` corner minor of `adjugate A` is `det A ·` the interior minor — over every commutative ring, with no integral domain and no condition on `det A` | §3 `lem:jt-toda`, `eq:Toda` | `Shields.desnanot_jacobi_adjugate`, re-exported by `Condensation` |
| `det(auxN A)` is the `2×2` adjugate corner minor, by Weinstein–Aronszajn | §3 | `Shields.det_auxN`, re-exported by `Condensation` |
| `det(A·auxN A) = (det A)²·det(interior)` — the first determinant reduction of Jacobi's construction | §3, toward general Desnanot–Jacobi | `Shields.det_mul_auxN_eq_interior`, re-exported by `Condensation` |
| Expansion along a basis-vector column | §3 | `Shields.det_of_basis_column`, re-exported by `Condensation` |
| **`eq:Toda` at `k=2`**: `D_{n,2}² = D_{n+1,2}D_{n−1,2} + D_{n,1}D_{n,3}`, by condensation on the `3×3` staircase matrix | §3 `lem:jt-toda`, `eq:Toda` | `Condensation.toda_rank_two`, `staircaseMinor_three` |
| Rank-two minor `D_{n,2} = B_n² − B_{n+1}B_{n−1}`, and `eq:Toda` at `k=1` | §3 `lem:jt-toda`, `eq:Toda` | `Condensation.staircaseMinor_two`, `toda_rank_one` |
| Staircase minor `D_{n,k}(p) = det[B_{n−i+j}(p)]` as a definition, with `B_m = 0` for `m < 0` | §1 `eq:staircase-intro` | `Staircase.staircaseMinor` |
| `D_{n,1}(p) = B_n(p)`, and `B_n(p) = p^n` for the degenerate symbol `h(t)=t` | §1, §10 | `Staircase.staircaseMinor_one`, `pencilInv_degenerateSymbol` |
| Cauchy–Binet `det(AB) = ∑_S det A_{•,S} det B_{S,•}` | a prerequisite of §3 `lem:strict-pf`, not that lemma — see below | `Andreief.det_mul_eq_sum_increasing` |
| Andréief/Gram `det[⟨F_i,G_j⟩] = ∑_f det[F_i(f_a)] det[G_j(f_a)]`, and its `k!` symmetrized form | §6 `eq:andreief-staircase` (algebraic core) | `Andreief.det_gram_eq_sum_increasing`, `factorial_mul_det_gram` |
| **`eq:andreief-staircase` itself**: `det[B_{n−i+j}]_{i,j} = (−1)^{k(k−1)/2}/(k!(2πi)^k)·∮⋯∮ Δ(t)² ∏_a G(t_a)t_a^{−n−k} dt_a`, the `k` variables on `|t_a| = ρ`, for `B_m` the coefficient integral of any `G` continuous on that circle and any `n : ℤ` | §6 `eq:andreief-staircase` | `ContourAndreief.det_staircase_eq_circleIntegralPow` |
| The `k`-fold contour integral, and Fubini on it: `∮⋯∮ ∏_a f_a(t_a) dt = ∏_a ∮ f_a` | §6, the step turning the `k` coefficient integrals into one `k`-fold integral | `ContourAndreief.circleIntegralPow`, `circleIntegralPow_prod` |
| Permuting the `k` contour variables leaves the integral fixed, the polycircle measure being a product of equal factors | §6, the symmetrization that supplies the `1/k!` | `ContourAndreief.circleIntegralPow_comp_perm` |
| The two Vandermonde evaluations, `∑_σ sgn(σ)∏_j t_j^{σ(j)} = Δ(t)` and its descending counterpart, with `sgn(rev) = (−1)^{k(k−1)/2}` | §6, where the `(−1)^{k(k−1)/2}` of `eq:andreief-staircase` comes from | `ContourAndreief.sum_sign_prod_pow`, `sum_sign_prod_zpow_neg`, `sign_finRevPerm` |
| **Deforming a contour past a cluster of simple poles**: `∮_{|z|=R} g − ∮_{|z|=ρ} g = 2πi ∑_i b_i`, for `g` regular on the closed annulus apart from finitely many distinct simple poles `a_i` strictly inside it, each given as `b_i = lim_{z→a_i}(z−a_i)g(z)`. No decomposition of `g` is assumed | §6, the contour deformation in the proof of `thm:exterior-cluster` (iii) | `ResidueDeform.circleIntegral_deform_of_simplePoles` |
| The regular part, constructed: subtract every principal part and fill in the removable singularities, and the result is differentiable across each pole | §6, what makes the deformation dischargeable rather than a restatement | `ResidueDeform.regularPart`, `differentiableAt_regularPart`, `differentiableOn_update_sub_principalPart` |
| The same deformation from an integrand already split as regular part plus principal parts | §6, for a caller holding the split | `ResidueDeform.circleIntegral_deform_simple_poles` |
| A pole outside the closed disk contributes nothing — the case `circleIntegral.integral_sub_inv_of_mem_ball` leaves open | §6, the inner circle of that deformation | `ResidueDeform.circleIntegral_sub_inv_of_lt` |
| ML bound for the polycircle: an integrand bounded by `C` on `|t_a| = ρ` has `k`-fold integral of modulus at most `(2πρ)^k C` | §6, the tail estimate of `thm:exterior-cluster` (iii) | `ContourTail.norm_circleIntegralPow_le` |
| The tail is geometric: with `s < R` the moduli of a selected pole and of the outer contour, an outer term normalized by the residue scale is at most `(2πR)^ℓ M (s/R)^n`, and tends to `0` | §6, the `O(q_K^n)` of `eq:exterior-determinant-asymptotic` | `ContourTail.norm_circleIntegralPow_outer_div_le`, `tendsto_circleIntegralPow_outer` |
| **`eq:exterior-determinant-asymptotic` at `k = 1`**, assembled end to end from the natural hypotheses — `G` regular on the punctured annulus with one simple pole `w` of residue `b` — with no decomposition supplied: `‖B_n + b w^{−n−1}‖ ≤ M R^{−n}`, hence `B_n = 𝒜₁𝔯₁^{−n}(1 + O(q^n))` with `q = ‖w‖/R < 1` and the constant `M‖w‖/‖b‖` explicit | §6 `thm:exterior-cluster` (iii), rank one | `RankOneExterior.rankOne_residue_bound`, `rankOne_relative_bound` |
| Peeling one contour: `∮⋯∮_{k+1} F = ∮_{|t|=ρ} (∮⋯∮_k F(t,·))`, Fubini for the polycircle with no residual constant | §6, the slot-wise view of the `k`-fold deformation | `ContourFubini.circleIntegralPow_succ` |
| `Δ(t)²` in the monomial basis, and the `k`-fold integral as a double sum over pairs of permutations of *products of one-variable* integrals: `∑_{σ,τ} sgn σ sgn τ ∏_a ∮ G(t)t^{σ(a)+τ(a)+e}dt` | §6, what makes the deformation of `thm:exterior-cluster` (iii) slot-by-slot | `ClusterResidue.vandermondeProd_sq_eq_sum`, `circleIntegralPow_vandermondeSq` |
| The subset decomposition: when each slot splits into outer integral plus residue sum, the double sum expands over the subsets of slots | §6, the sum over `0 ≤ ℓ ≤ k` and `S ⊂ E_k(z)` | `ClusterResidue.permPairSum_add` |
| **The residue selection**: resumming `σ, τ` against an assignment `φ` of poles to slots returns `Δ(a∘φ)²`, so a repeated pole is annihilated and the `k!` injective assignments are equal — value `c^k k! Δ(a)² ∏_i b_i a_i^e` | §6, the double zero of `Δ(t)²` on `t_a = t_b`, and the cancellation of `1/k!` | `ClusterResidue.permPairSum_residue` |
| One slot deformed with its monomial weight: `∮_ρ G(z)z^m = ∮_R G(z)z^m − 2πi ∑_i b_i a_i^m` | §6, each factor of the expanded staircase integral | `ClusterResidue.circleIntegral_zpow_deform` |
| **The `k`-fold residue decomposition itself**: `∮⋯∮ Δ(t)²∏_a G(t_a)t_a^e = (−2πi)^k k! Δ(a)² ∏_i b_i a_i^e + ∑_{∅≠T} (terms with `T` variables left on `|t|=R`)`, for `a` a cluster of `k` distinct simple poles of `G` in the annulus | §6 `thm:exterior-cluster` (iii), the deformation | `ClusterResidue.circleIntegralPow_cluster_split` |
| The same for the staircase minor, with the sign: `(−2πi)^k k!` against the Andréief prefactor leaves `(−1)^{k(k−1)/2+k} = (−1)^{k(k+1)/2}`, the sign of `eq:exterior-amplitude` | §6 `eq:exterior-amplitude` | `ClusterResidue.det_staircase_cluster_split` |
| The tail: `(k!)²` terms, each a product of `k` bounded slots, summed over the nonempty subsets to `(k!)²((c_X + c_Y)^k − c_Y^k)`; the outer slot's ML bound `2πR·MR^m` and the exponent window `[e, e+2(k−1)]` | §6, the `O(q_K^n)` of `eq:exterior-determinant-asymptotic` | `ClusterResidue.norm_permPairSum_le`, `norm_permPairSum_outer_sum_le`, `norm_circleIntegral_zpow_le`, `permPairExp_mem_Icc` |
| The window bound `sup_{m ∈ [e, e+N]} r^m = r^e(max(1,r))^N`, and the two slot constants it produces: `c_X = 2πR·M·R^e(max(1,R))^{2(k−1)}` and `c_Y = 2π·B·s₀^e(max(1,s))^{2(k−1)}` | §6, the constants of the tail estimate | `ClusterResidue.zpow_le_window`, `outerSlotBound`, `residueSlotBound`, `norm_outer_slot_le`, `norm_residue_slot_le` |
| **The tail is geometric**: at `e = −n−k` it is at most `(k!)²c_Y^k((1 + C(s₀/R)^{n+k})^k − 1)` with `C` free of `n` and `s₀ < R`. The scale is `c_Y^k`, **not** the leading term: the two differ by `∏_i(‖a_i‖/s₀)^{n+k}`, so this is `1 + O(q^n)` only when the selected moduli are equal | §6, the `O(q_K^n)` of `eq:exterior-determinant-asymptotic`, reached against the residue scale | `ClusterResidue.norm_cluster_tail_le`, `outerSlotBound_eq_geom`, `norm_cluster_tail_geom_of_order` |
| The residue of the pencil symbol `(1−zh)^{−1}` at a simple solution of `h(t)=1/z` is `1/(zf'(w))`, `f = 1−h` | §6, what makes the leading term `eq:exterior-amplitude` rather than an abstract residue product | `ClusterResidue.tendsto_sub_mul_pencilSymbol` |
| **`eq:exterior-amplitude` itself**: with `G = (1−zh)^{−1}` and `a` a cluster of `k` distinct simple solutions of `h(t)=1/z`, the `ℓ = 0` term is `𝒜_k(z)·𝔯_k(z)^{−n}` with `𝒜_k = (−1)^{k(k+1)/2}z^{−k}∏_{i<j}(a_j−a_i)²/∏_i f'(a_i)a_i^k` and `𝔯_k = ∏_i a_i` — no unidentified factor | §6 `eq:exterior-amplitude` | `ClusterResidue.exteriorAmplitude`, `det_staircase_cluster_amplitude`, `leading_eq_amplitude` |
| **A tail term, pole-resolved**: writing a residue slot as a contour integral through the dummy factor `z^{−1}` makes every slot one, so the term is a single `k`-fold integral of the Andréief sum over assignments, with `Δ` at the mixed point set — contour variables on `T`, poles off it. This is the paper's `Δ(S ∪ {u_1,…,u_ℓ})²` | §6, the displayed tail integrand of `thm:exterior-cluster` (iii) | `ClusterResidue.permPairSum_atoms`, `mixPoint`, `mixWeight`, `tail_term_eq_mixed` |
| An assignment sending two residue slots to the same pole is annihilated — two equal entries of the mixed `Δ`. The per-slot bound had lost this, and those terms are the ones that grow | §6, the double zero of `Δ(t)²` on `t_a = t_b`, in the tail | `ClusterResidue.vandermondeProd_mixPoint_eq_zero` |
| **The pole-resolved comparison**: for an assignment injective on the residue slots, the mixed point set's power product is at most `((s/R)^{−e})^{|T|}` times the leading term's — at `e = −n−k`, one factor of `(s/R)^{n+k}` per variable left on the outer contour, measured against a residue at *its own* pole. Tight: `R^e = (s/R)^{−e}s^e` exactly | §6, the `(s_k/R)^n` per-variable comparison of `thm:exterior-cluster` (iii) | `ClusterResidue.prod_norm_mixPoint_zpow_le`, `norm_mixed_term_le`, `norm_mixed_term_le_order` |
| **`eq:exterior-determinant-asymptotic` at a fixed `z`**: `‖D_{n,k}/(𝒜_k𝔯_k^{−n}) − 1‖ ≤ C(s/R)^{n+k}` with `C` free of `n` — `2^k` subsets, `k^k` assignments, `(2πR)^k` from the ML bound, `(2R)^{k(k−1)}` from the mixed Vandermonde, `max(M, B/R)^k` from the slot weights, against `k!(2π)^k` and the leading term's own modulus. The power product `∏_i‖a_i‖^{−n−k}` cancels between the two sides | §6 `eq:exterior-determinant-asymptotic`, at the `z` where the data is given | `ClusterResidue.relative_error_le_geom_fixed_z`, `relative_error_amplitude_le_geom_fixed_z` (the same with the denominator written as `𝒜_k𝔯_k^{−n}`), `norm_tail_sum_le`, `norm_sum_mixed_le`, `norm_vandermondeProd_le`, `ContourAndreief.sum_card_Ioi` |
| The decomposition run at `k = 1` lands on the identity `RankOneExterior` derives straight from `ResidueDeform`, and `𝒜_1 = −1/(zf'(w)w)` | §6, cross-check of sign, prefactor and the `k!` cancellation | `ClusterResidue.cluster_split_rankOne`, `exteriorAmplitude_one`, `prod_norm_mixPoint_empty` |
| Pencil recurrence `B_n(p) = p ∑_{j=1}^n (−1)^{j+1} d_j B_{n−j}(p)` | §10 `sec:scalar`, §1 `eq:GF-intro` | `PencilRecurrence.pencil_recurrence` |
| Geometric form `B_n(p) = ∑_{ℓ=1}^n p^ℓ [t^n]h^ℓ`, and that the two agree | §10, proof of `lem:reversed-inverse` | `PencilRecurrence.pencil_geometric`, `pencil_recurrence_eq_geometric` |
| `B_n` has degree `n` in `p` with leading coefficient `d₁^n` | §10 `sec:scalar` | `PencilRecurrence.pencilPoly_leadingCoeff` |
| Inverse coefficients `χ(w) = w/d₁ + (d₂/d₁³)w² + O(w³)` | §10 `sec:scalar` | `ScalarRankOne.chi_coeff_one`, `chi_coeff_two` |
| Rank-one moment and constant `m₁ = −γ₁ = d₂/d₁²` | §10 `eq:scalar-moments` | `ScalarRankOne.scalarMoment1_eq`, `scalarGamma1_eq` |
| Exact centroid `(n−1)⁻¹ ∑_j ρ_{n,j} = d₂/d₁²` for `n ≥ 2` | §10 `cor:exact-centroid` | `ScalarRankOne.exact_centroid_of_chi` |

The harmonic identity, the neutral shift, and the constant reductions were
cross-checked symbolically/numerically before formalization
(`../scripts/lean-verify/verify_lean_identities.py`, 59 assertions).  The rank-one
block carries two more: `verify_scalar_centroid_certificates.py` re-derives the
`linear_combination` certificates and the two inverse coefficients symbolically,
and `verify_scalar_centroid_paper.py` computes the actual zeros of `Q_n` for three
concrete symbols and confirms the centroid is `d₂/d₁²` at every `n`, so the Lean
statement is checked against the paper's claim and not only against itself.

`ScalarRankOne` carries `eq:exact-power-sums` as the hypothesis `hpow`, and
`ReversedInverse` now **proves** that identity, so the hypothesis is a theorem at
the general symbol rather than an assumption.  The chain is
`coeff_pow_eq_coeff_reversed` (the residue substitution `w = h(t)`, `t = χ(w)`),
`coeff_logDeriv_q_eq` (`eq:scalar-moments`, by Lagrange--Bürmann at the primitive
of `u'v`), and `power_sum_eq` (the assembly, by Newton's identity plus a
congruence transfer).  Everything downstream in `ScalarRankOne` — the inverse
coefficients, both rank-one constants, and the closed form `d₂/d₁²` — is derived
as before; `exists_power_sum_one` still certifies `hpow` is satisfiable, which is
now a cheap consistency check rather than the only thing standing behind it.

The two modules are **not** wired together, deliberately.  `ScalarRankOne` states
its results over bare reals `d₁, d₂, c₁, c₂, ρ`, while `ReversedInverse` states
its over `PowerSeries`, and joining them means building the reversed array as a
polynomial and identifying its roots with `thm:odd-staircase`'s — a link neither
module needs for its own statements.

The **main hierarchy theorem** (§2 `thm:main-hierarchy`) is assembled in `Main` as
ten `main_*` theorems — seven statements and three non-vacuity companions — of
which `main_edge_sinc` alone takes the analytic bundle.  The edge-scale
identity, the edge zero lattice and the first edge zero are derivations from the
proven core over plain positivity hypotheses on the critical data.  The endpoint
positivity is stated over the symbol coefficients and four facts about them —
`d_0 = 1`, odd rank, total nonnegativity of the Toeplitz windows with positive
determinant, and the confinement of the parameter zeros below `p_r` — of which
only the last is the paper's analytic input.  That last one, `hedge`, is the tree's
single unproved hypothesis outside the bundle, and it is now known **not** to be
reachable from the Sturm structure: `SturmEdge.staircase_edge_iff` proves it
equivalent to the `cor:staircase-critical-positive` it is used to prove, so
interlacing cannot deliver it.  What interlacing gives is confinement to `(0,1)`,
and `p_r = (1 − f(τ̂_r))^{-1}` with `f(τ̂_r) < 0` sits strictly inside `(0,1)`, so
`x < 1` never reaches `x < p_r`.  The input is §7 `thm:hierarchy`.

`EdgeMonotone` narrows that input to a single inequality.  The array has an
**edge** — the supremum of the largest parameter zeros, which exists for any
Sturm family because interlacing makes that sequence strictly increasing and
`(0,1)` bounds it.  Every zero of every `P_{n,k}` lies strictly below the edge,
the strictness coming from the monotonicity rather than from any estimate, and no
smaller number bounds them all.  So `confinement_iff` reads `hedge` as
`edge ≤ p_r`, and `roots_lt_of_roots_le` makes even the non-strict bound suffice,
which is what a limit delivers.  The two bounds that locate the edge are isolated
as hypotheses of `edge_le_of_eventually_no_root` (how `lem:staircase-supercritical`
enters) and `le_edge_of_tendsto_root` (how the local edge zeros enter); those two
statements are the whole of what remains outstanding in the confinement paragraph.

`EdgeAsymptotic` carries the first of those two the rest of the way.  What
`lem:staircase-supercritical` delivers is the asymptotic
`D_{n,k}(p) = A_k(p)R_k(p)^{-n}(1 + O_J(q_J^n))` with `A_k` continuous and
nonvanishing on a compact `J`; a positive minimum for `|A_k|` on `J` turns that
into one zero-freeness threshold for the whole interval, and
`staircase_positive_of_asymptotic` runs it through the edge to the confinement
and to `cor:staircase-critical-positive` at every degree.  Nothing there is an
estimate — the module makes quantifiers line up — so the single outstanding
statement on that side is the asymptotic itself.  It is geometric decay off a
modulus gap, from `thm:exterior-cluster` (ii) and (iii), not a saddle-point
estimate, so the remaining work is the cluster machinery at the actual staircase
determinant rather than an asymptotic method Mathlib lacks.
The microscopic sinc limit appears
three times, ordered by what each assumes:
`main_edge_sinc_of_critical_point` takes conditions on `f` and `H` only and builds
the rest, `main_edge_sinc_of_profile` assumes the `ε_n` presentation instead of
building it, and `main_edge_sinc` transports the limit out of the bundle.  The last
carries no content — `SincInputs.edgeRatio` is a free field, so `edgeLimit` is
dischargeable by `tendsto_const_nhds`.

| Result | Hypotheses | Paper | Lean |
|---|---|---|---|
| `𝒞_r = π²/ω_r²` | `f''(τ̂_r) > 0` | `thm:main-hierarchy` (iv) | `Main.main_scale_eq` |
| Positive edge zeros are exactly `{j²𝒞_r}` | `p_r, τ̂_r, f''(τ̂_r) > 0` | `thm:main-hierarchy` (iv), `eq:staircase-shifted-edge` | `Main.main_edge_zero_lattice` |
| First edge zero at `λ = 𝒞_r` | `p_r, τ̂_r, f''(τ̂_r) > 0` | `thm:main-hierarchy` (iv) | `Main.main_first_edge_zero` |
| `D_{n,k}(p_r) > 0` for `n ≥ k` | four facts about `d` (above) | `thm:main-hierarchy` (i), `cor:staircase-critical-positive` | `Main.main_endpoint_pos` |
| — and those four hold outright on `f(-t) = 1 + yt` at `k = 1` | `y > 0`, `p_r > 0` | — | `Main.main_endpoint_pos_oneRoot` |
| **Edge ratio `→ sinc(π√(λ/𝒞))` from a quadratic critical point** — `ψ` and the `ε_n` presentation both produced, not assumed | `p_c, τ, κ, λ > 0`; `f` analytic at `τ` with `f(τ)=m`, `f'(τ)=0`, `f''(τ)=2κ`; `H` analytic at `0`, `H(τ,p_c) ≠ 0` | §5 `thm:double-pole` + `lem:weighted-divdiff` | `Main.main_edge_sinc_of_critical_point` |
| — and those hold on `f(w) = m + κ(w−τ)²` with `H ≡ 1` | `p_c, τ, κ, λ > 0` | — | `Main.main_edge_sinc_of_critical_point_nonvacuous` |
| The same limit for a profile *already presented* as `Φ_n = A_ne^{-N_nw/τ}(1+ε_n)` | `p_c, τ, κ, λ > 0`; `A_n ≠ 0`; `√(λ/(κp_c²)) < R`; `ε_n` analytic and `≤ K/n` on `|w| ≤ R/n` | §5 `eq:weighted-sinc` | `Main.main_edge_sinc_of_profile` |
| — and those hold at `ε_n = id`, a genuine perturbation (`ε_n'(0) = 1`) | as above | — | `Main.main_edge_sinc_nonvacuous` |
| Edge ratio `→ sinc(π√(λ/𝒞_r))` | **`SincInputs`** (no content: `edgeRatio` free) | `thm:main-hierarchy` (iv), `eq:staircase-sinc` | `Main.main_edge_sinc` |

## Module map

Paper sections of `../shields-2026-exterior-sinc-hierarchies.tex`: 1
`sec:introduction`, 2 `sec:main`, 3 `sec:toeplitz`, 4 `sec:geometry`, 5 `sec:edge`,
6 `sec:exterior`, 7 `sec:sinc-hierarchy`, 8 `sec:global`, 9 `sec:bulk-clock`, 10
`sec:scalar`, 11 `sec:0f1`, 12 `sec:discussion`, 13 `sec:further-directions`, Appendix A
`app:notation`.  Each module header names the section(s) it formalizes.

Ten of the modules below — `Andreief`, `BlockPerm`, `Bidiagonal`, `JacobiMinor`,
`GenVandermonde`, `TotallyNonneg`, `PerronFrobenius`, `GantmacherKrein`, `SplitLimit` and
`Smoothing` — are now **re-export shims**.  Their content lives in
`../../_lean_shared/Shields`, shared with the sibling developments and written in the form a
Mathlib pull request would take.  What each provides is unchanged; only where it is written
has moved.  `Condensation` is a **partial** shim: the whole of Jacobi's adjugate construction,
`desnanot_jacobi_adjugate` and `desnanot_jacobi_adjugate_mul_det` included, comes from its
`export Shields (...)` list; what stays local is the `3×3` base case and the rank-two and
rank-three staircase minors, which are `det_fin_three; ring` specializations rather than
Mathlib candidates.  The adjugate form carries `_adjugate` in its name because
`Shields.desnanot_jacobi` is the corner-submatrix statement, a different theorem; keeping the
two apart is what lets the axiom guard name each in a single line.

```
Sinc              — §5, §7   sinc profile, sinc_eq_zero_iff, edge zero lattice
Sinhc             — §5        sinhc, the exponential divided difference, the sinc limit
CriticalConstants — §5, §7   κ/ω/𝒞 identity, β pure/weighted/staircase reductions
HarmonicSum       — §11      the finite neutral-model harmonic identity
BesselNeutral     — §11      0F1 ODE reductions; cosine-model closed forms
Andreief          — §3, §6   Cauchy-Binet; the Gram/Andreief expansion
ContourAndreief   — §6        eq:andreief-staircase as a k-fold contour integral
ResidueDeform     — §6        the regular part of a pole cluster; deforming past it
ContourTail       — §6        ML bound on the polycircle; the geometric tail
ContourFubini     — §6        peeling one contour off the k-fold integral
ClusterResidue    — §6        the k-fold residue decomposition; eq:exterior-amplitude
RankOneExterior   — §6        eq:exterior-determinant-asymptotic at k = 1
Staircase         — §1        D_{n,k} defined from the pencil coefficients
StaircaseFactor   — §3, §7    D_{n,k} = p^k P_{n,k}; positivity right of the roots
StaircaseLink     — §3        the n x n Toeplitz form of D_{n,k}; deg P_{n,k} <= n - k
Parity            — §3        the linear pencil, eq:Toda at every rank, prop:degree-parity
SturmArray        — §3        strict interlacing for an abstract Sturm family
StaircaseSturm    — §3        thm:odd-staircase: simple zeros in (0,1), and interlacing
SturmEdge         — §3, §7    the edge hypothesis and the endpoint positivity are equivalent
EdgeMonotone      — §7        the edge exists and confines; hedge is one inequality
EdgeAsymptotic    — §7        the supercritical asymptotic bounds the edge above
EmpiricalMeasure  — §8        the empirical measure of the parameter zeros
RootFactorization — §8        its Stieltjes transform is a log-derivative
BulkClock         — §9        lem:bulk-clock: simple, one-per-cell zeros
ExteriorPotential — §8        cor:exterior-potential's moment-transform step
BulkGap           — §9        the uniform content of lem:bulk-two-channel
ConjugateSymmetry — §7, §9    the reflection clauses of two lemmas
TwoChannel        — §9        conjugate channels sum to a cosine
RieszPotential    — §8        the logarithmic potential of the parameter zeros
BoundaryPair      — §9        the boundary pair is a unique simple conjugate pair
ClockSpacing      — §9        the clock spacing to second order
LobeCrossing      — §4, §9    a lobe is crossed exactly twice
RealSolutions     — §9        the enclosed count is even
RankPlacement     — §9        the pair's ranks, and the gaps on either side
ModulusGap        — §9        the gap is stable in the level, and uniform on a compact
ScalarRigidity    — §10       the scalar transform, its identity, and its injectivity
ScalarLimit       — §8, §10   the rank-one limit measure, and Xi from its moments
ScalarDilation    — §10       the dilation equivalence, over the scalar moments
EdgePacketRatio   — §7        lem:edge-packet to eq:staircase-sinc
EdgeProfile       — §7        the limiting profile in the parameter, and its zeros
PacketSelection   — §6        the packet's residue selection, without distinctness
VitaliConvergence — §7        Vitali, and the phase count over a pointwise limit
LevelStability    — §6, §9    the selected cluster, and its stability in the level
FinitePF          — §1, §7    the finite PF class, and its refutation
Condensation      — §3        Desnanot-Jacobi at 3x3 and general n; D_{n,2}; Toda at k=1
PacketSum         — §6        the one-packet divided difference; dslope bridge
Stieltjes         — §8        empirical transform = log-derivative, finite n
ExpVandermonde    — §3        the exponential Toeplitz determinant at n = 1, 2
Bidiagonal        — §3        a single root factor is totally nonnegative
TotallyNonneg     — §3        TN spectra: no negative eigenvalue; compound matrices
PerronFrobenius   — §3        Perron root by Collatz-Wielandt, no fixed point theorem
GenVandermonde    — §3        det[x_i^{k_j}] > 0; a concrete totally positive family
GantmacherKrein   — §3        the compound spectrum, and the ordering argument
SplitLimit        — §3        charpoly coefficients are continuous; split polys are closed
Smoothing         — §3        the kernel [t^{(i-j)^2}]; reality of TN spectra
ArgumentPrinciple — §4        argument principle and Rouche, both unconditional
Hurwitz           — §6, §7    Hurwitz on disks and uniform zero-freeness, from Rouche;
                              local constancy of the root count in a parameter
ClusterUniform    — §6        one q_K < 1 and one constant on a compact K, given the
                              common annulus
SincComplex       — §7        the complex cardinal sine, its simple lattice zeros,
                              and the lattice windows of eq:staircase-sinc
CircularRigidity  — §4        the eq:product-intro symbol; ||f|| strictly decreasing
                              in Re z on a circle; equal-level-equal-radius; the
                              radial minimum at z = R
CriticalRigidity  — §4        f'/f = -gamma - sum (x_nu - z)^{-1} and its imaginary
                              part; every critical point of f is real
RealAxis          — §4        the symbol as a real function; IsLPOrdered
CriticalGap       — §4        one critical point per gap, none below x_1
Curvature         — §4        eq:critical-second-sign's sign; cor:quadratic-rigidity
SimpleZeros       — §1, §4    the zeros are simple; every critical point is in a gap
LevelCount        — §4        thm:level-count away from the critical radius, and its
                              boundary clause at every radius
NestedCount       — §4        the FactoredOn arithmetic: the count belongs to the
                              disk, concentric restriction, multiplicity at a point
LevelCountExact   — §4        thm:level-count at every radius including tau_j;
                              thm:modulus-ranks; cor:first-level-isolation
InfiniteLevels    — §4        lem:infinite-levels; the Hadamard consequence it needs,
                              built from Borel--Caratheodory and Liouville
ExpSymbol         — §3        the witness d_m = 1/m! for the Sturm hypotheses:
                              the Vandermonde determinant and the minors as a
                              limit of finite Polya-frequency symbols
PacketRegularization — §6     lem:packet-regularization (ii) and (iii): the
                              packet normal form and the geometric bounds
LevelHolomorphy   — §6        eq:packet-power-sums is holomorphic in the level
WeightedArgument  — §6        the argument principle against an analytic weight
MomentDeterminacy — §8        moments determine a measure on a compact interval,
                              and moment convergence is weak convergence
PacketPolynomial  — §6        the packet polynomial and the two halves of V,
                              holomorphic in the level
PacketWeight      — §6        lem:packet-regularization (i): V extends
                              holomorphically and without zeros
PacketIntegral    — §6        the one-packet residue evaluation, collision-safe
ClusterDiscriminant — §6      the residue/Vandermonde factor at any cluster size
ClusterWiring     — §4, §6    the cluster hypotheses discharged from a zero count
TaylorCoeff       — §1, §6    Taylor coefficients; the formal inverse they compute
PencilCoefficients — §1, §6   D_{n,k}(p) is the contour determinant
RelativeTail      — §6        the tail is geometric relative to the leading term
ClusterAsymptotic — §6        eq:exterior-determinant-asymptotic on D_{n,k}(p)
ClusterSupply     — §4, §6    its constants, produced from the geometry
ClusterRatio      — §6        deciding q < 1: the spread against the gap
SymbolPencil      — §1, §4, §6 the cluster machinery at the paper's own symbol
PolarLaplacian    — §11       the Laplacian in polar coordinates
CircleFlux        — §11       Green's identity on an annulus, in flux form
RieszDelta        — §11       the delta at the pole of the logarithmic kernel
AnnulusPolar      — §11       the annulus area integral, in polar form
PacketDeform      — §6        deforming a contour past a packet, through the collision
TwoPole           — §5        lem:two-pole; eq:residue-extraction through the collision
ClusterSplit      — §6        the subset decomposition over an arbitrary slot deformation
HankelLeading     — §6        the leading term is a Hankel determinant
ReversedInverse   — §10       the residue substitution of lem:reversed-inverse;
                              eq:scalar-moments by Lagrange--Buermann; the exact
                              power sums of eq:exact-power-sums
ToeplitzMul       — §3        T(a)T(b) = T(a*b), exact on the finite truncation
BlockPerm         — §3        the sign of a block-monotone permutation
JacobiMinor       — §3        Jacobi's complementary-minor identity; Sigma A^{-1} Sigma is TN
DualJT            — §3        eq:dual-JT; D_{n,k}(p) = det(p T_{n,k} + (1-p) S_n^k)
PencilSpectrum    — §3, §7    the Moebius factorization of D_{n,k} over the pencil spectrum;
                              P_{n,k} splits over R; zeros in [0,1); leading coeff > 0
EdgePerturbation  — §5, §7    the sinc limit under an O(1/n) relative perturbation
TrueProfile       — §5        that perturbation, and the critical value, for the paper's own psi and H
MorseShift        — §5        psi''(0) = -f'''/(3f''); the two forms of the phase shift beta_H
Morse             — §5        the analytic Morse lemma at a quadratic critical point
MathlibGaps       — §3        inventory of what Mathlib lacks and where each substitute is
PencilRecurrence  — §1, §10  B_n recurrence, geometric form, degree and leading term
ScalarRankOne     — §10      inverse-series coefficients; the exact centroid
Bridge            — §3–§7    analytic inputs as the SincInputs hypothesis structure
Main              — §2       thm:main-hierarchy; of ten main_* exactly one takes the bundle
AxiomCheck        — all      #guard_msgs + #print axioms regression guards
```



The proven core (`Sinc`, `Sinhc`, `CriticalConstants`, `HarmonicSum`,
`BesselNeutral`, `Andreief`, `ContourAndreief`, `ResidueDeform`, `ContourTail`,
`ContourFubini`, `ClusterResidue`, `RankOneExterior`, `Condensation`, `Bidiagonal`, `ExpVandermonde`,
`ToeplitzMul`, `Morse`, `PacketSum`, `Stieltjes`, `PencilRecurrence`,
`ScalarRankOne`, `Staircase`, `StaircaseFactor`, `FinitePF`, `ArgumentPrinciple`,
`TotallyNonneg`, `PerronFrobenius`, `GenVandermonde`, `GantmacherKrein`,
`SplitLimit`, `Smoothing`, `BlockPerm`, `JacobiMinor`, `DualJT`, `PencilSpectrum`,
`StaircaseLink`, `Parity`, `SturmArray`, `StaircaseSturm`, `SturmEdge`,
`EdgePerturbation`, `TrueProfile`, `MorseShift`, `Hurwitz`, `ClusterUniform`, `SincComplex`,
`MathlibGaps`) does not refer to `SincInputs`; `#print axioms` on those results shows only the three standard
axioms.

---

# The analytic bridge — `SincInputs`

The proven core discharges the paper's closed-form claims.  What the bundle
carries is narrower than "the analytic content of §§3–7", and the difference is
worth stating: the argument principle and Rouché, the `k`-fold residue
decomposition and its geometric error at fixed `z`, and real-rootedness of
`P_{n,k}` from the totally nonnegative pencil spectrum are all proved here, not
assumed.  `SincInputs` has exactly **two** analytic slots left — endpoint
positivity of the staircase minor (`Dpr_pos`), and the microscopic edge ratio with
its limit (`edgeRatio`, `edgeLimit`) — and the first of those is reducible to
symbol-level data.

Rather than positing that residue with global `axiom`s — where a jointly
inconsistent set would silently make every downstream statement provable — it is
collected as the fields of a single **`structure SincInputs`** (`Bridge.lean`) and
passed to `Main` as an explicit hypothesis.  Consequently `#print axioms
main_edge_sinc` (and every other `main_*`) reports only `[propext,
Classical.choice, Quot.sound]`: the analytic dependence lives in the theorem's
*type*, not the ambient axiom set.  `sincInputsWitness` exhibits a concrete model,
so `sincInputs_nonempty` certifies the fields are jointly satisfiable and the
bundled result is not vacuously conditional on a contradictory bundle.
`sincInputsWitnessSinhc` is a second model on the same rank, endpoint and symbol
whose `edgeRatio` is the exponential-model divided-difference ratio of
`lem:weighted-divdiff` and whose `edgeLimit` is a proved convergence of a
genuinely `n`-dependent sequence rather than `tendsto_const_nhds`.  Both sit on
the one-root symbol `f(-t) = 1 + t`, which is normalized as §1 `eq:GF-intro` asks.
Neither witness carries the edge ratio *of its own symbol*: at `k = 1` there
`D_{n,1}(p) = p^n`, so the true ratio is `(1 − λ/(p_r n²))^n → 1`, and a witness
whose `edgeRatio` is its own staircase ratio and whose `edgeLimit` holds needs a
symbol that genuinely exhibits the microscopic law — the §5–§7 analysis.

**Only `main_edge_sinc` consumes the bundle**, and the reason the others do not is
that they never needed it: three were an unconditional lemma applied to three
positive reals, and the fourth reduces to symbol-level facts.  The microscopic sinc
law itself is stated bundle-free twice, and the stronger form assumes nothing about
a profile at all: `Main.main_edge_sinc_of_critical_point` takes a quadratic critical
point of `f` and an analytic nonvanishing weight, producing both the Morse
coordinate and the `ε_n` presentation, and
`main_edge_sinc_of_critical_point_nonvacuous` inhabits those hypotheses at
`f(w) = m + κ(w−τ)²`.  `main_edge_sinc_of_profile` is the weaker form, for a profile
arriving already presented.  `main_edge_sinc` is kept as what a future identified
bundle would consume.  Why `main_edge_sinc` itself cannot be
freed is recorded in `Bridge`.  `edgeRatio` is a
**free field**, untied to `d`, `pr` and `r`, so `edgeLimit` constrains nothing on
its own — set `edgeRatio` to the limit and `tendsto_const_nhds` discharges it.
Adding the field that identifies `edgeRatio n lam` with
`D_{n,k}(p_r − λ/n²)/D_{n,k}(p_r)` would be the honest repair, and it would leave
the structure with **no witness constructible here** — both present witnesses sit
on the one-root symbol, whose true ratio `(1 − λ/(p_r n²))^n` converges to `1`.
`sincInputs_nonempty` would go with them, and with it the certificate that the
bundled result is not vacuously conditional; the identified structure is not
claimed to be empty, only beyond what is built here.  The finite Pólya-frequency
class is not a way around it, since `FinitePF.not_staircase_pos_of_isFinitePF`
refutes uniform positivity there outright; the paper's class is infinite
(Laguerre–Pólya).
Inhabiting the identified structure needs §7 `thm:hierarchy` — the Cauchy-estimate
perturbation applied to the actual `Φ_n = ψ'ψ^{-N_n}H(ψ,p)`, and then the link
from `D_{n,k}` to that divided difference.  The first half is proved:
`EdgePerturbation.tendsto_perturbedEdgeRatio` takes any profile presented as
`A_ne^{-c_nw}(1+ε_n)`, and `TrueProfile.exists_profileEps_bound` supplies that
presentation for the paper's own `ψ` and `H`, so
`TrueProfile.tendsto_trueProfileEdgeRatio` is `eq:weighted-sinc` for the true
profile.  The second half is not: `edgeRatio` is a statement about `D_{n,k}`, and
reaching the divided difference from it runs through §6
`thm:exterior-cluster` (iii).  The deformation there is now proved —
`ClusterResidue.det_staircase_cluster_split` writes the staircase minor as
`(−1)^{k(k+1)/2}Δ(a)²∏_ib_ia_i^{−n−k}` plus the terms left on the outer contour —
and `det_staircase_cluster_amplitude` puts it in the paper's own notation as
`𝒜_k(z)𝔯_k(z)^{−n}`, so what is still open is not the `k`-fold sum but the
cluster's supply and the error's uniformity: `a` produced from the modulus gap
`s_k ≤ q_Ks_{k+1}` with `R` moving with `z`, and a single `q_K` for the error over
a compact `K ⊂ Ω_r`.  Those are the open inputs.

## Fields of `SincInputs`

| Field(s) | Paper | Content |
|---|---|---|
| `r`, `hr` | §2 `sec:main` | the rank index; exterior rank `k = 2r-1`.  `hr` is what makes `2r-1` odd, and `SincInputs.Dpr_pos_of_edge_above_roots` consumes it |
| `pr`, `hpr0`, `hpr1` | §2 `sec:main` | the hard right edge `p_r ∈ (0,1)`.  No theorem consumes `hpr1`; it pins the regime in which `Dpr_pos` has content, since on `p_r ≥ 1` the same conclusion is a theorem with no edge hypothesis at all (`PencilSpectrum.Dpr_pos_of_one_le`) |
| `tau`, `htau`, `f2`, `hf2` | §2 `sec:main`, `lem:critical-rigidity` | the critical point `τ̂_r > 0` and curvature `f''(τ̂_r) > 0` |
| `d`, `hd0` | §1 `eq:product-intro`, `eq:GF-intro` | the symbol coefficients, from which `D_{n,k}` is **defined**; and the normalization `f(0) = 1`, without which the reduction below cannot be instantiated at any bundle |
| `Dpr_pos` | §7 `cor:staircase-critical-positive` | endpoint positivity of the staircase minor.  Derivable rather than irreducible: `SincInputs.Dpr_pos_of_edge_above_roots` obtains it at an arbitrary bundle from total nonnegativity of the Toeplitz windows, `det T_{n,k} > 0`, and the confinement of the parameter zeros below `p_r`.  That reduction does not weaken the field — on the Sturm hypotheses `SturmEdge.staircase_edge_iff` makes the confinement and this field the same statement |
| `edgeRatio`, `edgeLimit` | §7 `thm:hierarchy`, `eq:staircase-sinc` | the microscopic edge ratio and its convergence to `sinc(π√(λ/𝒞_r))`.  The only fields no result reduces |

The edge scale `SincInputs.scale = (π²/2) p_r² f''(τ̂_r) τ̂_r²` is a definition on
these fields; `scale_pos` is `CriticalConstants.scaleConst_pos` at them, and that
lemma is what feeds `edge_zero_iff` in `main_edge_zero_lattice`.

`Andreief` is stated over an arbitrary commutative ring and is not specific to
this paper: the pinned Mathlib has no Cauchy–Binet — `Matrix.det_mul` is the
square case only — and no Andréief, so both are upstream-shaped contributions that
happen to be needed here.  Cauchy–Binet is in flight upstream as
`feat(LinearAlgebra/Matrix): the Cauchy-Binet formula` (#40473), vendored across
this repository as `Vendor.MathlibPR.PR40473.CauchyBinet`; `Andreief` predates it and does
not consume it.  The `k!` form is division-free, so no characteristic hypothesis
is required.

**Neither is yet the paper statement it is named after**, and the table above
should not be read as covering either result.  Three gaps:

* `lem:strict-pf` expands `T_{n,k}` with the middle index set ranging over the
  `n`-subsets of `ℤ_{≥0}` — a Pólya-frequency symbol factors as a power series, so
  that set is infinite, while `det_mul_eq_sum_increasing` is finite (`Fin n`).
  Bridging it needs a summability hypothesis and a limit argument.
* `lem:strict-pf` is a *strict positivity* statement.  Cauchy–Binet gives the
  determinant as a sum of products of minors and nothing more; strict positivity
  needs one term strictly positive and the rest non-negative, which is exactly the
  total-positivity input Mathlib does not have.
* `eq:andreief-staircase` is a `k`-fold contour integral, of which this is the
  finite-sum shadow.  Passing to it is linearity of `circleIntegral` plus Fubini
  over the `k`-fold product; the `1/k!` and `(-1)^{k(k-1)/2}` prefactors are not
  touched here, `factorial_mul_det_gram` being the honest analogue of the former
  and nothing more.

**Missing Mathlib machinery.**  Naming what is absent precisely matters more than
the size of the list.  Three items that look like they belong on it do not:

- **Gantmacher–Krein reality is not missing.**  Everything it
  consumes is built here: the **compound matrices**
  (`TotallyNonneg.compound_mul`, which is Cauchy–Binet); **Perron–Frobenius**
  (`PerronFrobenius.exists_perron_eigenvector`, by Collatz–Wielandt and
  compactness, using no fixed point theorem, which is fortunate since Mathlib has
  neither Brouwer nor Schauder), with the spectral-radius property, geometric
  simplicity and **strict dominance**; **generalized Vandermonde positivity**
  (`GenVandermonde.det_genVandermonde_pos`, via Mathlib's Descartes' rule of
  signs, since Mathlib has no Schur polynomials and no Jacobi–Trudi); and the
  **compound spectrum**, which needed triangularization over `ℂ`.  The pinned
  revision still has no Schur triangulation
  (`Eigenspace/Triangularizable.lean` carries it as a TODO; the only
  `IsTriangularizable` in the tree is the Lie-module homonym in
  `Algebra/Lie/Sl2.lean`), so it is **vendored** from the PR chain that
  implements it — basis-flag lemmas and the `genEigenspace` map (#39829),
  triangularizability via flags and block-triangular matrices (#39834), and
  unitary block-triangular Schur triangulation (#39837), feeding #39139 — as
  `Vendor.MathlibPR.PR39834.SchurTriangulation` and `Vendor.MathlibPR.PR39837.MatrixSchurTriangulation`.
  When that chain lands and the pin is bumped, the vendored files are deleted and
  nothing else changes.

  **Whitney's density theorem is not needed and is not used.**  It is the natural
  candidate for the hard remaining item — the totally positive matrices being
  dense in the totally nonnegative ones — because `K_{n,k}S_n^k` has rank `n−k`
  and is never totally positive, so the strictly positive Perron theory does not
  apply to it directly.  The proof takes a different route.  Smoothing by the totally
  positive kernel `G_t = [t^{(i-j)²}]` makes the `r`-th compound of `G_t A G_t`
  equal to `(∧^r G_t)(∧^r A)(∧^r G_t)`, a nonnegative matrix between two positive
  ones, which is entrywise positive exactly when the middle factor is nonzero and
  entrywise zero otherwise.  That dichotomy holds at every rank, and it is all the
  ordering argument consumes — so the singular case is not a separate case, and no
  density theorem enters.  Whitney's theorem remains absent from Mathlib, with no
  upstream work; it is simply not on this path.  *Algebraic* simplicity of the
  Perron root is still not proved; the argument runs on strict dominance instead,
  so it is not on the critical path, but the two should not be conflated.  The
  Aissen–Schoenberg–Whitney *nonnegativity* input was never missing
  (`ToeplitzMul.minorsNonneg_rootProd`).  Its **strict** counterpart is now
  inhabited as well: `lem:strict-pf` and `eq:strict-rect` at every window shape
  hold for `e^t` (`ExpSymbol`), which is the symbol strictness at every shape
  forces — one with infinitely many roots.  So the §3 Sturm results are no longer
  conditional; `isStaircaseArray_expSymbol` and `expSymbol_splits` are theorems
  with no hypothesis left standing.

  What this does *not* do is discharge `SincInputs.Dpr_pos`, though the chain from
  it is now most of the way there.  `PencilSpectrum` identifies the matrix
  (`pencilMap` is `-T_{n,k}^{-1}S_n^k`) and proves `Σ A_{n,k} Σ = K_{n,k}S_n^k`
  totally nonnegative, from `JacobiMinor.minorsNonneg_sigmaConj_inv` and
  `minorsNonneg_shiftPow`; reality then gives real-rootedness and the positive
  leading coefficient.  The one link left is the paper's §7 `thm:hierarchy` — that
  the parameter zeros lie below `p_r` — together with `eq:strict-rect`
  (`det T_{n,k} > 0`).  `PencilSpectrum.Dpr_pos_of_edge_above_roots` is where those
  two land, and supplying them discharges the field.
- **The Cauchy-estimate perturbation is not missing either.**  It was the last
  thing standing between the exponential model and `eq:weighted-sinc` for the
  paper's own `Φ_n`, and it is closed:
  `EdgePerturbation.tendsto_perturbedEdgeRatio` proves the sinc limit for any
  profile presented as `A_ne^{-c_nw}(1+ε_n)` with `ε_n` analytic and `≤ K/n` on
  `|w| ≤ R/n`, Cauchy's estimate entering once through Mathlib's
  `Complex.norm_deriv_le_of_forall_mem_sphere_norm_le`; and
  `TrueProfile.exists_profileEps_bound` supplies that presentation for
  `Φ_n = ψ'ψ^{-N_n}H(ψ,p)` itself, so `tendsto_trueProfileEdgeRatio` and
  `tendsto_morseProfileEdgeRatio` reach the sinc law from a quadratic critical
  point of `f` with no hypothesis on the profile left standing.  No
  stationary-phase or Laplace-method input appears anywhere in it.
- **What §6 `thm:exterior-cluster` (iii) still needs.**  The `k`-fold residue
  decomposition itself is proved: `ClusterResidue.circleIntegralPow_cluster_split`
  deforms all `k` contours past a cluster of `k` distinct simple poles and splits
  the integral into the all-residue term and one term per nonempty set of
  variables left outside, and `det_staircase_cluster_split` carries that to the
  minor with the `(−1)^{k(k+1)/2}` of `eq:exterior-amplitude`; specialized to the
  pencil symbol, `det_staircase_cluster_amplitude` gives the leading term as
  `𝒜_k(z)𝔯_k(z)^{−n}` with the residues evaluated.  The tail is bounded with
  explicit constants and decays geometrically, two ways: the per-slot route
  (`norm_cluster_tail_geom_of_order`) against the residue *slot* scale `c_Y^k`,
  which is the paper's `1 + O(q^n)` only when the selected moduli are equal; and
  the pole-resolved route (`tail_term_eq_mixed`, `norm_mixed_term_le_order`),
  where each surviving assignment is compared with a residue at *its own* pole
  and is `O((s/R)^{(n+k)|T|})` against the leading term itself.  Summed, that is
  `relative_error_le_geom_fixed_z`: `‖D_{n,k}/(𝒜_k𝔯_k^{−n}) − 1‖ ≤ C(s/R)^{n+k}`
  with `C` explicit and free of `n`, geometric exactly when `s < R`.  Uniformity
  over a compact `K ⊂ Ω_r` is `ClusterUniform.relative_error_le_geom_uniform`,
  **conditional on a common annulus**: with the contour radii `ρ < R`, the symbol
  bound and the residue bound shared across `K`, and the cluster and its residues
  varying continuously, one constant and one rate `q_K = s/R < 1` serve every
  `z ∈ K` and every `n`.  That the radii *can* be chosen once for all of `K` is
  Rouché, and `Hurwitz.eventually_factoredOn_sub_const` is the Lean form of the
  input — the root count of `h(t) = w` is locally constant in `w` — but the
  finite subcover is now formalized, at
  `ClusterUniform.exists_uniform_of_locally_uniform` and
  `exists_uniform_relative_error_of_local`: a bound holding on a neighborhood of
  each point of `K`, each with its own constant and its own rate below one, holds
  on all of `K` with the largest constant and the largest rate — still below one
  because the subcover is finite.  The annulus that enters is therefore the
  **local** one Rouché actually supplies, not a common one; a common one need not
  exist, since the interval `(s_k(z), s_{k+1}(z))` a contour must sit in moves
  with `z`.  The derivative estimate `ε_{n,k}' = O(q_K^n)` is
  `ClusterUniform.norm_deriv_le_geom`: the error is holomorphic in `z`, so a
  Cauchy estimate on a disk of fixed radius carries the geometric bound to the
  derivative with the same rate.  Of the collision case, clauses (ii) and (iii)
  of `lem:packet-regularization` are proved (`PacketRegularization`): the packet
  normal form, `eq:packet-residue-derivative`, `eq:packet-discriminant`,
  `eq:packet-omit-one` with its hypotheses now discharged rather than assumed, the
  quadratic order at a coalesced packet, and the maximum-principle and Cauchy
  bounds of (iii).  What is still open is clause **(i)** — that the symmetric
  weight `𝒱(c) = Δ(S(c))²/∏f'(t)` extends holomorphically and zero-free in the
  level `c`.Three of its four steps are now proved.
  `eq:packet-power-sums` itself is `WeightedArgument`, the argument principle
  against an analytic weight; its holomorphy in `c` is `LevelHolomorphy`, and no
  differentiation under the integral sign was needed — the level enters only
  through `1/(f(t)-c)`, so the difference quotient is itself a contour integral and
  subtracting the candidate derivative leaves one more factor of `c - c₀`.  The
  passage to the elementary symmetric functions is `PacketPolynomial`: at a
  two-solution packet, the case §6 needs, Newton is one line each, so the packet
  polynomial has holomorphic coefficients and both halves of `𝒱` — the
  discriminant `2p₂ - p₁²` and the derivative product at the weight `f'` — are
  holomorphic in the level, with ratio `-1/(u(ξ₊)u(ξ₋))`.  The fourth step is
  `PacketWeight`: the two halves differ *exactly* by the cofactor product, with no
  distinctness hypothesis, and the maximum modulus principle applied to the
  cofactor and to its reciprocal pins that product between two positive constants
  — so the ratio is trapped between two positive multiples, its singularity at the
  collision is removable, and the lower bound survives to the filled-in value by
  continuity.  **`lem:packet-regularization` is therefore proved in full.**  What
  is still open in §6 is the collision case of `thm:exterior-cluster` itself.  At
  **one** packet the residue evaluation is now collision-safe:
  `PacketIntegral.circleIntegral_div_packet` gives
  `∮ H/(f-c) = 2πi·dslope(H/u)(ξ₋,ξ₊)` with no distinctness hypothesis — partial
  fractions and Cauchy's formula when the solutions are distinct, Cauchy's formula
  for the *derivative* when they have merged, and `dslope` is what makes those one
  statement rather than two.

  **The packet's own slot pair in the residue selection is now closed too**
  (`PacketSelection`).  The split has two halves, deformation and selection, and the
  deformation was already collision-safe — `PacketDeform` charges one slot
  `2πi·dslope(Vz^m)(α,β)` whether or not the nodes have merged.  What was missing was
  the selection, because `permPairSum_residue` divides by differences of nodes.  The
  packet's contribution is the two-slot determinant
  `[α,β](Vz^e)·[α,β](Vz^{e+2}) − [α,β](Vz^{e+1})² = −V(α)V(β)α^eβ^e`, in which
  nothing divides by `α−β` at all, so (iii)'s "finite nonzero continuation through
  every collision" is immediate at the packet.  The diagonal case is proved from the
  derivative rather than taken as a limit, and rests on `e(e+2)−(e+1)² = −1`, which a
  continuity argument would never look at.

  **Its annihilation half is closed too.**  `permPairSum_residue`'s other clause is
  that an assignment repeating a pole contributes nothing, because `Δ(a∘φ)²` then has
  two equal entries.  At a packet the statement is that *three* slots contribute
  nothing, and it is the vanishing of the `3×3` Hankel determinant of the packet's
  divided differences — the sequence `m ↦ [α,β](Vz^m)` spans two dimensions, `α^m`
  and `β^m` apart, `α^m` and `mα^m` merged, so the Hankel rank is at most two.  Both
  cases reduce to a polynomial identity, and the rank is *exactly* two, which is what
  lets two slots survive.

  What is still not done is the **`k`-fold assembly**:
  `ClusterResidue.circleIntegralPow_cluster_split` deforms `k` contours past `k`
  distinct simple poles, and rebuilding that split with one slot pair treated as this
  determinant and the other `k−2` slots as ordinary residues is a separate
  development.  So the distinctness hypothesis carried by `ClusterWiring` and
  `SymbolPencil` at rank `k` is a real restriction relative to (iii), which asserts
  its asymptotic without one and reserves distinctness for the closed-form amplitude
  alone — not, as it might read, a hypothesis the paper shares.  **This is not a steepest-descent
  problem.**  The paper's proof runs on the Andréief integral, contour deformation
  past simple poles, and the modulus gap `s_k ≤ q_K s_{k+1}` — no saddle point and
  no Laplace method appears in it.  (The one "Laplace" in the manuscript is the
  *Laplace expansion* of a determinant at §3, an unrelated use of the word.)
- **The §7 phase count.**  The Hurwitz zero-localization it was paired with is
  proved (`Hurwitz` and `SincComplex`, above), and over the actual profile rather
  than a hypothetical one: `csinc` is entire with simple zeros on `πℤ ∖ {0}`, so
  uniform convergence on the lattice circles gives exactly one zero of the
  approximant in each window and uniform zero-freeness gives none on the compact
  complement.

  **The derivation of `eq:staircase-sinc` is now carried too** (`EdgePacketRatio`):
  given `lem:edge-packet`'s decomposition `D_{n,k} = C_EΠ_E^{-n}(𝒬_n + ℰ_n)` with
  `C_E, Π_E` analytic and nonvanishing at `p_r`, the staircase ratio at
  `p = p_r − λ/n²` reaches whatever `𝒬`'s ratio reaches, which
  `TrueProfile.tendsto_morseProfileEdgeRatio` makes `sinc(π√(λ/𝒞_r))`.  The step is
  one observation about the `n`-th power — an `O(n^{-2})` deviation raised to the
  `n` costs only a factor `n`, since `(1+K/n²)^n ≤ exp(K/n)` — and it needs no
  logarithm, hence no branch, where the paper's phrasing takes one.

  **The count in the parameter is carried too** (`EdgeProfile`).  The paper counts
  in `λ` while `SincComplex` counts in `s`, and the change of variable is where the
  square root enters.  It is not a branch problem — `csinc(πs)` sees only `s²` — but
  analyticity is, so the principal root is used and the profile lives on the slit
  plane, which costs nothing because its zeros are the `j²𝒞_r` with `j ≥ 1`.  Those
  zeros, their simplicity (the paper's own two clauses) and the window radius
  `(2j−1)𝒞_r` are proved, and `eventually_zero_count_edgeProfile` is
  `Hurwitz.eventually_zero_count` at the profile — the paper's "exactly `N₀` scaled
  zeros with `0 ≤ λ ≤ M`", in the parameter.

  **The uniformity is supplied too** (`VitaliConvergence`).  `tendsto_edgePacketRatio`
  is pointwise because `tendsto_morseProfileEdgeRatio` is, and
  `eventually_zero_count_edgeProfile` wants `TendstoUniformlyOn`; Vitali's theorem is
  the classical bridge, and Mathlib carries neither it nor Montel, so it is built —
  Cauchy's estimate, the mean value inequality, compactness, `ε/3`.  What it asks for
  instead of uniformity is a **bound** on a slightly larger disk of parameters, which
  is a far weaker thing to have.  `eventually_zero_count_edgeProfile_of_bddOn` is the
  assembled statement: the paper's "exactly `N₀` scaled zeros with `0 ≤ λ ≤ M`", from
  the pointwise limit and that bound.

  Three things remain on this side, and each is named rather than papered over.
  `lem:edge-packet`'s decomposition is the §6/§7 packet analysis and is not
  formalized.  A uniform **bound** on the staircase ratios over the parameter disk is
  a hypothesis, and a mild one.  And the version of Vitali proved here asks for the
  pointwise limit at **every point of the closed ball**, while
  `tendsto_morseProfileEdgeRatio` — hence `tendsto_edgePacketRatio` through it — is
  stated at *real positive* `λ`, where the paper says "locally uniformly for complex
  `λ`".  Closing that last gap wants the **strong** form of Vitali, pointwise
  convergence on any set with an accumulation point, whose proof runs through Montel
  (normality by Arzelà–Ascoli) and the identity theorem; Mathlib carries neither
  Montel in that sense nor Arzelà–Ascoli for holomorphic families, so it is a further
  development.  The form proved here is the one whose ingredients Mathlib does
  supply.

## What remains

Every named result of the paper now has a row above.  A few of those rows are
**partial**, and each says in place which half is proved and which is not.  This
section collects them, and names the one supply they mostly reduce to.  One
bullet is kept after being closed, because the measurement it rested on is worth
having on the record.

- **The modulus gap for the paper's symbol.**  The asymptotic itself is proved on
  `D_{n,k}(p)`, with every constant produced from the geometry
  (`ClusterSupply.eventually_norm_staircaseMinor_sub_amplitude_le`), and most of
  what it used to return as data is now decided.  The per-parameter count is
  `LevelCountExact.zeroCountOn_level_gt`/`_lt`; the cluster that count selects
  **is** the smallest-modulus solutions (`LevelStability.ZeroCountOn.nodes_exhaust`);
  the count and the cluster survive a change of level, and through `w(p) = 1 - 1/p`
  a change of parameter (`exists_eventually_zeroCountOn_param`); `q < 1` follows
  from a pointwise modulus gap (`ModulusGap`) and is now **decided outright** from
  a confining annulus, which a cluster on one circle always admits
  (`ClusterRatio`), so the asymptotic reads as geometric decay
  (`eventually_norm_staircaseMinor_sub_amplitude_le_of_circle`); the count is **the same at every
  parameter of a connected set** (`count_eq_of_isPreconnected`); and a simple
  solution **moves continuously** with the level (`eventually_exists_root_near`).
  A continuous root selection exists (`exists_continuousAt_root`), and feeding
  those nodes to the cluster weight gives the amplitude continuous, positive, and
  **bounded below on a compact set** (`ClusterUniform.exists_pos_le_clusterWeight`).
  The instantiation is now carried out (`SymbolPencil`).  `h = 1-f`, `d` is the
  coefficient sequence of `f(-t)`, and the level is `w = 1-1/p`; the coefficient
  hypothesis is a theorem at the paper's symbol, the level count transfers to the
  pencil by a sign on the cofactor, and the zero-free inner disk follows from
  `f(0)=1` and `w<0` rather than being assumed.  **At rank one nothing is left**:
  `exists_geometric_asymptotic_rankOne_of_count` takes `LevelCountExact`'s count
  and returns geometric decay for `B_n(p) = D_{n,1}(p)`, distinctness and the
  shared modulus both being vacuous on one node.  At rank `k` the one remaining
  input is that the nodes are **distinct**, which `ClusterWiring` shows is the same
  statement as simplicity of the solutions.  **The paper does not assume it**:
  `thm:exterior-cluster` (iii) asserts its asymptotic with no distinctness and
  reserves distinctness for the closed-form amplitude `eq:exterior-amplitude` alone,
  adding that the right side continues through every collision.  So this is a real
  restriction, and closing it is the collision case of §6 — of which the packet's own
  slot pair is now done (`PacketSelection`), the contour side's missing primitive is now built, and
  the `k`-fold assembly is not.

  Two things about that assembly are worth having on the record, because both were misread here
  before.  **The algebra is already collision-safe**: `ClusterResidue.permPairSum_residue` carries
  no injectivity hypothesis, and a repeated pole is annihilated by `Δ(a∘φ)² = 0` rather than divided
  by.  What forces `Function.Injective a` into `circleIntegralPow_cluster_split` is the **contour**
  side — its `hGres` says each `aᵢ` is a *simple* pole, `(z - aᵢ)G(z) → bᵢ`, which is false at a
  merged pair — together with `Shields.circleIntegral_deform_simple_poles` being stated for simple
  poles only.  `Shields.circleIntegral_deform_double_poles` lifts that restriction: the formula is
  unchanged at poles of order two, because the `(z-a)^{-2}` part of a principal part integrates to
  **zero** around every circle (`circleIntegral_sub_sq_inv`, from Mathlib's
  `circleIntegral.integral_sub_zpow_of_ne`), so only the residue is visible to the contour.  What is
  left is the assembly: rebuilding the split with one slot pair carrying a second-order principal
  part whose residue is `PacketSelection`'s determinant, and the other `k-2` slots ordinary.

  Three consumers can now
  be fed: `EdgeAsymptotic` (hence `edge ≤ p_r`, hence
  `cor:staircase-critical-positive`), `EmpiricalMeasure`/`RootFactorization` (hence
  `thm:global-staircase`), and `lem:staircase-supercritical`.

- **The rank enumeration of §7 and §9.**  The placement itself is now proved: the
  displayed solutions of modulus strictly below a radius at which `f` has not
  crossed the level are **even in number** (`RealSolutions`), so the boundary pair
  occupies ranks `k, k+1` with `k` even.  Both halves are pairings — the real
  solutions by lobe partner, the nonreal by conjugation — and the radius
  hypothesis is `BoundaryPair.lpReal_gt_of_conj_pair`, from `cor:radial-min`.  It
  assumes of the level only what the paper does: the nodes are distinct and a real
  solution is simple.  `lem:bulk-two-channel`'s pointwise gaps follow
  (`RankPlacement`): a modulus circle carries at most two solutions, so the pair
  fills ranks `k, k+1` with nothing else on its circle, and
  `s_{k-1}(p) < s_k(p) = s_{k+1}(p) < s_{k+2}(p)` is the parity plus that
  multiplicity bound.  The passage from those pointwise gaps to `eq:bulk-gap`'s
  single `q₀ < 1` is carried too (`ModulusGap`): a pointwise gap gives a
  solution-free annulus, the annulus survives a small change of level, and a
  finite subcover turns the resulting local bounds into one uniform constant.
  What is **not** wired is the paper's parametrization `w(p) = 1 - 1/p`, which
  needs the per-parameter zero count of the previous bullet.  §9
  `cor:staircase-phase` is what these two lemmas are for: `lem:bulk-clock` run on
  `lem:bulk-two-channel`'s data, both of whose generic content is proved
  (`BulkClock`, `ClockSpacing`, `TwoChannel`, `BulkGap`).

- **The distributional Riesz form — closed.**  This bullet used to record Green's
  identity on an annulus as a missing Mathlib primitive.  It was built rather than
  worked around, and `cor:exterior-potential` is now complete on both halves: the
  classical one in `RieszPotential` (the potential as a log-modulus, the Riesz
  identity in mean-value form, harmonicity off the roots, and the flux form of the
  constant), and the distributional one in `PolarLaplacian`, `CircleFlux`,
  `RieszDelta` and `AnnulusPolar`, ending at
  `∫_{ε<‖z-a‖<R} log‖z-a‖ Δφ dA → 2πφ(a)`.  The three proven-table rows above
  carry the argument; what is worth keeping here is the measurement it rested on.

  Against Mathlib `8e45b054`: the divergence theorem is stated on a **box**, there
  is no `subharmonic` anywhere in the library, no Riesz measure, no logarithmic or
  Newtonian potential, and no open PR for any of them; the `Laplacian` class is the
  classical operator, and the distributional one on `𝓢'` has no fundamental
  solution attached.  What made the identity reachable anyway was that polar
  coordinates turn the annulus into a rectangle, so the *polar form of the
  Laplacian* — an orthonormal-basis computation plus one cancellation — replaces
  the divergence theorem entirely.  `lem:bulk-clock` is complete, `O(n^{-2})`
  included (`ClockSpacing`).

- **§10 `cor:scalar-rigidity` — closed.**  `ReversedInverse` proves
  `lem:reversed-inverse`, `eq:scalar-moments` and `eq:exact-power-sums` outright,
  and `ScalarRigidity` proves the two properties of `Ξ_μ` the corollary runs on —
  the moment-transform identity and the normalization — for the transform itself.
  What used to wait on §8 was the *identification* `Ξ_{μ_{f,1}} = d₁χ`, and hence
  the dilation equivalence.  Both are now proved, and §8 turned out not to be
  needed for either.

  The identification is `ScalarLimit`.  §8 reaches the limit measure through
  `thm:exterior-cluster`, but at rank one that machinery is not required, because
  the scalar power sums are **exactly** affine in `n` rather than affine up to
  `O(q^n)` — which is the paper's own reason for isolating §10.  Dividing
  `∑ρ^ℓ = nm_ℓ + γ_ℓ` by the `n-1` zeros gives `m_ℓ + (m_ℓ+γ_ℓ)/(n-1)`, so the
  normalized power sums converge with no asymptotic input; `EmpiricalMeasure` turns
  that into weak convergence, and compactness of the probability measures on a
  compact interval plus weak continuity of each moment supplies the limit itself,
  so no subsequence extraction survives into the statement.  Through `Ξ`,
  `-∫\log(1-wp)dμ` is the log-moment series — the interchange uniform rather than
  dominated, since `\|wp\| ≤ \|w\|b` makes one geometric bound serve at every point —
  so `Ξ_μ(w) = w\exp(∑m_ℓw^ℓ/ℓ)`, and a germ presented that way *is* `Ξ_μ`.  At
  `d₁χ` the hypothesis is `eq:scalar-moments`, already a theorem.

  The equivalence is `ScalarDilation`, and it is formal: `m_ℓ = [w^{ℓ-1}](q'p)` is
  a logarithmic derivative, which does not see a constant factor, so the moments
  are dilation invariant outright; conversely equal logarithmic derivatives make
  `q_gp_f` have zero derivative, hence constant, giving `χ_g = cχ_f`, which is
  `h_f = rescale c h_g` by uniqueness of the compositional inverse.  The constant
  is the paper's `d₁(f)/d₁(g)`.

  The last clause is now formalized for the constants (`ScalarDilationInvariants`).
  A dilation `g(ct) = f(t)` moves the critical point to `cτ` and carries the `m`-th
  derivative to `f^{(m)}(τ)/c^m` (`iteratedDeriv_dilate`, one chain rule per order),
  and each constant pairs those factors off exactly: `p_r` is built from the critical
  *value*, which does not move; `𝒞_r` pairs `f'' ↦ f''/c²` against `τ² ↦ c²τ²`; and
  `β_r`'s `τf'''/(3f'')` pairs `c·c^{-3}/c^{-2} = 1`.  `critical_data_dilate` states
  the three together with the derivatives of `g` written out rather than substituted
  by hand, and `deriv_dilate_eq_zero` is why no hypothesis has to say *which*
  critical point either side sits at.  What is still **not** formalized is
  `μ_{f,r}` at rank `r > 1`: at rank one it is `ScalarDilation`, and beyond that the
  measure is read off the cluster, so its invariance is downstream of the rank-`k`
  asymptotic — the first bullet of this section — rather than of the constants.

## Verification

`AxiomCheck.lean` pins the axiom footprint of every headline result with
`#guard_msgs in #print axioms …`, 276 of them, one per declaration.  All report exactly `[propext,
Classical.choice, Quot.sound]`.  If a `sorry` or a stray `axiom` ever enters a
dependency the reported footprint changes (to include `sorryAx`) and
`#guard_msgs` turns the mismatch into a `lake build` error.

The re-export lists all 110 modules, and every one carrying theorems carries guards
— the two exceptions are `AxiomCheck` itself and `Staircase`, which is
definitions.  The 276 above are `AxiomCheck`'s; the modules that carry their own
bring the tree total to 563.  Check the re-export against the directory rather than against the
build: `lean_lib ExtSinc` globs `.andSubmodules`, so a module the root does not
export still compiles, still counts as a job, and still exits 0.

```
comm -13 <(grep -oP '^import ExtSinc\.\K\S+' ExtSinc.lean | sort) \
         <(cd ExtSinc && ls *.lean | sed 's/\.lean$//' | sort)
```

## License

MIT — see `LICENSE.txt` in this directory. This directory is also subject to
the patent and trademark terms in the LICENSE.txt at the root of the
repository.
