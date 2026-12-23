/-
# The fixed-rank exterior hierarchy

Assembles `../shields-2026-exterior-sinc-hierarchies.tex`, §2 «Main
results» (`thm:main-hierarchy`), from the proven closed-form core and the §5 edge
analysis:

* `main_scale_eq`         — §5 `thm:double-pole`: the two forms of the edge scale
                            agree, `𝒞_r = π²/ω_r²` (proved, via `scaleConst_eq`).
* `main_edge_zero_lattice`— `thm:main-hierarchy` (iv), §7 `eq:staircase-shifted-edge`
                            (leading order): the positive zeros of the limiting
                            edge profile are exactly the lattice `{j²𝒞_r : j ≥ 1}`
                            (proved, via `edge_zero_iff`).
* `main_endpoint_pos`     — `thm:main-hierarchy` (i), §7 `cor:staircase-critical-positive`:
                            `D_{n,k}(p_r) > 0` for every `n ≥ k`.
* `main_edge_sinc_of_critical_point` — §5 `thm:double-pole` and
                            `lem:weighted-divdiff`: the microscopic sinc law from a
                            quadratic critical point of `f`, the Morse coordinate
                            constructed rather than assumed.
* `main_edge_sinc_of_profile` — §5 `eq:weighted-sinc`: the same limit for a profile
                            already presented as `A_n e^{-N_nw/τ}(1 + ε_n)`.
* `main_edge_sinc`        — `thm:main-hierarchy` (iv), §7 `eq:staircase-sinc`, from
                            the analytic bundle.

**Six of the seven take no bundle.**  The edge scale, the zero lattice and the
first edge zero are derivations from the elementary core, and their hypotheses are
positivity of the critical data `p_r`, `τ̂_r`, `f''(τ̂_r)` — nothing else.
`main_endpoint_pos` is stated over the symbol coefficients `d` and four facts about
them, each checkable on a given symbol: the normalization `d_0 = 1`, odd rank,
total nonnegativity of the Toeplitz windows with positive determinant, and the
confinement of the parameter zeros of `P_{n,k}` below the edge.
`main_endpoint_pos_oneRoot` discharges all four on a concrete symbol, so the
statement is not about an empty class.

**The three sinc statements are ordered by what they assume.**
`main_edge_sinc_of_critical_point` is the strongest: its hypotheses are conditions
on `f` and `H` alone — `f` analytic at `τ` with `f'(τ) = 0` and `f''(τ) = 2κ > 0`,
`H` analytic and nonzero at the critical point — and the Morse coordinate and the
`ε_n` presentation are both produced.  `main_edge_sinc_of_profile` assumes the
presentation instead of building it, so it is the weaker unconditional form; it is
kept because it is what applies to a profile arriving in that shape already, and
`main_edge_sinc_nonvacuous` instantiates its `ε_n` hypotheses.  `main_edge_sinc`
takes `(H : SincInputs)`, whose `edgeRatio` is a free field untied to the symbol;
`edgeLimit` is therefore dischargeable by `tendsto_const_nhds`, and both witnesses
in `Bridge` do exactly that.  It carries no content and is kept only as what a
future bundle with an identified `edgeRatio` would consume.

None of the three is `eq:staircase-sinc` for a Laguerre–Pólya symbol, and the
perturbation is no longer what stands in the way — `TrueProfile` constructs `ε_n`
for the paper's own `Φ_n` and bounds it.  What remains is the link from
`D_{n,k}(p_r − λ/n²)/D_{n,k}(p_r)` to the divided-difference ratio: the `k`-fold
residue decomposition of §6 `thm:exterior-cluster` (iii), which `RankOneExterior`
sidesteps only by staying at `k = 1`.  No module here relates `staircaseMinor` to
`oddQuot`.

`#print axioms` on each reports only Lean's three standard axioms.

Sorry-free.
-/
import ExtSinc.Bridge
import ExtSinc.ExpSymbol
import ExtSinc.PencilSpectrum
import ExtSinc.EdgePerturbation
import ExtSinc.TrueProfile
import ExtSinc.BesselNeutral

namespace ExtSinc

/-- **`thm:double-pole` / `thm:main-hierarchy` (iv).**  The two forms of the edge
scale agree: `𝒞_r = π² / ω_r²`, where `ω_r = 1/(p_r τ̂_r √(f''(τ̂_r)/2))`.  This is
`scaleConst_eq` under its §2 name; only positivity of the curvature is needed. -/
theorem main_scale_eq (pr tau f2 : ℝ) (hf2 : 0 < f2) :
    Real.pi ^ 2 / (omega pr tau f2) ^ 2 = scaleConst pr tau f2 :=
  scaleConst_eq pr tau f2 hf2

/-- **`thm:main-hierarchy` (iv), §7 `eq:staircase-sinc`.**  The microscopic edge
ratio `D_{n,k}(p_r − λ/n²)/D_{n,k}(p_r)` converges to `Real.sinc(π √(λ/𝒞_r))`.

The one §2 statement that still takes the analytic bundle.  `H.edgeRatio` is a
free field, so this transports `H.edgeLimit` rather than deriving a limit; the
section note in `Bridge` says why tying the field down is not available here. -/
theorem main_edge_sinc (H : SincInputs) (lam : ℝ) :
    Filter.Tendsto (fun n => H.edgeRatio n lam) Filter.atTop
      (nhds (Real.sinc (edgeArg H.scale lam))) :=
  H.edgeLimit lam

/-- **`thm:main-hierarchy` (iv), §7 `eq:staircase-shifted-edge` (leading order).**
The positive zeros of the limiting edge profile `λ ↦ Real.sinc(π √(λ/𝒞_r))` are exactly
the lattice `{j²𝒞_r : j ≥ 1}`.  Combined with `main_edge_sinc`, this is the
microscopic statement that the largest staircase roots satisfy
`p_r − ρ^{(k)}_{n,j} ≈ j²𝒞_r/n²`.  Proved from `edge_zero_iff`, and needing only
positivity of the critical data. -/
theorem main_edge_zero_lattice {pr tau f2 : ℝ} (hpr : 0 < pr) (htau : 0 < tau)
    (hf2 : 0 < f2) (lam : ℝ) (hlam : 0 < lam) :
    Real.sinc (edgeArg (scaleConst pr tau f2) lam) = 0
      ↔ ∃ j : ℕ, 1 ≤ j ∧ lam = (j : ℝ) ^ 2 * scaleConst pr tau f2 :=
  edge_zero_iff _ (scaleConst_pos hpr htau hf2) lam hlam

/-- **`thm:main-hierarchy` (iv), first positive edge zero.**  Specializing
`main_edge_zero_lattice` at `j = 1`: `λ = 𝒞_r` is a zero of the limiting profile,
the microscopic image of the largest staircase root. -/
theorem main_first_edge_zero {pr tau f2 : ℝ} (hpr : 0 < pr) (htau : 0 < tau)
    (hf2 : 0 < f2) :
    Real.sinc (edgeArg (scaleConst pr tau f2) (scaleConst pr tau f2)) = 0 := by
  have h := edge_zero_at (scaleConst pr tau f2) (scaleConst_pos hpr htau hf2) 1 (le_refl 1)
  simpa using h

/-- **`thm:main-hierarchy` (i), §7 `cor:staircase-critical-positive`.**  The
staircase Toeplitz minor is positive at the hard edge for every `n ≥ k`.

Every hypothesis is a statement about the symbol coefficients `d`, checkable on a
given symbol rather than assumed of an opaque bundle: the normalization
`d_0 = 1` (§1 `eq:GF-intro`), odd rank, total nonnegativity of every Toeplitz
window (§3 `lem:strict-pf`), positivity of its determinant (§3 `eq:strict-rect`),
and the confinement of the parameter zeros of `P_{n,k}` strictly below `p_r`
(§7 `thm:hierarchy`).  The last is the paper's analytic input; the other two are
properties of `d`, and at `f(-t) = e^t` they are theorems rather than tests —
`main_endpoint_pos_expSymbol` below. -/
theorem main_endpoint_pos {d : ℕ → ℝ} {k : ℕ} (hd0 : d 0 = 1) (hodd : Odd k)
    {pr : ℝ} (hpr : 0 < pr)
    (hTN : ∀ n r', MinorsNonneg r' (symbolWindow d k n))
    (hdet : ∀ n, k ≤ n → 0 < (symbolWindow d k n).det)
    (hedge : ∀ n, k ≤ n → ∀ x ∈ (staircaseReduced d k n).roots, x < pr)
    (n : ℕ) (hn : k ≤ n) :
    0 < staircaseMinor pr d k n :=
  staircaseMinor_pos_of_edge_above_roots hd0 hn hodd (hTN n) (hdet n hn) hpr (hedge n hn)

/-- **The hypotheses of `main_endpoint_pos` are jointly inhabited.**  On the
one-root symbol `f(-t) = 1 + yt` at rank `k = 1` every one of them holds outright,
the edge separation included: `P_{n,1} = y^n X^{n-1}` puts every parameter zero at
the origin, so any positive `p_r` clears them
(`PencilSpectrum.oneRoot_roots_lt`).  The conclusion is also available by direct
computation — `D_{n,1}(p) = (py)^n` — so what this adds is that the general
statement above is not vacuous, on a symbol normalized as §1 `eq:GF-intro` asks.
It is not the paper's regime: one zero, not infinitely many. -/
theorem main_endpoint_pos_oneRoot {y : ℝ} (hy : 0 < y) {pr : ℝ} (hpr : 0 < pr)
    (n : ℕ) (hn : 1 ≤ n) :
    0 < staircaseMinor pr (oneRootSymbol y) 1 n :=
  main_endpoint_pos (oneRootSymbol_zero y) odd_one hpr
    (fun m r' => minorsNonneg_symbolWindow_oneRoot hy.le m r')
    (fun m _ => by rw [det_symbolWindow_oneRoot]; positivity)
    (fun m hm x hx => oneRoot_roots_lt hy hm hpr hx)
    n hn

/-- **The paper's regime, with only §7's confinement left.**  At `f(-t) = e^t` — infinitely many
zeros, which is what strictness at every window shape requires — total nonnegativity of every
Toeplitz window and positivity of every window determinant are theorems (`ExpSymbol`), so
`main_endpoint_pos` applies with the edge confinement of §7 `thm:hierarchy` as its only
remaining hypothesis.  This is the same reduction as `main_endpoint_pos_oneRoot` carried out on
a symbol that is in the paper's class rather than merely non-vacuous. -/
theorem main_endpoint_pos_expSymbol {k : ℕ} (hodd : Odd k) {pr : ℝ} (hpr : 0 < pr)
    (hedge : ∀ n, k ≤ n → ∀ x ∈ (staircaseReduced expSymbol k n).roots, x < pr)
    (n : ℕ) (hn : k ≤ n) :
    0 < staircaseMinor pr expSymbol k n :=
  main_endpoint_pos expSymbol_zero hodd hpr
    (fun m r' => minorsNonneg_symbolWindow_expSymbol k m r')
    (fun m _ => det_symbolWindow_expSymbol_pos k m)
    hedge n hn

/-- **The `Dpr_pos` field at the exponential symbol.**  Two of the three inputs of
`SincInputs.Dpr_pos_of_edge_above_roots` are discharged, so for a bundle whose symbol is `e^t`
the field reduces to the §7 edge confinement alone. -/
theorem SincInputs.Dpr_pos_of_expSymbol (H : SincInputs) (hd : H.d = expSymbol)
    (hedge : ∀ n, 2 * H.r - 1 ≤ n →
      ∀ x ∈ (staircaseReduced H.d (2 * H.r - 1) n).roots, x < H.pr) :
    ∀ n, 2 * H.r - 1 ≤ n → 0 < H.D n H.pr := by
  refine H.Dpr_pos_of_edge_above_roots (fun n r' => ?_) (fun n _ => ?_) hedge
  · rw [hd]; exact minorsNonneg_symbolWindow_expSymbol _ n r'
  · rw [hd]; exact det_symbolWindow_expSymbol_pos _ n

/-- **§5 `eq:weighted-sinc` — the microscopic sinc law with no bundle.**  For a
profile presented as `Φ_n(w) = A_n e^{-N_n w/τ}(1 + ε_n(w))` with `N_n = n + α`,
the symmetrized divided difference of `Φ_n` at the edge height `w_n(λ)`, over its
critical value, converges to `Real.sinc(π √(λ/𝒞))`.  This is
`EdgePerturbation.tendsto_perturbedEdgeRatio` under its §2 name.

Every hypothesis is explicit: positivity of `p_c`, `τ`, `κ` and `λ`, nonvanishing
of the amplitudes `A_n`, a radius `R` exceeding `√(λ/(κp_c²))`, and `ε_n` analytic
on `|w| ≤ R/n` with `‖ε_n‖ ≤ K/n` there — the paper's Cauchy estimate.  Nothing is
bundled and nothing is free.

**What this does and does not settle.**  It is *not* `eq:staircase-sinc` for the
staircase minor of a Laguerre–Pólya symbol.  The gap is not the perturbation:
`TrueProfile.tendsto_trueProfileEdgeRatio` supplies exactly this presentation for
the paper's own `Φ_n = ψ'ψ^{-N_n}H(ψ,p)`, from analyticity of `ψ` and `H` with
`ψ(0) = τ`, `ψ'(0) = 1` and `H(τ,p_c) ≠ 0`.  What is missing is the identification
of the staircase ratio `D_{n,k}(p_r − λ/n²)/D_{n,k}(p_r)` with this
divided-difference ratio — the §6 exterior-cluster and §7 edge-packet passage — and
no module here ties `staircaseMinor` to `oddQuot`.

What it changes against `main_edge_sinc` is a change in kind, not a relabelling.
There, `edgeRatio` is a free field, so `edgeLimit` is dischargeable by
`tendsto_const_nhds` and carries no content at all.  Here the conditionality sits
in stated analytic hypotheses on a profile, and those hypotheses are instantiated
below. -/
theorem main_edge_sinc_of_profile
    {pc tau kappa : ℝ} (hpc : 0 < pc) (htau : 0 < tau) (hkappa : 0 < kappa)
    (alpha : ℝ) {lam : ℝ} (hlam : 0 < lam)
    {A : ℕ → ℂ} (hA : ∀ n, A n ≠ 0)
    {ε : ℕ → ℂ → ℂ} {R K : ℝ} (hR : 0 < R)
    (hRlam : Real.sqrt (lam / (kappa * pc * pc)) < R)
    (hdiff : ∀ n : ℕ, 0 < n →
      DifferentiableOn ℂ (ε n) (Metric.closedBall 0 (R / (n : ℝ))))
    (hbnd : ∀ n : ℕ, 0 < n → ∀ z ∈ Metric.closedBall (0 : ℂ) (R / (n : ℝ)),
      ‖ε n z‖ ≤ K / (n : ℝ)) :
    Filter.Tendsto (fun n : ℕ =>
        oddQuot kappa ((pc - lam / (n : ℝ) ^ 2 : ℝ) : ℂ)
            (perturbed (A n) ((((n : ℝ) + alpha) / tau : ℝ) : ℂ) (ε n))
            (((edgeHeight pc kappa lam n : ℝ) : ℂ) * Complex.I)
          / oddQuot kappa ((pc : ℝ) : ℂ)
            (perturbed (A n) ((((n : ℝ) + alpha) / tau : ℝ) : ℂ) (ε n)) 0)
      Filter.atTop
      (nhds ((Real.sinc (edgeArg (scaleConst pc tau (2 * kappa)) lam) : ℝ) : ℂ)) :=
  tendsto_perturbedEdgeRatio hpc htau hkappa alpha hlam hA hR hRlam hdiff hbnd

/-- **The hypotheses of `main_edge_sinc_of_profile` are jointly inhabited.**  Taking
`ε_n = id` satisfies the analyticity and the `O(n^{-1})` bound with `K = R` on every
disk `|w| ≤ R/n`, at every `p_c, τ, κ, λ, A, R` in range.  This is
`EdgePerturbation.tendsto_perturbedEdgeRatio_id` under its §2 name.

It is a genuine perturbation rather than a reparametrization of the exponential
model: `ε_n'(0) = 1 ≠ 0`, so the critical value `Φ_n'(0) = A_n(1 - c_n)` is not the
model's `-A_n c_n`.  So the sinc limit above is not a statement about the exact
exponential model in disguise, and the class of `ε_n` it quantifies over is not
empty. -/
theorem main_edge_sinc_nonvacuous
    {pc tau kappa : ℝ} (hpc : 0 < pc) (htau : 0 < tau) (hkappa : 0 < kappa)
    (alpha : ℝ) {lam : ℝ} (hlam : 0 < lam) {A : ℕ → ℂ} (hA : ∀ n, A n ≠ 0)
    {R : ℝ} (hR : 0 < R) (hRlam : Real.sqrt (lam / (kappa * pc * pc)) < R) :
    Filter.Tendsto (fun n : ℕ =>
        oddQuot kappa ((pc - lam / (n : ℝ) ^ 2 : ℝ) : ℂ)
            (perturbed (A n) ((((n : ℝ) + alpha) / tau : ℝ) : ℂ) id)
            (((edgeHeight pc kappa lam n : ℝ) : ℂ) * Complex.I)
          / oddQuot kappa ((pc : ℝ) : ℂ)
            (perturbed (A n) ((((n : ℝ) + alpha) / tau : ℝ) : ℂ) id) 0)
      Filter.atTop
      (nhds ((Real.sinc (edgeArg (scaleConst pc tau (2 * kappa)) lam) : ℝ) : ℂ)) :=
  tendsto_perturbedEdgeRatio_id hpc htau hkappa alpha hlam hA hR hRlam

/-- **§5 `thm:double-pole` and `lem:weighted-divdiff`, joined — the sinc law from a
quadratic critical point.**  Every hypothesis is a condition on the symbol `f` and
the weight `H`: `f` analytic at a positive real `τ` with `f(τ) = m`, `f'(τ) = 0` and
real curvature `f''(τ) = 2κ > 0`, and `H` analytic at `0` with `H(τ,p_c) ≠ 0`.  The
Morse coordinate `ψ` is then *produced*, with the paper's normalizations
`ψ(0) = τ` and `ψ'(0) = 1`, and the divided-difference ratio of
`Φ_n = ψ'ψ^{-N_n}H(ψ,p)` converges to `Real.sinc(π√(λ/𝒞))`.  This is
`TrueProfile.tendsto_morseProfileEdgeRatio` under its §2 name.

**This is the strongest of the three sinc statements here.**
`main_edge_sinc_of_profile` still assumes a *presentation* `A_n e^{-N_nw/τ}(1+ε_n)`
with `ε_n` analytic and `O(n^{-1})` on a shrinking disk; that assumption is
discharged here rather than made — `TrueProfile` constructs `ε_n` for the paper's
own profile and bounds it.  No hypothesis about `ε_n`, about a shrinking disk, or
about a profile survives.

**It is still not `thm:main-hierarchy` (iv).**  That is a statement about the
staircase minor, and what stands between the two is unchanged by this: the link
from `D_{n,k}(p_r − λ/n²)/D_{n,k}(p_r)` to the divided-difference ratio, which is
the `k`-fold residue decomposition of §6 `thm:exterior-cluster` (iii).  No module
here relates `staircaseMinor` to `oddQuot`.  The gap has moved off the
perturbation, not closed. -/
theorem main_edge_sinc_of_critical_point {f Hc : ℂ → ℂ} {m : ℂ} {pc tau kappa : ℝ}
    (hpc : 0 < pc) (htau : 0 < tau) (hkappa : 0 < kappa) (alpha : ℤ)
    {lam : ℝ} (hlam : 0 < lam)
    (hf : AnalyticAt ℂ f (tau : ℂ)) (hm : f (tau : ℂ) = m)
    (h1 : deriv f (tau : ℂ) = 0)
    (h2 : iteratedDeriv 2 f (tau : ℂ) = ((2 * kappa : ℝ) : ℂ))
    (hH : AnalyticAt ℂ Hc 0) (hH0 : Hc 0 ≠ 0) :
    ∃ ψ : ℂ → ℂ, AnalyticAt ℂ ψ 0 ∧ ψ 0 = (tau : ℂ) ∧ deriv ψ 0 = 1 ∧
      (∀ᶠ w in nhds (0 : ℂ), f (ψ w) = m + (kappa : ℂ) * w ^ 2) ∧
      Filter.Tendsto (fun n : ℕ =>
          oddQuot kappa ((pc - lam / (n : ℝ) ^ 2 : ℝ) : ℂ) (trueProfile ψ Hc alpha n)
              (((edgeHeight pc kappa lam n : ℝ) : ℂ) * Complex.I)
            / oddQuot kappa ((pc : ℝ) : ℂ) (trueProfile ψ Hc alpha n) 0)
        Filter.atTop
        (nhds ((Real.sinc (edgeArg (scaleConst pc tau (2 * kappa)) lam) : ℝ) : ℂ)) :=
  tendsto_morseProfileEdgeRatio hpc htau hkappa alpha hlam hf hm h1 h2 hH hH0

/-- **The hypotheses of `main_edge_sinc_of_critical_point` are jointly inhabited.**
The quadratic symbol `f(w) = m + κ(w − τ)²` is analytic everywhere, has a critical
point at `τ` with `f''(τ) = 2κ > 0`, and the constant weight `H ≡ 1` is analytic and
nonzero — so the statement above is not about an empty class of symbols.

It is the local model of `thm:double-pole` itself, not a Laguerre–Pólya symbol:
`f` here has one critical point rather than the infinite family the hierarchy runs
over.  `TrueProfile.tendsto_trueProfileEdgeRatio_linear` is the companion witness
one level down, inhabiting the profile hypotheses directly. -/
theorem main_edge_sinc_of_critical_point_nonvacuous {m : ℂ} {pc tau kappa : ℝ}
    (hpc : 0 < pc) (htau : 0 < tau) (hkappa : 0 < kappa) (alpha : ℤ)
    {lam : ℝ} (hlam : 0 < lam) :
    ∃ ψ : ℂ → ℂ, AnalyticAt ℂ ψ 0 ∧ ψ 0 = (tau : ℂ) ∧ deriv ψ 0 = 1 ∧
      (∀ᶠ w in nhds (0 : ℂ),
        m + (kappa : ℂ) * (ψ w - (tau : ℂ)) ^ 2 = m + (kappa : ℂ) * w ^ 2) ∧
      Filter.Tendsto (fun n : ℕ =>
          oddQuot kappa ((pc - lam / (n : ℝ) ^ 2 : ℝ) : ℂ)
              (trueProfile ψ (fun _ => 1) alpha n)
              (((edgeHeight pc kappa lam n : ℝ) : ℂ) * Complex.I)
            / oddQuot kappa ((pc : ℝ) : ℂ) (trueProfile ψ (fun _ => 1) alpha n) 0)
        Filter.atTop
        (nhds ((Real.sinc (edgeArg (scaleConst pc tau (2 * kappa)) lam) : ℝ) : ℂ)) := by
  have hana : AnalyticAt ℂ (fun w : ℂ => m + (kappa : ℂ) * (w - (tau : ℂ)) ^ 2) (tau : ℂ) :=
    analyticAt_const.add (analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).pow 2))
  have hd : deriv (fun w : ℂ => m + (kappa : ℂ) * (w - (tau : ℂ)) ^ 2)
      = fun w : ℂ => (kappa : ℂ) * (2 * (w - (tau : ℂ))) := by
    funext w; simp [mul_comm]
  have h2 : iteratedDeriv 2 (fun w : ℂ => m + (kappa : ℂ) * (w - (tau : ℂ)) ^ 2) (tau : ℂ)
      = ((2 * kappa : ℝ) : ℂ) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd]
    have hk : HasDerivAt (fun w : ℂ => (kappa : ℂ) * (2 * (w - (tau : ℂ)))) ((kappa : ℂ) * 2)
        (tau : ℂ) := by
      simpa using (((hasDerivAt_id (tau : ℂ)).sub_const (tau : ℂ)).const_mul (2 : ℂ)).const_mul
        (kappa : ℂ)
    rw [hk.deriv]; push_cast; ring
  exact main_edge_sinc_of_critical_point hpc htau hkappa alpha hlam hana (by simp)
    (by rw [hd]; simp) h2 analyticAt_const one_ne_zero

end ExtSinc
