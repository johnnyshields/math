/-
# Analytic bridge — the exterior sinc hierarchy inputs

The proven core (`Sinc`, `CriticalConstants`, `HarmonicSum`, `BesselNeutral`)
discharges the *closed-form* content of
`../shields-2026-exterior-sinc-hierarchies.tex`: the sinc profile and its
zero lattice, the edge-scale identity `𝒞 = π²/ω²`, and the Bessel/neutral
constant reductions.  The *analytic* content of the hierarchy — total positivity
of the staircase Toeplitz minors, the Rouché-based modulus-rank geometry
(§4 `sec:geometry`), the collision-safe Andreief asymptotics
(§6 `sec:exterior`, `thm:exterior-cluster`), and the argument-principle
convergence to the microscopic sinc law (§7 `thm:hierarchy`) — sits well outside
current Mathlib.

Following the pattern of the companion Forgács–Tran formalization, that analytic
content is not posited as global `axiom`s (where a jointly inconsistent set would
make every downstream statement vacuously provable) but collected as the fields
of a single **`structure SincInputs`**.  `#print axioms` on every result then
reports only Lean's `propext`/`Classical.choice`/`Quot.sound`: the analytic
dependence lives in each theorem's *type*, not in the ambient axiom set.
`sincInputsWitness` exhibits a concrete model, so `sincInputs_nonempty` certifies
the fields are jointly satisfiable and the results that do take a bundle are not
vacuously conditional on a contradictory one.

**Only one `main_*` still takes a bundle.**  Of the five §2 results, the edge-scale
identity, the zero lattice, the first edge zero and the endpoint positivity are
stated in `Main` over plain hypotheses on `p_r`, `τ̂_r`, `f''(τ̂_r)` and the symbol
coefficients `d`.  `main_edge_sinc` is the exception, and the reason is recorded
below rather than left to inference.

**What the two analytic fields still consume.**  They are not symmetric.

`Dpr_pos` is the total-positivity field, and its total-positivity content is
*reduced*, not proved.  `PencilSpectrum.Dpr_pos_of_edge_above_roots` derives this
field
from symbol-level data: total nonnegativity of every Toeplitz window
(`lem:strict-pf`, and `PencilSpectrum.minorsNonneg_symbolWindow_rootProd` supplies
it for a finite Pólya-frequency symbol), nonvanishing of `det T_{n,k}`
(`eq:strict-rect`), and the confinement of every parameter zero below
`p_r`.  **The first two are now theorems** at the symbol `d_m = 1/m!`, that is
`f(-t) = e^t` — `ExpSymbol.minorsNonneg_symbolWindow_expSymbol` and
`det_symbolWindow_expSymbol_pos` — which is the symbol strictness at every window
shape forces, one with infinitely many zeros.  So at `e^t` the reduction leaves
the confinement alone; `Main.main_endpoint_pos_expSymbol` is that statement.  That last is §7
`thm:hierarchy` and is the only surviving analytic input: real-rootedness of `P_{n,k}` and the
positivity of its leading coefficient are `PencilSpectrum.card_roots_staircaseReduced` and
`PencilSpectrum.leadingCoeff_staircaseReduced_pos`.  The reduction is applicable at an arbitrary
bundle — `SincInputs.Dpr_pos_of_edge_above_roots` instantiates it
at `H`, so the field is derivable from facts about `H.d` rather than only stated.

`edgeLimit` needs analysis of a kind Mathlib does elsewhere, and no route is built
here.  `edgeRatio` is deliberately left a field rather than defined; the section
note after the structure says exactly what the alternative costs, which is the
consistency witness itself.

Mathlib still has none of: the argument principle and Rouché; the Andreief /
exterior determinant asymptotics of §6 (`thm:exterior-cluster`); or the
phase-count convergence of §7.  The first of those is built here rather than
assumed — `ArgumentPrinciple` supplies Rouché unconditionally and `LevelCount` /
`LevelCountExact` prove §4's `thm:level-count`, `thm:modulus-ranks` and
`cor:first-level-isolation` outright — so the §4 counts are no longer among the
analytic inputs.

Nothing in the proven core refers to `SincInputs`; `#print axioms` on those
results shows only the three standard axioms.
-/
import ExtSinc.Sinc
import ExtSinc.Sinhc
import ExtSinc.CriticalConstants
import ExtSinc.PencilSpectrum

open scoped BigOperators

namespace ExtSinc

/-- **Analytic inputs of the fixed-rank exterior hierarchy** (paper §2 `sec:main`,
`thm:main-hierarchy`), bundled as hypotheses so each theorem's dependence on the
§3–§7 analysis is explicit in its type rather than posited as global axioms.

A term of this structure fixes the rank index `r` (so `k = 2r-1`), the critical
data at the surviving rank-boundary collision, and the two analytic conclusions
the elementary core consumes: the endpoint positivity of the staircase minor
(§7 `cor:staircase-critical-positive`) and the microscopic sinc limit
(§7 `thm:hierarchy`, `eq:staircase-sinc`). -/
structure SincInputs where
  /-- The rank index; the exterior rank is `k = 2r-1`. -/
  r : ℕ
  /-- `r ≥ 1`.  Consumed by `SincInputs.Dpr_pos_of_edge_above_roots`, where it is
  what makes the rank `2r-1` odd. -/
  hr : 1 ≤ r
  /-- **§2 `sec:main`.**  The hard right edge `p_r = (1-f(τ̂_r))⁻¹ ∈ (0,1)`. -/
  pr : ℝ
  /-- `0 < p_r`. -/
  hpr0 : 0 < pr
  /-- `p_r < 1`.  No theorem here consumes it; it pins the paper's regime, and that
  regime is where `Dpr_pos` has content.  On `p_r ≥ 1` the field is instead a
  theorem — `PencilSpectrum.Dpr_pos_of_one_le` derives it from the symbol data with
  no edge hypothesis at all — so dropping `hpr1` would admit models in which the
  §7 analytic input is not needed, and would make the bundle a weaker record of
  what the paper assumes. -/
  hpr1 : pr < 1
  /-- **§2 `sec:main`.**  The `r`-th negative critical point `τ̂_r > 0`. -/
  tau : ℝ
  /-- `0 < τ̂_r`. -/
  htau : 0 < tau
  /-- **§2 `sec:main`.**  The second derivative `f''(τ̂_r) > 0` at the collision
  (a negative minimum; `lem:critical-rigidity`). -/
  f2 : ℝ
  /-- `0 < f''(τ̂_r)`. -/
  hf2 : 0 < f2
  /-- **§1 `eq:product-intro`.**  The symbol coefficients `d_n = [t^n]f(-t)`.  The
  pencil and its staircase minors are *defined* from these rather than posited, so
  that the endpoint positivity below is a statement about a constructed object. -/
  d : ℕ → ℝ
  /-- **§1 `eq:GF-intro`.**  The normalization `f(0) = 1`.  Without it the
  reduction of `Dpr_pos` to symbol-level data cannot be instantiated at all:
  `PencilSpectrum.Dpr_pos_of_edge_above_roots` needs it, and so does everything
  it runs through. -/
  hd0 : d 0 = 1
  /-- **§7 `cor:staircase-critical-positive`, `eq:staircase-critical-positive`.**
  The staircase minor is positive at the endpoint for every `n ≥ k`.  This is the
  one field carrying total-positivity content, and it is derivable rather than
  irreducible: see `SincInputs.Dpr_pos_of_edge_above_roots`. -/
  Dpr_pos : ∀ n, 2 * r - 1 ≤ n → 0 < staircaseMinor pr d (2 * r - 1) n
  /-- **§7 `thm:hierarchy`, `eq:staircase-sinc`.**  Intended as the rescaled edge
  ratio `D_{n,k}(p_r − λ/n²)/D_{n,k}(p_r)`.  **The type does not carry that
  identification**: this field is free of `d`, `pr` and `r`, so tying it to the
  staircase minor is the caller's obligation, and neither witness below does so.
  The section note after this structure says why it is not tied. -/
  edgeRatio : ℕ → ℝ → ℝ
  /-- **§7 `thm:hierarchy`, `eq:staircase-sinc`.**  The microscopic edge ratio
  converges to the sinc profile `Real.sinc(π √(λ/𝒞_r))`, locally uniformly in `λ`
  (here for each fixed `λ`).  Since `edgeRatio` is unconstrained, this pair
  constrains nothing on its own: any other fields admit `edgeRatio` set to the
  limit itself, discharging this by `tendsto_const_nhds`.  It is what a caller
  must supply, not what the bundle proves. -/
  edgeLimit : ∀ lam : ℝ,
    Filter.Tendsto (fun n => edgeRatio n lam) Filter.atTop
      (nhds (Real.sinc (edgeArg (scaleConst pr tau f2) lam)))

/-! ### Why `edgeRatio` is a free field, and what tying it down would cost

`edgeRatio` is untied to `d`, `pr` and `r`, so `edgeLimit` is not a claim about the
staircase minor of any symbol.  For any other fields one may set
`edgeRatio n lam := Real.sinc (edgeArg (scaleConst pr tau f2) lam)` and discharge
`edgeLimit` by `tendsto_const_nhds`, which is what `sincInputsWitness` does.  So
`main_edge_sinc` transports a hypothesis rather than deriving a limit, and that is
visible in its statement.

The honest repair is a further field identifying `edgeRatio n lam` with
`D_{n,k}(p_r − λ/n²)/D_{n,k}(p_r)`.  **Adding it would leave the structure with no
witness constructible here**, so `sincInputs_nonempty` would go, and with it the
certificate that the bundled result is not vacuously conditional.  That is a
worse position than the present one — not because the identified structure is
empty, which is not claimed, but because nothing here could show it is not.  The
obstruction is concrete rather than a matter of missing effort:

* Both witnesses below sit at rank one on the one-root symbol `f(-t) = 1 + t`,
  where `D_{n,1}(p) = p^n` (`PencilSpectrum.staircasePoly_oneRootSymbol`).  The
  true edge ratio is then `(1 − λ/(p_r n²))^n`, which converges to `1`, not to
  `Real.sinc(π √(λ/𝒞_r))`.  So neither witness survives the extra field, and no
  other symbol is constructed here.
* The finite Pólya-frequency class is not a way around it.
  `FinitePF.not_staircase_pos_of_isFinitePF` refutes uniform positivity of
  `D_{n,k}` over that class outright, so a finite symbol cannot supply the
  endpoint behavior the edge ratio is normalized by.  The paper's class is
  infinite (Laguerre–Pólya).
* Inhabiting the identified structure therefore needs a symbol that genuinely
  exhibits the microscopic law.  **The missing step is not the edge analysis.**
  `EdgePerturbation.tendsto_perturbedEdgeRatio` proves the sinc limit for any
  profile presented as `A_n e^{-N_n w/τ}(1 + ε_n)` with `ε_n` analytic and
  `O(n^{-1})` on `|w| ≤ R/n`, and `TrueProfile.tendsto_trueProfileEdgeRatio`
  supplies that presentation for the paper's own `Φ_n = ψ'ψ^{-N_n}H(ψ,p)`, from
  analyticity of `ψ` and `H` with `ψ(0) = τ`, `ψ'(0) = 1` and `H(τ,p_c) ≠ 0`.  What
  is missing is the *other* half of §7 `thm:hierarchy`: that the staircase ratio
  `D_{n,k}(p_r − λ/n²)/D_{n,k}(p_r)` is asymptotically that divided-difference
  ratio, which is the §6 exterior-cluster and §7 edge-packet passage.  No module
  here relates `staircaseMinor` to `oddQuot`.

`main_edge_sinc_of_profile` in `Main` states the profile half at the `main_*` level
with no bundle at all, and `main_edge_sinc_nonvacuous` instantiates its hypotheses.
Between the two, `main_edge_sinc` is the statement that carries no content. -/

namespace SincInputs

/-- **§2 `sec:main`.**  The edge scale `𝒞_r = (π²/2) p_r² f''(τ̂_r) τ̂_r²`. -/
noncomputable def scale (H : SincInputs) : ℝ := scaleConst H.pr H.tau H.f2

/-- **§1 `eq:staircase-intro`.**  The bundle's staircase minor `D_{n,k}(p)` at its
own rank `k = 2r-1`, built from the symbol coefficients. -/
noncomputable def D (H : SincInputs) (n : ℕ) (p : ℝ) : ℝ :=
  staircaseMinor p H.d (2 * H.r - 1) n

/-- The edge scale is positive. -/
theorem scale_pos (H : SincInputs) : 0 < H.scale :=
  scaleConst_pos H.hpr0 H.htau H.hf2

/-- **The `Dpr_pos` field is derivable, at an arbitrary bundle.**  Its content
reduces to three facts about the bundle's own symbol coefficients: total
nonnegativity of every Toeplitz window (`lem:strict-pf`), positivity of the window
determinant (`eq:strict-rect`), and the confinement of the parameter zeros of
`P_{n,k}` below the edge (§7 `thm:hierarchy`).  The rank parity and the
normalization `f(0) = 1` come from `H` itself, so nothing outside the bundle is
needed to apply it. -/
theorem Dpr_pos_of_edge_above_roots (H : SincInputs)
    (hTN : ∀ n r', MinorsNonneg r' (symbolWindow H.d (2 * H.r - 1) n))
    (hdet : ∀ n, 2 * H.r - 1 ≤ n → 0 < (symbolWindow H.d (2 * H.r - 1) n).det)
    (hedge : ∀ n, 2 * H.r - 1 ≤ n →
      ∀ x ∈ (staircaseReduced H.d (2 * H.r - 1) n).roots, x < H.pr) :
    ∀ n, 2 * H.r - 1 ≤ n → 0 < H.D n H.pr :=
  ExtSinc.Dpr_pos_of_edge_above_roots H.hr H.hd0 H.hpr0 hTN hdet hedge

end SincInputs

/-- **Consistency witness.**  A model of `SincInputs`: rank one, endpoint `1/2`,
unit critical data, the one-root symbol `f(-t) = 1 + t`, and an edge ratio already
sitting at its limit.  Every field is discharged, so the hypotheses are jointly
satisfiable and the bundled results are not vacuously conditional on a
contradictory bundle.

`Dpr_pos` is not discharged by fiat: `D` is defined from the symbol, so the
witness has to *compute* it.  At `r = 1` the rank is `k = 1`, where the minor is
the scalar coefficient, and for `f(-t) = 1 + t` that is `p^n`.  This is *not* the
Laguerre–Pólya data of the paper — one zero, not infinitely many — so it certifies
non-vacuousness and nothing more. -/
noncomputable def sincInputsWitness : SincInputs where
  r := 1
  hr := le_refl 1
  pr := 1 / 2
  hpr0 := by norm_num
  hpr1 := by norm_num
  tau := 1
  htau := one_pos
  f2 := 1
  hf2 := one_pos
  d := oneRootSymbol 1
  hd0 := oneRootSymbol_zero 1
  Dpr_pos := fun n _ => by
    -- At `r = 1` the rank is `k = 1`, where the minor is the scalar coefficient
    -- itself; for `f(-t) = 1 + t` that is `p^n`, positive at `p = 1/2`.
    rw [staircaseMinor_one, pencilInv_oneRootSymbol]
    positivity
  edgeRatio := fun _ lam => Real.sinc (edgeArg (scaleConst (1 / 2) 1 1) lam)
  edgeLimit := fun _ => tendsto_const_nhds

/-- **A witness whose `edgeLimit` is a theorem.**  Same rank, endpoint and symbol
as `sincInputsWitness`, but `edgeRatio` is `Sinhc.edgeRatioExp` — the weighted
divided-difference ratio `(p_c/p)·sinc(N_n y_n/τ)` of `lem:weighted-divdiff` for
the exact exponential model — and `edgeLimit` is `Sinhc.tendsto_edgeRatioExp`, a
genuine convergence of a genuinely `n`-dependent sequence rather than
`tendsto_const_nhds`.  Critical data `τ̂ = 1`, `f''(τ̂) = 2`, i.e. curvature
`κ = 1`.

**What this does and does not certify.**  It certifies that the bundle is
satisfiable with a *bona fide* microscopic profile: `edgeRatio` is not sitting at
its limit, and `edgeLimit` is proved.  It does **not** exhibit the edge ratio of
this witness's own symbol.  For `f(-t) = 1 + t` at `k = 1` the staircase minor is
`D_{n,1}(p) = p^n`, so the true ratio is `(1 − λ/(p_r n²))^n`, which converges to
`1` and not to the sinc profile — a symbol with one zero admits no sinc law.  A
witness whose `edgeRatio` is its own staircase ratio *and* whose `edgeLimit` holds
needs a symbol that genuinely exhibits the microscopic law, which is the §5–§7
analysis. -/
noncomputable def sincInputsWitnessSinhc : SincInputs where
  r := 1
  hr := le_refl 1
  pr := 1 / 2
  hpr0 := by norm_num
  hpr1 := by norm_num
  tau := 1
  htau := one_pos
  f2 := 2
  hf2 := two_pos
  d := oneRootSymbol 1
  hd0 := oneRootSymbol_zero 1
  Dpr_pos := fun n _ => by
    rw [staircaseMinor_one, pencilInv_oneRootSymbol]
    positivity
  edgeRatio := edgeRatioExp (1 / 2) 1 1 0
  edgeLimit := fun lam => by
    have h := tendsto_edgeRatioExp (pc := 1 / 2) (tau := 1) (kappa := 1)
      (by norm_num) (by norm_num) (by norm_num) 0 lam
    simpa using h

/-- `SincInputs` is inhabited: the analytic bundle of the hierarchy is
consistent. -/
theorem sincInputs_nonempty : Nonempty SincInputs := ⟨sincInputsWitness⟩

end ExtSinc
