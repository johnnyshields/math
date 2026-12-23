# Lean formalization

Lean 4 / Mathlib formalization of *Newton faces and boundary degenerations of exterior
Toeplitz spectra*.  Namespace `NewtonBoundary`, toolchain `leanprover/lean4:v4.34.1`,
Mathlib pinned at `v4.34.1` (`d13f23b7`).  Every "absent from Mathlib"
verdict below is against the earlier pin `8e45b05`, the revision each was surveyed at.

```bash
lake exe cache get
lake build
```

The build must end exit 0.  Do **not** build on `/mnt/c` — use an ext4 working copy.

## Primitives built here because Mathlib has none

Three things this paper needs are absent upstream and are constructed here rather than
assumed.  Each is general-purpose, not a paper-specific shim.

| Primitive | Module | Upstream at `8e45b05` |
| --- | --- | --- |
| The argument principle and **Rouché's theorem for polynomials**, unconditional, with a Hurwitz-type corollary | `Rouche` | Absent, no open PR.  No `circleIntegral` lemma anywhere relates a contour integral to a root, zero or divisor count |
| **Cauchy residue evaluation** of `e^z H/P` at distinct roots | `Residue` | `residue` is absent — every hit is `IsLocalRing.residue`, the residue *field*.  Two PRs in flight, neither usable |
| The **integral Andréief identity** for a staircase minor | `AndreiefRep` | Absent |

`Rouche`, `RoucheAnalytic`, `ZeroTransfer`, `Weierstrass` and the contour machinery of
`AndreiefRep` are **re-export shims**: their content lives in `../../_lean_shared/Shields`,
shared with the sibling developments and written in the form a Mathlib pull request would take.
`LaguerrePolya` is a shim plus the Schoenberg–Edrei genus-zero symbol, which is this paper's and
not Mathlib material.  `EffectiveRank` imports `Shields.LinearAlgebra.Matrix.CauchyBinet`
rather than carrying its own copy.

Three more shims were added in one pass, each retiring a block this tree had carried as a copy:

| Shim | Now at | Also stood in |
| --- | --- | --- |
| the contour machinery of `AndreiefRep` | `Shields.MeasureTheory.Integral.CircleAndreief` | `edrei-spectral-classification`, `exterior-sinc-hierarchies` |
| `PacketFactor`, entire | `Shields.Analysis.Complex.ArgumentPrinciple.Weighted` | `edrei-spectral-classification` |
| the Morse block of `Coalescence2` | `Shields.Analysis.Complex.MorseLemma` | `edrei-spectral-classification`, `exterior-sinc-hierarchies` |

Two further shared modules were **written here**, not extracted, because the paper needs a
theorem Mathlib does not have.  `Shields.Analysis.Complex.NewtonInterpolation` splits an
analytic function at any finite list of nodes into its Newton interpolating polynomial plus an
analytic remainder — Hermite's form when nodes collide, with no case split, because it is built
from `dslope`.  `Shields.Analysis.Complex.CircleDeformation` uses that to prove **Cauchy's
theorem for a doubly connected region**: Mathlib has the disc and the *concentric* annulus, and
what a residue computation needs is two concentric circles with a non-concentric disc between
them carrying the poles.  Both are stated with repeated nodes allowed throughout.
| — (imported, not moved out) | `Shields.Analysis.Complex.CircleIntegralLevel` | extracted *from* `exterior-sinc-hierarchies` `LevelHolomorphy` |

**The siblings still carry their own copies.**  Rewiring them is a pass of their own and had to
wait, since both trees were under concurrent edit; `../../_lean_shared/Shields/README.md`
records which name stands for which object in the meantime.

What remains **copied** here, marked `[COPIED]` with its source file, is the symbol algebra of
`Symbol` — `SESymbol`, `numerA`, `denomC` and the pencil.  That one is not a Mathlib candidate:
it is the papers' own object, not core mathematics, and it stays copied deliberately.

Rouché is the one place the copy is *extended*.  The sibling leaves it conditional on a
counting hypothesis its own docstring flags as undischarged; `Rouche.card_rootsIn_add_eq`
discharges that hypothesis for polynomials, which is every case this paper uses.

Cauchy–Binet is additionally vendored from open PR
[#40473](https://github.com/leanprover-community/mathlib4/pull/40473) (Carles Marín) at
`../../_lean_shared/Vendor/MathlibPR/PR40473/CauchyBinet.lean`, per the house vendoring flow.  This
paper does not wire it in — `EffectiveRank` uses the sibling's `det_mul_eq_sum_increasing`
instead — so the vendored file serves the other papers rather than being load-bearing here.

## Module map

```
NewtonBoundary.lean                         root re-export
NewtonBoundary/Rouche.lean                  argument principle, Rouché for polynomials, Hurwitz
NewtonBoundary/RoucheAnalytic.lean          the same for analytic functions
NewtonBoundary/Residue.lean                 Cauchy evaluation; the two-factor profile from eq:Es
NewtonBoundary/AndreiefRep.lean             the integral Andréief identity, lem:appNF-Andreief
NewtonBoundary/Weierstrass.lean             analytic Weierstrass preparation in one variable
NewtonBoundary/PacketFactor.lean            the weighted argument principle, analytic preparation
NewtonBoundary/PacketExpansion.lean         hyp:appNF-packet, and the deformation of eq:appNF-Dnk
NewtonBoundary/NewtonFace.lean              the weighted face expansion, lem:appNF-face-expansion
NewtonBoundary/Profile.lean                 eq:appNF-Jk, lem:appNF-collision, eq:appNF-residue-sum
NewtonBoundary/Expansion.lean               lem:appNF-outer; the estimates of prop:app-Newton-expansion
NewtonBoundary/ScalingLimit.lean            the scaling t = tau(1-z/n), eq:appNF-exterior-asymptotic
NewtonBoundary/Localization.lean            lem:appNF-localization, the Rouché step, uniform in λ
NewtonBoundary/Termination.lean             lem:appNF-termination, both cases
NewtonBoundary/Hankel.lean                  lem:appNF-effective-rank, forward direction
NewtonBoundary/FactorialHankel.lean         eq:appNF-factorial-hankel
NewtonBoundary/EffectiveRank.lean           the converse's algebraic core, eq:appNF-VGV
NewtonBoundary/RayDominance.lean            the converse's closing step, dominance as R -> infinity
NewtonBoundary/Completeness.lean            prop:app-Newton-completeness, the uniform tail estimate
NewtonBoundary/AdaptedOrders.lean           eq:appNF-adapted-orders, the three cases, the selection rule
NewtonBoundary/Recentering.lean             eq:appNF-translation at repeated roots
NewtonBoundary/ZeroTransfer.lean            cor:appNF-zero-transfer; the reality half of cor:appNF-LP
NewtonBoundary/LaguerrePolya.lean           the class, plus the Schoenberg--Edrei genus-zero symbol
NewtonBoundary/Hypergeometric.lean          eq:Phi-hypergeom, ascending Pochhammer, the parameter list
NewtonBoundary/Coalescence.lean             the two-factor profile and its zero lattice
NewtonBoundary/Coalescence2.lean            def:coalescence-profile at general m, the Morse collision
NewtonBoundary/MittagLeffler.lean           the m = 2 profile, Phi_2 = sinc
NewtonBoundary/MittagLefflerZeros.lean      root-of-unity filtering, the two-term zero pattern
NewtonBoundary/MittagLefflerProduct.lean    eq:Phi-sums, coefficient uniqueness, monotone interchange
NewtonBoundary/MittagLefflerOrder.lean      the order 1/m, positivity and reality of the zeros
NewtonBoundary/MittagLefflerAsymptotic.lean eq:ML-zero-asymptotic, the real and complex transfer
NewtonBoundary/RepeatedFactor.lean          eq:repeated-exterior
NewtonBoundary/RepeatedUpper.lean           eq:repeated-upper and the two root laws
NewtonBoundary/Fugacity.lean                rem:fugacity-transport
NewtonBoundary/Mobius.lean                  the Möbius stratum, band endpoints, the defect gauge
NewtonBoundary/Symbol.lean                  eq:SE-symbol, eq:Hp, and the pencil as an actual object
NewtonBoundary/QuadraticPacket.lean         the elementary core of lem:mobius-quadratic-packet
NewtonBoundary/SymmetricBounds.lean         eq:mobius-symmetric-bounds, undifferentiated clauses
NewtonBoundary/SymmetricDerivative.lean     eq:mobius-symmetric-bounds, the differentiated clauses
NewtonBoundary/PencilPacket.lean            lem:mobius-quadratic-packet for the actual pencil
NewtonBoundary/MobiusDensity.lean           cor:mobius-density, eq:mobius-density-estimate
NewtonBoundary/ChebyshevUnfolding.lean      eq:Cheb-Q, the exact zero set, cor:Cheb-sinc
NewtonBoundary/CrossedStaircase.lean        Q_{n,eps} as the pencil's rank-one staircase polynomial
NewtonBoundary/Defect.lean                  the first strict Toeplitz defect
NewtonBoundary/Arcsine.lean                 eq:arcsine
NewtonBoundary/MehlerHeine.lean             cor:Cheb-sinc in its own parametrization
NewtonBoundary/SquareRootOpening.lean       eq:mobius-cdf-estimate, eq:arcsine-limit
NewtonBoundary/OpeningAsymptotics.lean      thm:square-root-opening, the three asymptotics
NewtonBoundary/EdgeExistence.lean           eq:mobius-edge-expansion, the existence half
NewtonBoundary/MLSpectrum.lean               thm:ML-spectrum over its cited inputs
NewtonBoundary/Strata.lean                  cor:Newton-strata, the named rows
NewtonBoundary/StrataAssembly.lean          the finite part and the tail, composed
NewtonBoundary/StrataExhaustive.lean        cor:Newton-strata, the closing sentence
NewtonBoundary/HankelForm.lean              eq:appNF-Jk-Hankel
NewtonBoundary/ResidueMoment.lean           the moment functional and eq:appNF-VGV
NewtonBoundary/EffectiveRankConverse.lean   the converse of lem:appNF-effective-rank
NewtonBoundary/ScaledSum.lean               eq:appNF-scaled-sum
NewtonBoundary/PolePartialFraction.lean     the principal parts of H/P
NewtonBoundary/EffectiveRankLimit.lean      the degree count on Theta_{i_*}, in limit form
NewtonBoundary/EffectiveRankForward.lean    the forward implication, from (H,P)
NewtonBoundary/GcdSemicontinuity.lean       upper semicontinuity of deg gcd
NewtonBoundary/EffectiveRankGeneric.lean    lem:appNF-effective-rank, both directions
NewtonBoundary/PacketConstruction.lean      hyp:appNF-packet => PacketData, and the packet family
NewtonBoundary/MLSpectrumProduct.lean       thm:ML-spectrum over two cited inputs
NewtonBoundary/JkParam.lean                 holomorphy of J_k in a general family
NewtonBoundary/ZeroTransferCompact.lean     the zero count on a compact set
NewtonBoundary/ZeroTransferOpen.lean        the zero count on a bounded open set
NewtonBoundary/WeierstrassExpansion.lean    eq:appNF-W at one parameter
NewtonBoundary/EntireDivision.lean          dividing entire functions, Hadamard reduced
NewtonBoundary/MittagLefflerGap.lean         the dominant pair between the Rouche discs
NewtonBoundary/PhiEntire.lean                Phi_m entire, Hadamard's input made concrete
NewtonBoundary/FaceExpansionAnalytic.lean    the face expansion for the analytic family
NewtonBoundary/MinimumModulus.lean           minimum modulus on the left half-plane
NewtonBoundary/MinimumModulusBands.lean      minimum modulus off the discs, three bands
NewtonBoundary/ProductGrowth.lean            the band count and the far p-series tail
NewtonBoundary/OsgoodBidisc.lean             the monomial expansion in two variables
NewtonBoundary/OsgoodPolydisc.lean           the monomial expansion in d variables
NewtonBoundary/FaceExpansionPi.lean          the face expansion for a d-parameter family
NewtonBoundary/MonomialOrder.lean            the orders along a monomial scaling, constructed
NewtonBoundary/MonomialStratum.lean          AdaptedStratum built from monomial data
NewtonBoundary/MonomialRestriction.lean      the order recomputed on a cancellation stratum
NewtonBoundary/MonomialTermination.lean      the cancellation recursion terminates, in at most d steps
NewtonBoundary/RadiusSelection.lean          radii at distance one from every zero
NewtonBoundary/HadamardConstancy.lean        entire, zero-free, order below one => constant
NewtonBoundary/PhiProduct.lean               eq:Phi-product, proved
NewtonBoundary/MLZeroInput.lean              the cited input reduced to zero data
NewtonBoundary/MLZeroTwo.lean                that cited input, inhabited at m = 2
NewtonBoundary/MLSeparation.lean             the zeros are separated, so the growth needs no index
NewtonBoundary/FactorialStirling.lean        (2m-1)!/(m-1)! from below, with the sharp constant
NewtonBoundary/EdgeInequality.lean           no zero reaches the first Rouche disc, m >= 4
NewtonBoundary/MLPowerSum.lean               Newton's identity, and the same at m = 3
NewtonBoundary/FactorialBlock.lean           blocks of m consecutive integers: gap and pairing
NewtonBoundary/SubdominantGeom.lean          the subdominant sum, summed rather than counted
NewtonBoundary/TaylorGap.lean                the Hadamard gap in the Taylor coefficients
NewtonBoundary/GapPlacement.lean             the counting circle at ((k+1)m)^m
NewtonBoundary/CountEnumeration.lean         the zero count against the enumeration
NewtonBoundary/InteriorCount.lean            the interior zeros, located
NewtonBoundary/DiscPlacement.lean            the bracket, read against the Rouche discs
NewtonBoundary/IndexAlign.lean               the index alignment
NewtonBoundary/AlignDischarge.lean           the alignment criteria, discharged
NewtonBoundary/SmallIndexBase.lean           the same base below m = 10
NewtonBoundary/NonVacuity.lean               the appendix's hypothesis bundles, inhabited
NewtonBoundary/RayDominanceGen.lean         lexicographic dominance, varying coefficients
NewtonBoundary/AxiomCheck.lean              axiom-footprint regression guards
```

Organized by mathematical object, not by paper section, so a section module imports the
objects it needs rather than redefining them.

The arcsine measure is **not** redefined here: it is Mathlib's
`Polynomial.Chebyshev.measureT`, up to the factor `π`.  Grepping "arcsine" in Mathlib
returns nothing, which is why it is easy to miss.

## Coverage against the paper, result by result

The paper carries 33 numbered results.  Eleven, all of §2, are quoted without proof from the
companion papers; formalizing those belongs to those papers.  §5 is scope discussion and open
questions — `rem:hard-edge-open` marks two of its three displays as expectations and settles
the third by citation, and `q:growing-rank-profiles` is a question — so it carries no theorem
of this paper.

Of the 22 the paper proves itself:

| Paper result | Lean status |
| --- | --- |
| `lem:appNF-Andreief` | **proven**, with its coefficient hypothesis discharged rather than assumed |
| `lem:appNF-face-expansion` | **proven**, as an estimate on an abstract summable weighted family |
| `lem:appNF-collision` | **proven** for a face with simple roots — the residue sum `eq:appNF-residue-sum` at every `k`, with neither a `k ≤ r` nor a `deg H < r` hypothesis.  Removability holds for *every* face, repeated roots included, since the integrand is integrable there by construction.  **Contour independence now holds for every face too**, repeated roots included: expanding `Δ(z)²` separates the integrand into a finite sum of products of one-variable functions, and each factor `z^m e^z H/P` is holomorphic on the annulus between two admissible circles, so Cauchy–Goursat moves it.  The uniform "one circle serves a compact `K`" clause is proved from compactness of the node family.  **Holomorphy in the face parameter is proved** for the shape the paper's faces have — `P_λ = P₀ - λ`, which is the transverse face `z^m + λ/K_+` after the constant is absorbed: the separated form makes `𝒥_k` a finite sum of products of one-variable integrals, and each is a resolvent in `λ`, so `Shields.hasDerivAt_circleIntegral_inv_sub` differentiates it with no differentiation under the integral.  **The recentering clause now holds at repeated roots too**, `Recentering.Jk_translate_rootsInside`: translating the variable translates the contour's *centre*, so the concentric annulus argument does not apply, but writing the denominator as its leading coefficient times a product of linear factors puts the integrand in the shape `Shields.circleIntegral_prod_indep_of_lt` moves between circles of different centres.  The translation is applied before the integrand is separated, since expanding `Δ(z)²` puts a monomial `z^m` in front of each factor and `z^m` is not translation covariant while the full integrand is.  **Holomorphy now holds for a general family**, `JkParam.differentiableOn_Jk_family`: the resolvent shape is not needed, only that the coefficients of `H_l` and `P_l` vary holomorphically, since the separated form is a finite sum of products of one-variable integrals and `Shields.differentiableOn_circleIntegral_param` differentiates each by Morera on the parameter.  Holomorphy on `\C^d` is then holomorphy along every holomorphic slice, which is the form `cor:appNF-zero-transfer` quantifies over; Mathlib carries no several-variable holomorphy at `8e45b05` |
| `lem:appNF-termination` | **proven**, both cases, with sharpness witnesses |
| `cor:appNF-zero-transfer` | **proven** in the disc form, with the normalization shown inert and the multiplicity-`m` attraction statement, and **now past a single disc**, `ZeroTransferCompact.card_rootsIn_eq_of_disjoint_cover`: on a compact set whose limit-zeros are covered by finitely many disjoint closed discs, the counts agree disc by disc **and** the approximants have no zero anywhere else, the latter from a positive lower bound on the limit over a compact set.  That is the corollary's counting clause for every region such a cover describes, a compactly contained Jordan domain included, and its boundary never enters.  **And the Jordan clause is now closed outright**, `ZeroTransferOpen.card_rootsInSet_eq_of_isOpen`.  It never needed a Jordan curve theorem: the count is over an open *set*, not along a curve, and what "Jordan domain" contributes to the corollary is that `G` is bounded, open, and carries no zero of the limit on its topological boundary — nothing in the argument integrates along `∂G`.  Taking the hypothesis as what it does, the limit's zeros in `\overline G` are finitely many and interior, so a single radius — a third of the least separation and of the least room inside `G` — gives one disjoint disc per zero, and both root multisets partition over the discs because an approximant's zero in `G` has nowhere else to be.  So the earlier entry recording this as blocked on the Jordan curve theorem was **wrong about the obstruction**, not merely pessimistic about the effort |
| `cor:two-factor-crossover` | **proven**, and now *derived* from the contour definition `eq:Es` rather than posited |
| `rem:two-factor-recentring` | **proven** |
| `eq:appNF-translation`, and the `k > r` vanishing of `rem:appNF-rank` | **proven** — recentring multiplies `𝒥_k` by `e^{kα}` and so cannot move its zero set, and above the packet degree every `k`-subset repeats a root and is killed by the Vandermonde |
| `rem:fugacity-transport` | **proven**, with an exact remainder in place of the paper's `O((v-v_•)²)` |
| `thm:chebyshev-unfolding` | **proven** — `eq:Cheb-Q` derived from the generating function, `eq:eps-band`, `eq:Cheb-roots` as an exact zero set with the count, and `eq:arcsine` as weak convergence of the node measure by portmanteau.  **The identification of `Q_{n,ε}` with the pencil's rank-one staircase polynomial is now proved**, `CrossedStaircase`, and formally: the Chebyshev series inverts the pencil as a *power series*, the three-term recurrence being exactly the vanishing of the product's coefficients past degree one, so no convergence hypothesis and no `|x| ≤ 1` enters and the identity holds for every real `p` rather than only on the band.  Multiplying by the crossed numerator `C_ε` and using `U_n + U_{n-2} = 2xU_{n-1}` collapses three terms to `r^{n-1}U_{n-1}(x)(2xr+β+εα)`, and `2xr+β+εα = (α+β)(1+ε)p` is the pencil identity's own linear part; since `d_1 = (α+β)(1+ε)`, dividing by `pd_1^n` — the normalization `thm:first-staircase` fixes — leaves `eq:Cheb-Q` exactly.  `crossedPencil_eq` checks that the object inverted really is `(1-p)C_ε + pA_ε` for the two factorizations `eq:crossed-unfolding` names |
| `cor:Cheb-sinc` | **proven**, in both forms.  Along the exact parametrization `p = m_ε ± h_ε cos(θ/n)`, and — `MehlerHeine.tendsto_uEval_mehler_heine` — at the argument the corollary states it at, `1 - λ/(2n²)`.  The uniformity estimate on `U_{n-1}` that route seemed to need is not needed: writing `1 - λ/(2n²) = cos(2 arcsin(√λ/(2n)))` is an **identity**, so `U_{n-1}(\cos φ)\sin φ = \sin(nφ)` applies on the nose, and the angle scales because `arcsin` is squeezed between `t` and `t/√(1-t²)` |
| `lem:appNF-effective-rank` | **proven**, both directions, on the stratum.  `eq:appNF-Jk-Hankel` is proved, `HankelForm.Jk_eq_hankel_det` — `Hankel` had recorded that passage as checked numerically — and it needs no second Andréief argument: at the weight `n = -k` the `t_a^{-n-k}` of `appNF_andreief` collapses to `1`, so its `k`-fold integral **is** `eq:appNF-Jk`, and reversing the columns turns the Toeplitz staircase into the Hankel matrix, contributing the same `σ_k` the identity already carries, so the two cancel and there is no constant.  **`eq:appNF-VGV` is proved**, `ResidueMoment`, and with no residue theorem: the contour is centred at the origin while the pole is not, and `Shields.circleIntegral_prod_indep` moves the circle onto the pole — its node family is the *constant* family `a_i = ζ`, so `∏_{i<l}(w-a_i)` is exactly `(w-ζ)^l` — after which `Recentering.circleIntegral_comp_sub_const` translates the pole to the origin, `add_pow` splits `(ζ+u)^s` into a finite sum, and each piece is either entire, hence zero, or Mathlib's centred Cauchy formula.  Both Leibniz expansions the paper performs are proved, the second being Vandermonde's convolution on the binomial factor.  **The converse itself is proved**, `EffectiveRankConverse.exists_moment_det_ne_zero`, and **without Cauchy--Binet**: with `A^0` the greedy multi-index's columns and `T = V_{A^0}^{-1}`, nonsingular because `V_{A^0}` is a confluent Vandermonde on distinct nodes, `U = TV` has `U_{•,A^0} = I` and `\det(UΘU^{\mathsf T})` differs from `\det(VΘV^{\mathsf T})` by `(\det T)^2`; scaling row and column `s` by `D_s(w) = e^{w^2ζ_{i(s)}/2}w^{e_{i(s)}-1}w^{-2j(s)}` — the square root of `c` carried by parametrizing the ray in `w`, so every exponent stays an integer — makes every entry converge, and the limit is block diagonal with the factorial Hankel blocks.  Every off-diagonal term either sits across two blocks, where `Θ` vanishes, or carries a column outside `A^0`, and such a column lies in a block the greedy multi-index did **not** saturate, so `Greedy` puts its `Re(e^{iψ}ζ)` at or below every drawn-on block and the exponential decays — except when all three blocks coincide, where the omitted column has `j ≥ k^0_i` against `j < k^0_i` and the power of `w` is strictly negative.  So the paper's *two* comparisons are both carried by `Greedy` plus injectivity of `i ↦ Re(e^{iψ}ζ_i)`, whose realizability is itself proved: the bad rays are a finite union of countable sets and `ℝ` is not countable.  **`eq:appNF-scaled-sum` is proved**, `ScaledSum.Jk_eq_scaled`, and the `k`-fold substitution is never performed — the Hankel form has already reduced `𝒥_k` to *one-variable* moments, so `z_a = cw_a` happens once per moment and comes out as a **diagonal rescaling** of the Hankel matrix by `Ac^{s+t+1} = c^s·Ac^{t+1}`, whence `A^kc^{k^2}`, which at the paper's weighted homogeneity `A = c^{ν-r}` is exactly its `c^{k(k-1)-k(r-1)+kν}`.  **And the pole data is now derived rather than assumed**, `PolePartialFraction.exists_principal_parts`: Mathlib's partial-fraction identity is available in *polynomial* form, so no field of rational functions is formed and the pointwise decomposition is one division; with `g_i = X-ζ_i` the remainders have degree `< 1`, hence are constants, and reflecting `j ↦ m_i-1-j` turns them into the principal parts.  That the top coefficient is nonzero — the paper's pole "of order **exactly** `e_i`" — is one evaluation: at `ζ_i` every term dies but `b_{i,0}∏_{k≠i}(ζ_i-ζ_k)^{m_k}`.  So `exists_scaled_Jk_ne_zero_of_factored` is the converse from `(H,P)` itself, for the reduced pair the proof works with, where `r_{eff} = \deg P_1 = ∑_im_i`.  **And the generic parameter is now proved rather than assumed**, `GcdSemicontinuity.isClosed_hasCommonFactor`: the paper reads the choice of `λ^0` off upper semicontinuity of `\deg\gcd`, calling the exceptional set analytic, and it is not analytic geometry at all.  A common factor of degree `≥ d` is, by Bézout, a nonzero syzygy `AP + BH = 0` with `\deg A ≤ ν-d` and `\deg B ≤ r-d` — a nonzero vector of a *fixed* finite-dimensional space whose defining equations are polynomial in the coefficients — so normalizing `(A,B)` to the unit sphere makes `\{\deg\gcd ≥ d\}` the image of a closed set under a projection along a **compact** factor, hence closed, for any family whose coefficients merely vary continuously.  The comparison itself needs no gcd API: the generator `g = uP + vH` of `\mathrm{span}\{P,H\}` gives `uP_1 + vH_1 = 1`, whence `H_1 \mid A` and `\deg A ≥ ν - \deg g`.  That same relation, read at a root of `P_1`, is what makes the numerator of the reduced pair vanish at no node, so the Bézout generator supplies the converse's hypothesis and the semicontinuity from one construction.  With `\{r_{\mathrm{eff}} ≥ k\}` open, the dense open subset the paper selects from is not needed at all: an open set whose complement is dense is empty, so "generically `r_{\mathrm{eff}} < k`" and "`r_{\mathrm{eff}} < k` at every point" are the same hypothesis, `ExposedFamily.Jk_eq_zero_iff` against `Jk_eq_zero_iff_forall`, and the converse consumes a single point.  **The forward half is now stated from the polynomials too**, `EffectiveRankForward.Jk_eq_zero_of_commonFactor`: `L` annihilating `(P_1)` is the linear recurrence `\sum_l(P_1)_l\varpi_{s+l} = 0`, whose integrand `z^se^zH_1(z)` is entire, and `Hankel.hankel_det_eq_zero` finishes it |
| `thm:repeated-factor` | **proven under `hyp:appNF-packet`** — `eq:repeated-exterior` at all three ranks the paper names, `k = 1`, `k = m-1` and `k = m`, two of them sharpened: `𝒥_m` is identified as `(-1)^{m(m-1)/2}` where the paper says only "constant", and the rank-`(m-1)` law is stated with its normalizing constant `(-1)^{m(m-1)/2 + m - 1}/(m-1)!` rather than up to an unnamed sign.  **`eq:repeated-upper` and the two root laws are now proved**, `RepeatedUpper`.  The upper law is the `k = 1` asymptotic of `prop:app-Newton-expansion` taken twice — at the scaling `1-p = λ/n^m` and at `λ = 0` — and divided: the two share the prefactor `τ^{-n}n^{r-ν-1}`, so it cancels, and that cancellation *is* the normalization by `B_n(1)`; the factor `Γ(m) = 1/E_{m,m}(0)` the paper attributes to it is `1/𝒥_1(0)`, which `faceProfile_one_div` already supplied.  For the root laws `cor:appNF-LP` supplies the attraction — a simple real zero of the limit carries exactly one zero of the approximant in *every* small enough disc, which is what makes the finite zeros converge rather than merely be unique in one disc — and what is added is the **scaling**, the chain rule showing a simple zero `w` of `Φ_m` is a simple zero of `λ ↦ Φ_m(λ/K_+)` at `K_+w` and of `λ ↦ Φ_m(λK_-)` at `w/K_-`.  That opposition is the paper's "a pole reverses the scaling", and it is where the two laws differ.  Not `eq:repeated-upper`'s own analytic input — the local expansion `f(t) = K_+n^{-m}z^m(1+O(n^{-1}))` at a zero of multiplicity `m`, which is `hyp:appNF-packet` for this face — nor simplicity of the `w_{m,j}` |
| `thm:ML-spectrum` | **proven over its cited inputs**, `MLSpectrum`.  The theorem quotes one result it does not prove — Hadamard's genus-zero factorization — and `MLSpectrumData` is those inputs and nothing else: the zero sequence with `eq:Phi-product` pointwise and locally uniformly, exhaustiveness of the zero set, and simplicity.  **The index alignment is no longer among them.**  It was a field, at a fixed Rouché radius; it is now derived for every `m ≥ 3` — `AlignDischarge.MLSpectrumData.align_holds` above `m = 10` from the coefficient count, `SmallIndexBase.MLSpectrumData.align_small` below it from the first Rouché disc, joined in `align_holds_of_three_le` — and the field, together with the radius it was stated at, is deleted from all three bundles.  What is cited is the zero set alone.  `eq:Phi-hypergeom` is proved without Gauss multiplication: at the arguments the identity is used at, the multiplication formula is a statement about factorials, so `(mj+m-1)! = (m-1)!m^{mj}j!∏_{l=1}^{m-1}(1+l/m)_j` is the reindexing `(l,i) ↦ mi+l` of one finite product and the transcendental constants cancel before they are needed.  **Positivity and reality of the zeros are proved, not cited**: positivity is elementary (on the closed negative axis every term of `eq:Phi-m` is nonnegative and the constant term is `1`), and reality follows twice over — from `exhaust` directly, and independently from `eq:Phi-product` through the Laguerre--Pólya class, since the partial products are real-rooted polynomials with real coefficients.  **`eq:Phi-sums` now rests on the product alone**: `MittagLefflerProduct.Phi_sums` asked for the limits `e_j` of the truncated symmetric functions and for the convergence of their generating series as further hypotheses, and both are now *derived* — evaluate the product at a negative argument, where every factor exceeds `1`, so the partial products increase to `Φ_m` and bound every truncation, and monotone-plus-bounded supplies the limits while the same bound on the partial sums supplies summability.  Two pieces carry the coefficient comparison itself: **coefficients of an everywhere-convergent power series are determined by its sum**, proved from boundedness of the terms and a squeeze with no power-series API, and **monotone interchange for `tsum`**, which Mathlib has for integrals but not for series.  **The order bound is proved**, `MittagLefflerOrder.norm_Phi_le`: `‖Φ_m(λ)‖ ≤ Γ(m)e^{‖λ‖^{1/m}}` for `‖λ‖ ≥ 1`, which is the paper's own verification that Hadamard's genus is zero, and it needs no Gamma asymptotics — with `y = ‖λ‖^{1/m}` the series of `eq:Phi-m` is dominated term by term by the **subseries of `e^y`** along the injection `j ↦ mj+m-1`.  **`eq:ML-zero-asymptotic` is proved at the sharp radius from the alignment at the fixed one**, `SmallIndexBase.MLSpectrumData.zero_asymptotic`, and the alignment is now itself proved: the `O_m(e^{-ϰ_ms_j})` placement follows because the second Rouché application puts a zero within `mlRadius m j` and the fixed disc holds only one.  Root-of-unity filtering, the two-term zeros as an exact `iff`, the gap and the dominance for `m ≥ 3` are proved, and `m = 2` is complete and explicit.  `tendsto_prod_two` checks the product field is not vacuous: at `m = 2` with `w_j = π^2(j+1)^2` it **is** Euler's sine product.  **Three of the five analytic fields are now theorems**, `MLSpectrumProduct`: `prod` says `Φ_m` is the limit of the partial products over its zeros, which by `Shields.multipliable_canonical` makes it the *canonical product* `Shields.canonicalProduct` on those nodes, and that object carries the rest — local uniformity from `hasProdLocallyUniformlyOn_canonical`, exhaustion from `canonicalProduct_eq_zero_iff`, and **simplicity** from `deriv_canonicalProduct_ne_zero`, whose distinctness hypothesis is `mono`.  The summability `∑w_j^{-1} < ∞` those need comes from the `growth` field `w_j ≥ (cj)^m` by comparison with a `p`-series.  That field is what replaced the alignment, which used to supply the same growth; growth is the weaker statement and it is not cited either — `MLSeparation.exists_growth_of_zeros` reads it off the zero set for `m ≥ 3`, the zeros being separated by their own Rouché discs, and `MLZeroTwo.exists_growth_two` has the zeros outright at `m = 2`.  `MLProductData` is the hypothesis with the three redundant fields deleted and `MLProductData.toData` rebuilds the full bundle, so the theorem rests on **one** cited statement — Hadamard's factorization of `E_{m,m}` — rather than five.  Hadamard is itself **reduced to a single statement** rather than cited whole: `EntireDivision.differentiable_entireQuot` proves that `Φ_m/∏(1-λ/w_j)` extends to an *entire* function whenever the `w_j` are simple zeros of `Φ_m`, by `dslope` rather than by Riemann's theorem — the two factorizations `f = (z-z₀)·\mathrm{dslope}\,f\,z₀` and likewise for the product are global, and their ratio is already the value the extension must take, `P'(z₀) ≠ 0` being simplicity.  `eq_const_mul_of_entireQuot_const` then makes the whole of Hadamard's genus-zero theorem the constancy of that quotient.  **That constancy is now proved**, `PhiProduct.entireQuot_Phi_const`, so `eq:Phi-product` is a theorem of this development rather than a citation.  It needed neither of the two tools the general theory reaches for: no minimum-modulus theorem and no Cartan lemma, because the zeros are positive reals and `MinimumModulusBands` bounds the product below band by band, and no maximum principle over an exceptional set, because `‖λ‖ = R` already forces `‖λ - w_j‖ ≥ |R - w_j|`, so a radius far from every zero — `RadiusSelection.frequently_dist_ge_one`, a pigeonhole — carries the bound around its whole circle.  `HadamardConstancy.eq_const_of_frequently_sphere_norm_le` is the general statement it feeds: entire, zero-free, and bounded by `\exp(Λ(R))` on a frequent set of circles with `Λ(R) = o(R)` implies constant, proved from Morera on the plane for the logarithm, Borel--Carathéodory for the two-sided bound, and Cauchy's estimate for `h'`.  What `thm:ML-spectrum` cites is therefore the zero set alone, `MLZeroInput.MLZeroData`, and `MLZeroData.toProductData` rebuilds the bundle from it.  **And the bundle is inhabited**, `MLZeroTwo.mlSpectrumDataTwo` at `m = 2`, where `Φ_2 = \operatorname{sinc}\sqrt\lambda` makes every field elementary — without that the chain would be a chain of vacuous truths.  Constructing it is what caught the `align` field enumerating from the wrong end, back when it was a field: the paper's `w_{m,j}` runs from `j = 1` -- `eq:Phi-product` is a product over `j ≥ 1` and `w_{2,j} = π²j²` is given outright -- so a 0-based `w j` belongs against the `(j+1)`-st two-term zero, and against the `j`-th the error is the whole spacing, which the admissible radius forbids.  `MLZeroTwo.not_align_unshifted` keeps that measurement |
| `thm:square-root-opening` | **proven** — every algebraic identity with explicit constants (`eq:defect-mass`, `eq:defect-exact-transverse`, both steps of `eq:width-defect`); `eq:mobius-cdf-estimate` as the phase law composed with the phase estimate; `eq:arcsine-limit` as weak convergence from that distribution function, by portmanteau; `eq:critical-escape` complete, `EdgeExistence` giving the critical points, `EdgeRate` the rate `τ_± = ±r^{-1}(1+O(E^{1/2}))` and `PencilPacket` the hypothesis for the actual pencil.  **The three `∼` statements are now composed**, `OpeningAsymptotics`: the theorem's bounds are all against the *moving* product `α₁β₁E` while its asymptotics are against the *limiting* one `α_*β_*E`, and the difference `|α₁β₁ - α_*β_*|E` is absorbed because the comparison is divided by `E` and not by `E²`.  So `𝔡 ∼ α_*β_*E`, `r ∼ (α_*β_*E)^{1/2}`, `τ_± ∼ ±(α_*β_*E)^{-1/2}` — both signs at once — and `p₊-p₋ ∼ 4√𝔡` from the arcsine variance |
| `cor:appNF-LP` | **proven**, as `LaguerrePolya.appNF_LP`: the profile lies in the Laguerre–Pólya class, is entire, is real on the real axis, has only real zeros, and each *simple* real zero attracts exactly one finite zero in every small enough disc for all large `n` — which is the corollary's "uniquely labeled finite parameter zeros".  The class itself is `Shields.Analysis.Complex.LaguerrePolya`, absent from Mathlib and built here.  Real-rootedness of the approximants is the corollary's own hypothesis; that it is *automatic* for Schoenberg–Edrei approximants rests on `thm:sturm`, a §2 import |
| `thm:Newton-face` | **proven under `hyp:appNF-packet`** — the face expansion, the Andréief representation, the profile integral with its residue evaluation, contour independence, the recentring invariance, and now the asymptotic statement: `prop:app-Newton-expansion` supplies it, with `eq:appNF-F-expand`, `lem:appNF-outer`'s nonlocal bound and the packet's uniform bound as the explicit hypotheses the paper states them as.  The packet geometry itself stays a hypothesis, which is what it is in the paper — `PacketExpansion.PacketData` — so what is *not* formalized is that a given analytic family satisfies it, i.e. several-variable analytic Weierstrass preparation and the Newton polyhedron |
| `cor:Newton-strata` | **proven under `hyp:appNF-packet`**, `StrataExhaustive`.  The sinc row and the Mittag-Leffler row are proven, the latter as an equality with `E_{m,m}` rather than a resemblance, and rows one and three are shown to agree at the centred configuration.  The closing exhaustiveness sentence is `prop:app-Newton-completeness`, and every step of it is now formalized: the coefficient argument and the order bookkeeping (`Completeness`, `AdaptedOrders`), the two halves composed (`StrataAssembly.tendsto_scaled_series`) — the finite part has to run past the normalization `ν`, where `Completeness`'s natural-subtraction form `n^{ν-j}` is wrong, and writing it `n^νb_j/n^j` makes the indices above `ν` behave — and now the assembly itself.  What the sentence rested on was the *existence* of the order strata — the paper's own "such strata exist and cover the parameter domain", which is **not** a clause of `hyp:appNF-packet`; `AdaptedStratum` is that content and nothing else — the orders, their limits, the coefficient-scale inequality `j + ρ_j ≥ r`, and Cauchy's estimate on the analytic numerator — and everything after it is proved.  The limits are restated **uniformly on `‖z‖ ≤ M`**, which is the form a contour needs and which costs only stating, the bounding sequence of the squeeze being independent of `z`; they then **divide**, `eventually_ratio_le`, which is the paper's "dividing the two limits of `eq:appNF-adapted-limits` gives `F(τ(1-z/n)) = n^{r-ν♯}(H♯/P♯ + o_K(1))` uniformly on `Γ`", with the lower bound on `‖P♯‖` over the circle supplied by compactness rather than assumed and the error additive, so the estimate survives at zeros of `H♯`.  `contour_form` then feeds that into `ScalingLimit.appNF_exterior_asymptotic` as the one input of `prop:app-Newton-expansion` that was not already a theorem, and the rank-`k` determinant comes out as `σ_kτ^{-kn}n^{k(r-ν-k)}𝒥_k(H♯,P♯)` with every constant explicit.  What is *not* formalized is that a given analytic family satisfies `hyp:appNF-packet` — several-variable analytic Weierstrass preparation and the Newton polyhedron |
| `def:coalescence-profile` at general `m` | **proven** — `eq:Es` for any configuration over any admissible circle, independent of the radius at collisions included, **holomorphic in the level** (the level enters only through a resolvent, so no differentiation under the integral is needed), evaluated at distinct roots through the Lagrange partial fraction, checked against the independently developed `m = 2` case, and identified with the Mittag-Leffler series at complete coalescence.  `ℰ_s(0) > 0` is proved for every real configuration with distinct nodes, by a divided-difference recursion in place of the paper's Hermite–Genocchi |
| `cor:mobius-density` | **proven** — `eq:mobius-density-estimate` with the explicit constant `8ε`, in both the ratio and the difference form, on the density `cor:phase-density` supplies |
| `lem:appNF-localization` | **proven**, both halves and both uniform.  The Rouché step: one threshold `n` serving every `λ` in a compact parameter set, from the single lower bound the face admits there.  And `eq:appNF-F-expand`: dividing the two expansions of `lem:appNF-face-expansion` gives the local profile with an additive `O_K(n^{-δ})` error and one constant for every parameter and every point of the contour, the lower bound again supplied by compactness.  **The input is now supplied at one parameter**, `FaceExpansionAnalytic`.  `mono_face_expansion`'s one hypothesis of substance is absolute summability of the monomial family `a_{j,κ}z^jλ^κ` on a polydisc, and `WeierstrassExpansion` now produces those coefficients: Cauchy's estimate — `Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le`, the factorials cancelling exactly — makes each `κ`-series geometric, and the `j`-range is **finite** because `W` is monic of degree `r`, so the double family is a finite sum of geometric series (`summable_monoValue_weierstrass`).  `tsum_monoValue_weierstrass` identifies its sum as `W` at the displaced parameter evaluated at `z`, so the estimate is about the object the appendix constructs rather than about an abstract family.  What is still abstract is the several-parameter case, for the reason limitation 1 records |
| `lem:appNF-outer` | **proven.**  `Dnk_split` is the lemma for `𝒟_{n,k}` itself: the Andréief integrand separates, so the `k`-fold integral is a finite sum of products of one-variable contour integrals, the deformation enters one variable at a time, and the result is the appendix's sum over the subsets of outer variables with the sign of the local ones.  No integral over a *mixed* polycontour is ever formed, so `circleIntegralPow`'s single radius is not a limitation.  T5 then bounds the terms: one factor `q^n` per outer variable, the `2^k - 1` nonlocal ones collapsing to `(2^k-1)Bq^n`, and the mixed Vandermonde factors bounded by `(2R)^{k(k-1)/2}`.  The deformation `∫_{Γ₀} = ∫_{\|t\|=R} - ∫_{C_n}` was the one hypothesis; for a packet it is now a theorem, `PacketExpansion.exists_dnk_split_data`, so the expansion holds outright |
| `lem:mobius-quadratic-packet` | **proven** — `eq:mobius-residual-first-order`, `eq:mobius-H-quadratic` and `eq:mobius-raw-normal-form` at `j = ℓ = 0` for the actual pencil `eq:Hp`, finite and infinite parameter alike; the Rouché count of two zeros in `‖s‖ < 2`; and the two undifferentiated clauses of `eq:mobius-symmetric-bounds`, **for the pencil itself and not for a model**: `SymmetricBounds.norm_esymm_pencil_le` gives `e₁ = 2y + O(E^{1/2})` and `e₁² - 2e₂ = 4y² - 2 + O(E^{1/2})` with constants `144` and `288` against the normal form's own error at `M = 4`.  The `ℓ ≥ 1` bound is Cauchy's estimate, which is what reduces the two hypotheses of the comparison to one sup bound.  `eq:mobius-cos` and `eq:mobius-root-phase-estimate` are proved as implications from hypotheses on `𝔠`, `𝔠'`.  **The existence half of `eq:mobius-edge-expansion` is proved**, and without an implicit function theorem: the pencil is affine in `y`, so the second equation of the critical system determines `y`, and the eliminated one-variable equation `𝔊 = F₀D₁ - D₀F₁` is `2(s²-1)` for the model, whose zeros Rouché tracks.  **The rate half of `eq:mobius-edge-expansion` is now proved too**, `EdgeRate`, and by the same Rouché count run on a disc whose radius is the error itself: on `‖s-1‖ = η` the model's eliminated equation has `‖2(s²-1)‖ ≥ 2η(2-η) ≥ 2η > η`, so the critical point is strictly inside and `‖s ∓ 1‖ < η` is `τ_± = ±r^{-1}(1+O(E^{1/2}))`.  The `j ≥ 1` clauses of `eq:mobius-raw-normal-form` come with it and are elementary: the pencil is affine in `p`, hence in `y`, and so is the model, so the `y`-derivative of their difference is the difference of its values at two `y`'s.  **The two differentiated clauses of `eq:mobius-symmetric-bounds` are proved**, `SymmetricDerivative`, and again without differentiating under the integral: affineness in the parameter puts it in a *resolvent*, `Φ_x = g(x-F)`, so `Shields.hasDerivAt_circleIntegral_inv_sub` differentiates the contour integral by an algebraic identity on the difference quotient.  The model's own derivative is read off the **real** axis — a complex-differentiable function agreeing with `2x` on a real neighbourhood has derivative `2` — and `modelPacketWide` supplies that agreement past `[-1,1]`, both roots `x ± √(x²-1)` still having modulus at most `√3 < 2` when `x² ≤ 5/4`.  **The numerical verification for a named symbol is now done**, `PencilPacket`, and by two mechanisms only.  Affineness in `y` gives the decomposition `H_{p₀+2ry}(σ/r) = F(σ) + yG(σ)` with `F`, `G` independent of `y`, so the `j = 1` clause is the difference of the values at `y = 0` and `y = 1`; Cauchy's estimate at radius `2` on the disc `‖σ‖ ≤ 4` gives the `ℓ = 1` clauses.  The four data bounds are then `η, 2η, η/2, η` with `η = packetEta` explicit, `EdgeRate`'s bilinear bound turns them into `‖𝔊 - 2(s²-1)‖ ≤ 19η`, and `exists_critical_pencil_pos`/`_neg` are `eq:mobius-edge-expansion` for the pencil itself, existence and rate together.  The differentiated symmetric bounds likewise: `norm_powerSumDeriv_pencil_one_le` is `e₁' = 2 + O(E^{1/2})` for the pencil, with its constant.  So every clause of the normal form and of the edge expansion is now proved for the actual object, and `PacketHyp` carries only what the lemma's own hypotheses say: the slice, `r² = ` `eq:mobius-p0-r`, `r ≥ c√E`, and the residual masses small against the contour.  **The last clause, that the active rank-one switching set is exactly `[p_-, p_+]`, is now assembled**, `SwitchingSet.switchingSet_eq_Icc`.  It used to be an import — the paper took it from the classification companion — and the paper proves it internally, from `lem:pick-rigidity`, `lem:circular-rigidity` and `lem:radial-rank` together with continuity of the ordered zero moduli.  Two of those four inputs are now theorems here: `Shields.pick_rigidity` and `Shields.circular_rigidity` are shared, and `SwitchingSet.numerA_denomC_hyp` discharges every hypothesis on the pair `(A, C)` for the symbol of `eq:fAC`.  What they buy is the pencil geometry the deduction consumes — `im_eq_zero_of_multiple_root`, a multiple zero of `H_p` is real, since `C·H_p' = p(A'C - AC')`; `conj_pair_of_norm_eq`, two distinct zeros of equal modulus are a nonreal conjugate pair; and `eq_of_common_root`, a level root determines its parameter, which is what turns `lem:radial-rank` from a statement about parameters into one about the critical points of `f` (`eq_or_eq_of_minDouble`).  `QuadraticPacket.eq_Ioo_of_frontier_subset_pair` then closes it: a nonempty set open in `(0,1)`, avoiding a neighbourhood of each endpoint, whose relative boundary inside `(0,1)` sits in `{p_-, p_+}`, is exactly `(p_-, p_+)`.  **`hopen` is now discharged**, `SwitchingContinuity.isOpen_minTie`, and `switchingSet_eq_Icc_of_conj` is the conclusion without it.  Two facts do it, both cheaper than a general multiset-continuity theorem: the pencil is *affine* in `p`, so `tendstoUniformlyOn_pencilFun` is a bound on `A - C` over a compact set and nothing more; and a nonreal zero of `H_p` is *simple*, because `im_eq_zero_of_multiple_root` makes a multiple one real — so `Shields.eventually_existsUnique_zero_of_simple_zero` tracks exactly one zero into a disc about each member of the tying pair while `Shields.eventually_zero_free_of_tendstoUniformlyOn` keeps every other zero out of the surrounding annulus, `exists_radius_isolating_minTie` supplying the radius from the finiteness of the zeros in a compact disc.  What makes the *tie* survive is not continuity but reality of the coefficients: `pencilFun_conj` makes the second tracked zero the conjugate of the first, so the two moduli agree exactly, and `numerA_denomC_conj` discharges that for `eq:fAC`.  Two inputs remain hypotheses of `switchingSet_eq_Icc` and are formalized nowhere in this repository: `hbd`, the frontier half of the same continuity, where the tying pair collapses onto the real axis so the tracked zeros are no longer simple and a genuine two-into-one count is needed (the *sorting* half is `Shields.orderStat` and its Lipschitz bound, which is shared); and `lem:radial-rank` itself (`htwo` of `eq_or_eq_of_minDouble`, that `f` has no critical point off its poles beyond `τ_±`).  `minDouble_witness` keeps the minimality clause of `MinDouble` from being vacuous |
| `hyp:appNF-packet` | **formalized as a hypothesis**, which is what it is: `PacketExpansion.PacketData` bundles the packet centre, its order, the two radii, the isolating disc, the zeros and the analytic numerator `eq:appNF-Weierstrass` produces after the unit is absorbed.  `eq:appNF-local-ratio` is then the *definition* of `F`, not a further assumption.  **`PacketData` is now derived rather than assumed**, `PacketConstruction.PacketHypothesis.exists_packetData`: `PacketHypothesis` states clauses (2) and (3) on the pair `(N, Q)` and nothing else, and the `PacketData` it yields has `F = N/Q` as an *identity*.  Nothing several-variable is used, because `PacketData` carries no parameter: the factorization is `Shields.exists_zeroFactor` on the disc `V`, which **is** `eq:appNF-Weierstrass` read at one parameter — `W` is the monic `∏(t-a_i)`, `U` is the zero-free `g`, and `B = N/g` is the absorption of `eq:appNF-B`.  Clause (2) enters as the multiplicity-counted `Shields.zeroCount`, so a packet in collision needs no case split; the ambient set shrinks to where `g` is invertible, which is the appendix's own "after shrinking `Π` and `V` if necessary".  Across the parameter space, `PacketFamily.exists_weierstrass` gives `eq:appNF-Weierstrass` with `W` monic of constant degree `r` and **coefficients continuous in the parameter**, for an arbitrary topological parameter space, `\C^d` included.  And the results are now available *from the hypothesis*: `PacketHypothesis.coeff_deform` is the deformation `∮_{|t|=R} = ∮_{Γ₀} + ∮_{∂V}` for the given family `N/Q` itself, at every integer weight, with nothing but clauses (2) and (3) assumed |
| `thm:coalescence` | **proven under `hyp:appNF-packet`** for `eq:coalescence-asymptotic` and the complete-coalescence clause — the profile and its properties are the `def:coalescence-profile` row; `eq:coalescence-asymptotic` is `prop:app-Newton-expansion` at the coalescence configuration, and that is now proved.  **The clause "`Φ_s` is Laguerre--Pólya and its zeros are positive" is conditional**, in both halves, on `thm:first-staircase` of the classification companion, which is quoted as a hypothesis and not asserted: `Coalescence2.isLaguerrePolyaLimit_of_realRooted_approximants` gives membership in the class from real-rootedness of the approximants, and `Coalescence2.isLaguerrePolyaLimit_and_zeros_pos_of_posRooted_approximants` gives membership *together with* positivity of every zero of the limit, from the sharper hypothesis that the approximants' roots are positive — which is what `eq:coalescence-polynomialized` makes of the companion's "zeros in `(0,1)`" — plus `Φ_s(0) ≠ 0`.  Neither Rouché nor Hurwitz is used for the positivity: a positive-rooted polynomial has modulus decreasing along the nonpositive axis, factor by factor, the inequality survives the locally uniform limit, and a zero at a nonpositive real point would force the limit to vanish at `0`.  Otherwise the theorem inherits only the packet hypothesis |
| `prop:app-Newton-expansion` | **proven**, with `eq:appNF-F-expand`, `lem:appNF-outer`'s nonlocal bound and the packet's uniform bound as the explicit hypotheses they are.  The deformation `∮_{Γ₀} = ∮_{|t|=R} - ∮_C` is proved in the paper's own objects and for every integer weight, the weight's own pole at the origin sitting inside `Γ₀` and so not crossed; the local circle may be chosen freely, and the local term is **one divided difference**, `2πi` times the last Newton coefficient of `B(t)t^m` at the packet's zeros, which at a collision is the Hermite coefficient and not a sum of residues.  The scaling `t = τ(1-z/n)` is an **affine change of variable in a one-variable circle integral** — `circleIntegral_affine`, `∮_{|w-c|=‖b‖R}f(w)dw = b∮_{|z|=R}f(c+bz)dz`, whose proof is that the affine image of `circleMap 0 R θ` is `circleMap c (‖b‖R) (θ + arg b)` and a `2π`-periodic integrand does not see the parameter rotation.  **No polycircle about `τ` is ever formed**: `Dnk_split` has already separated the `k`-fold integral into one-variable ones, so the substitution enters one variable at a time and `circleIntegralPow_vandermondeSq_comp_prod` puts the `k` copies back together in the `z` variable, with `Δ(τ(1-z/n))²` inside a `z`-integral where `vandermondeProd_local_sq` scales it.  The error is additive at every step — `norm_circleIntegralPow_vandermondeSq_sub_le` turns a uniform `ε` on the one-variable factor into `(2πR₀)^k(2R₀)^{k(k-1)}k(B+ε)^{k-1}ε` on the `k`-fold integral, never dividing by the limit — which is `rem:appNF-additive` and is what keeps the statement valid at zeros of `𝒥_k`.  `scaling_constant_eq` collapses the powers, the two `(-1)^k` cancelling: the `-C_n` of the deformation against the `dt = -(τ/n)dz` of the substitution.  `appNF_exterior_asymptotic` is `eq:appNF-exterior-asymptotic` with every constant explicit |
| `prop:app-Newton-completeness` | **proven** for the coefficient argument entire, orders included.  The recentring step `eq:appNF-translation` is proven; the finite part, `n^rc_j(z/n)^j = (n^{r-j}c_j)z^j`, puts the normalized polynomial within `∑_j‖n^{r-j}c_j - γ_j‖M^j` of its limit on `‖z‖ ≤ M`; the tail is Cauchy's estimate on the coefficients of the analytic family, giving `O_K(n^{ν-J-1})` with the constant independent of `n` and of the parameter.  **The order bookkeeping of `eq:appNF-adapted-orders` is now formalized**, `AdaptedOrders`: the three cases of a coefficient — a finite real order with an *additive* correction, path-flat, power-irregular — and the selection rule that decides which monomials survive on which stratum.  An index contributes its leading function exactly when `j + ρ_j = ν` and contributes `0` in every other case, including the path-flat and power-irregular ones; the case `j + ρ_j < ν` is proved *divergent*, which is how the coefficient-scale hypothesis forces `j + ρ_j ≥ ν` rather than that inequality being assumed.  Power-irregularity contributes `0` for a reason worth isolating: convergence of `n^{ν-j}c_j` to `L` **is** the statement that the coefficient has order `ν - j` with leading value `L`, so a power-irregular coefficient whose normalization converges converges to zero.  The same bookkeeping serves both halves — `ν = r` gives `eq:appNF-adapted-P`, `ν = ν♯` gives `eq:appNF-adapted-H` — and is proved once.  **And along a monomial scaling the orders are now constructed, not bundled**, `MonomialOrder`: `paramOrder` is the least weight carrying a nonzero monomial — a minimum, because every `μ_ℓ > 0` caps each `κ_ℓ` at `w/μ_ℓ` so the levels below any bound are finite — `levelSum` is the leading function at that weight, a finite sum hence a polynomial, and `hasOrder_scaledCoeff` is `c_j(\mathbf u_n) = n^{-ρ_j}(γ_j + o(1))`.  That last needs no finiteness at all: it is Tannery's theorem against the Cauchy estimate, the factor `n^{ρ-⟨μ,κ⟩}` being `1` on the level, tending to `0` above it, and multiplying a vanishing coefficient below it.  Two respects in which the Lean is weaker than `lem:appNF-order-strata` as the paper states it, and both are the price of that short argument: the expansion here is **pointwise** in `λ` rather than uniform on compacts — which is what `HasOrder` and `AdaptedStratum` are stated at — and it asks `λ` to lie in the polydisc, where the paper allows any compact of `ℂ^d` because `λ_ℓn^{-μ_ℓ} → 0`.  Lifting either replaces Tannery's `n`-independent dominating bound by the paper's `(n_0/n)^{⟨μ,κ⟩}` estimate.  `MonomialStratum.toAdaptedStratum` discharges six fields of the bundle — `rho`, `sigma`, `gam`, `bet`, `ord_c`, `ord_b` — leaving as hypotheses only the two scale inequalities `ge_c`, `ge_b`, which are the paper's own conditions on the path, and the `x`-variable Cauchy data, which the parameter expansion says nothing about.  **Re-reading the orders where a leading function vanishes identically is now built too**, `MonomialRestriction`: `paramOrderOn` is the order relative to a set and `hasOrder_scaledCoeff_on` the expansion at it, for an arbitrary subset, since the sub-`ρ` part of the coefficient is a finite sum whose weight groups are levels and so vanishes identically on the stratum rather than merely to leading order.  `isOpen_levelSum_ne_zero` gives the generic stratum as an open set, `paramOrder_le_paramOrderOn` the monotonicity, and `paramOrder_lt_paramOrderOn_example` shows the two orders really differ.  **And the recursion terminates**, `MonomialTermination`: the leading functions are polynomials, so `levelPoly` makes the cancellation strata algebraic and Hilbert's basis theorem forbids an infinite strictly descending chain of them — the dimension induction the paper gives in prose is replaced by Noetherianity, which is what the recursion consumes.  **The paper's bound `\dim\Sigma\le d` is proved too**, `length_le_of_isPrime_chain`, by reading it in the coordinate ring: `MvPolynomial (Fin d) \mathbb C` has Krull dimension `d`, and an *irreducible* chain --- the paper restricts to components, and irreducibility enters as primality of the vanishing ideal --- is a chain of primes.  What the argument does not cover is the general regular path, whose leading functions are analytic rather than polynomial |

## Known limitations, axioms

There are **no `sorry`s** and no project axioms.  Everything listed as not formalized is
absent, not assumed: nothing here depends on it, so the proven results are unconditional.

What blocks the remainder, against Mathlib `8e45b05`:

1. **Newton polyhedra, and the existence of the order strata.**  Two earlier readings of this
   item are both retired: "analytic Weierstrass preparation is absent" was not the gap, and
   neither, it turns out, was joint analyticity in several parameters.  Mathlib's
   `RingTheory/PowerSeries/WeierstrassPreparation.lean` is still the formal one-variable version
   over an adically complete ring, but `Shields.Analysis.Complex.WeierstrassPreparation` carries
   the analytic statement **with parameter dependence over an arbitrary topological parameter
   space**, so `eq:appNF-Weierstrass` holds on the polydisc with `W` monic of constant degree and
   coefficients continuous in the parameter (`PacketConstruction.PacketFamily.exists_weierstrass`),
   and at a single parameter it produces `PacketData` outright.  What remains absent is **joint
   analyticity in several complex parameters**: at `8e45b05` Mathlib has no Osgood, no Hartogs
   and no polydisc — grepped, zero hits — so the coefficients are continuous rather than
   holomorphic in `\mathbf u`, and the *monomial expansion* `eq:appNF-W`,
   `\sum a_{j,\boldsymbol\kappa}x^j\mathbf u^{\boldsymbol\kappa}`, cannot be formed in several
   parameters.  **At one parameter it is formed**, `WeierstrassExpansion`: the coefficients are
   holomorphic there, so `Complex.hasSum_taylorSeries_on_ball` expands them and
   `weierstrassCoeff` *is* `a_{j,\kappa}`.  That covers the paper's own applications, which run
   along one-parameter objects — the weighted scaling is a one-parameter group,
   `eq:appNF-regular-path` is a path, and `eq:appNF-adapted-orders` is one-parameter and proved.
   **`d = 2` is now formed, and without Osgood**, `OsgoodBidisc.exists_biPowerSeries`.  What the
   expansion consumes turns out to be weaker than joint analyticity, and the whole of it is the
   choice to keep the Cauchy coefficient in **contour** form rather than as an `iteratedDeriv`: a
   derivative in `z` says nothing about the parameter, while a contour integral in `z` is
   holomorphic in the parameter by `Shields.differentiableOn_circleIntegral_param`
   (`differentiableOn_cauchyCoeff_param`).  Expanding *those* coefficients in the second variable
   gives the double family, and Cauchy's estimate at each stage is what makes it summable — the
   first stage's bound `M/R^j` is the second stage's `M`, so `‖a_{j,k}‖ ≤ M/(R^jS^k)` and the
   family is dominated by a product of two geometric series.  The hypotheses are what the
   appendix's construction supplies: separate holomorphy, joint continuity along the contour, and
   a bound on the torus.  Joint continuity is the one genuinely two-variable input and is *not* a
   consequence of separate holomorphy — that is Hartogs — but the Weierstrass coefficients have it
   because they are contour integrals of a continuous integrand.  So Osgood is off this list for
   two parameters.  **And for `d`**, `OsgoodPolydisc.exists_pi_expansion`: the same induction, with
   the Cauchy estimate carried as part of the statement.  `PolyHyp` is the hypothesis package in
   the form that propagates — joint continuity, separate holomorphy on an open `V ⊇ \overline
   B(0,R)`, a bound on the torus — and `polyHyp_cauchyCoeff` is the step: peeling the first
   coordinate replaces `f` by its Cauchy coefficients, which satisfy the same package with `M`
   replaced by `M/R^j`.  That the regeneration works at all is because
   `Shields.continuous_circleIntegral_param'` was already stated over an **arbitrary topological
   parameter space**, so no new continuity lemma was needed after all, and
   `Shields.differentiableOn_circleIntegral_param` is applied one coordinate at a time, which is
   all the induction consumes.  The domination is `summable_pi_geometric`, a `d`-fold product of
   geometric series, and `polyHyp_prod` is the non-vacuity witness.  Neither statement subsumes
   the other: the `d`-variable one wants joint continuity in every variable, the two-variable one
   wants nothing global of the first.  `torusIntegral` exists upstream and is still connected to no
   several-variable Cauchy formula and no several-variable power series, but nothing here goes
   through it.  **And the face expansion now applies to a `d`-parameter family**,
   `FaceExpansionPi.exists_pi_face_expansion`: `NewtonFace.mono_face_expansion` was stated for an
   *abstract* monomial family, and its two non-balance hypotheses are now theorems.
   `monoWeight_support_finite` is the local finiteness behind `eq:appNF-delta-D` — the deduction
   `NewtonFace`'s own header recorded as unformalized — and it is made one coordinate at a time,
   `μ_ℓκ_ℓ ≤ ⟨μ,κ⟩ < r+1` giving `κ_ℓ < (r+1)/μ_ℓ`, so no minimum over the coordinates is taken
   and `d = 0` is not a special case.  `summable_monoValue_pi` is the absolute convergence on the
   polydisc, from the Cauchy estimate and the bounded `x`-degree.  The balance `eq:appNF-balance`
   stays a hypothesis, which is what it is in the paper: a property of the particular `W`, not of
   the expansion — and it is no longer a hypothesis either, `exists_face_of_support`:
   with positive weights and a bounded `x`-degree the support below any level is finite, so the
   weight **attains** its minimum on the support, and `exists_min_monoWeight` produces the balance
   at that value.  The exposed face `\mathcal F_D(\boldsymbol\mu)` of `eq:appNF-face-D` is then a
   nonempty finite set with `r ≤ r_0`, the monic term `x^{r_0}` supplying the upper bound.  So for a
   fixed weight vector the polyhedron's exposed face is constructed rather than assumed, and what is
   left of the geometric half of `thm:Newton-face` is the polyhedron as a *global* object — its
   faces across all `\boldsymbol\mu` at once — rather than the coefficients or any single face; the
   *order* form
   `eq:appNF-adapted-orders`, which is what `prop:app-Newton-completeness` actually consumes, is
   one-parameter and is proved (`AdaptedOrders`).  The remaining piece for that proposition is
   the **existence** of the order strata.  The paper now proves the base of it,
   `lem:appNF-order-strata`, and `MonomialOrder` formalizes that: along a monomial scaling the order
   is the least weight whose level does not vanish identically, the leading function is that level,
   and the expansion is Tannery's theorem against the Cauchy estimate.  What is left is the
   recursion into the cancellation subvarieties, and it splits in two.  **Its step needs no
   subvarieties at all**, `MonomialRestriction`: `paramOrderOn` is the order relative to an
   arbitrary set of parameters — the least weight whose *level* does not vanish identically there —
   and `hasOrder_scaledCoeff_on` is the expansion at it, for a set that need not be a variety, be
   irreducible, or even be closed.  What changes on a stratum is only which weight is minimal; the
   analysis is the same Tannery argument, because the sub-`ρ` part of the coefficient is a
   **finite** sum, and grouping it by weight turns it into a sum of levels that vanish at every
   point of the stratum — so it contributes nothing pointwise, not merely to leading order.
   `paramOrder_le_paramOrderOn` is the monotonicity, `paramOrderOn_eq_paramOrder` says no recursion
   is entered where the ambient leading function survives somewhere on the stratum, and
   `paramOrder_lt_paramOrderOn_example` is the non-vacuity: `u_1-u_2+u_1^2` at equal weights has
   ambient order `1`, and order `2` on `\{λ_1=λ_2\}` with leading function `λ_1^2`.
   **And the recursion stops**, `MonomialTermination.not_infinite_cancellation_chain`, by a route
   the paper does not take:
   along a monomial scaling the leading functions are *polynomials*, so `levelPoly` realizes each
   as an element of `MvPolynomial (Fin d) ℂ` and the cancellation strata are **algebraic**, not
   merely analytic.  A strictly descending chain of algebraic sets is a strictly ascending chain of
   vanishing ideals in a ring that Hilbert's basis theorem makes Noetherian, so no such chain is
   infinite — no dimension theory enters, and the chain condition is what the recursion actually
   consumes.  **And the paper's bound is proved too**, `length_le_of_isPrime_chain`:
   Mathlib carries no dimension of an algebraic *set*, but it does carry
   `MvPolynomial.ringKrullDim_of_isNoetherianRing`, so the coordinate ring has Krull dimension `d`,
   and a chain of *irreducible* strata is a chain of primes whose length `Order.LTSeries`
   bounds by it.  Irreducibility is the paper's own word — its restrictions are to components —
   and it is taken in the algebraic form "the vanishing ideal is prime"; without it the bound is
   false, since a strict inclusion of reducible sets can preserve dimension.  `vanishingIdeal_univ`
   is the anchor that a chain can start at `ℂ^d`: a polynomial vanishing everywhere is zero, so the
   whole space is irreducible.  What remains is the **scope**, and it has narrowed to `d ≥ 2`.
   Along the general regular path `eq:appNF-regular-path` the `ε_{ℓ,n}` make the leading functions
   analytic rather than polynomial, so neither argument above reaches their zero sets — but **in
   one parameter neither is needed**, `codiscrete_generic_of_analytic`: the identity theorem makes
   a leading function analytic and not identically zero on a preconnected open set nonzero off a
   *discrete* subset, which is exactly the paper's "proper analytic subset", and the generic
   stratum is its codiscrete complement.  The bound follows in the same case and by the paper's own
   reason: a restriction is to an irreducible component, the components of a discrete subset of
   `ℂ` are points, and `no_next_stratum_of_singleton` says a leading function not identically zero
   on a point leaves no stratum after it — one strict restriction, which is `\dim\Sigma \le d` at
   `d = 1`.  That is the case the paper's own applications run in, the weighted scaling being a
   one-parameter group and `eq:appNF-regular-path` a path.  What is genuinely out of reach is
   **analytic `d ≥ 2`**, where a proper analytic subset is not discrete, its components are
   positive-dimensional, and the chain bound needs Rückert's basis theorem or an equivalent.
   That is why the paper keeps its own argument and should — its sentence is stated for the
   analytic strata the general path produces, and it carries the bound with the irreducibility it
   already assumes.  The route taken here is the narrower one, not a simplification of it
   (`banked.txt` BANK-51).
2. **The one-variable deformation `∫_{Γ₀} = ∫_{|t|=R} - ∫_{C_n}` is no longer on this list.**
   It is `PacketExpansion.coeff_deform_weight`, and `exists_dnk_split_data` discharges the one
   hypothesis `Expansion.Dnk_split` carried, so the `2^k` expansion of `𝒟_{n,k}` holds outright
   for a packet.  The mixed polycontour once recorded here was never needed either — the
   Andréief integrand separates, so the deformation is applied one variable at a time and no
   integral with different radii in different variables is ever formed.  What the deformation
   consumes is the packet geometry, which is item 1.  The single-pole case of the same argument,
   for the appendix's *rational* integrand, is `ResidueMoment.residue_pole`: the circle is moved
   onto the pole by `Shields.circleIntegral_prod_indep` with a constant node family, translated
   to the origin, and evaluated by Mathlib's centred Cauchy formula.
3. **Mittag-Leffler functions `E_{α,β}` and their zero theory.**  Absent; the nearest in-flight
   work is the generalized hypergeometric PR
   [#41980](https://github.com/leanprover-community/mathlib4/pull/41980).  What `thm:ML-spectrum`
   still takes from outside is now **the zero set of `E_{m,m}` and nothing else**,
   `MLZeroInput.MLZeroData`: the zeros are positive, increasing, exhaustive and simple.  Nothing
   about how they are *indexed* — that was a field of all three bundles and is now a theorem,
   `SmallIndexBase.MLSpectrumData.align_holds_of_three_le`, for every `m ≥ 3`.  Hadamard's
   genus-zero product was the other cited statement and is now a theorem too.
   **Simplicity is no longer among them** — nor local uniformity, nor exhaustion: once the
   product is available `Φ_m` *is* a canonical product on distinct nodes, and
   `Shields.deriv_canonicalProduct_ne_zero` makes the zeros simple.  What remains cited is
   Popov–Sedletskii's zero set, and **it is exhibited only at `m = 2`**: `MLZeroTwo.mlZeroDataTwo`
   is the tree's one `MLZeroData` witness, so every conclusion the chain draws at `m ≥ 3` — this
   module's alignment included — is a statement about any bundle meeting those hypotheses rather
   than about an object built here.  Constructing an `m ≥ 3` witness *is* the zero theory of
   `E_{m,m}`, which is this item.  **`Φ_m` is also now proved entire on its own**, `PhiEntire.differentiable_Phi`, straight from `eq:Phi-m` by the Weierstrass `M`-test — previously entirety was only available *through* the product, so the Hadamard reduction could not even be stated for `Φ_m`.  `Phi_eq_mul_canonicalProduct_of_quot_const` states it: given the zeros positive, distinct and of summable reciprocals, `eq:Phi-product` holds **exactly when** the entire quotient is constant, and `differentiable_entireQuot_Phi` supplies the entirety outright.
   **Hadamard** is reduced to one statement by `EntireDivision`: the quotient of `Φ_m` by the
   product is *entire*, so the theorem is the constancy of that quotient, which needs a lower
   bound for the product — minimum modulus via Cartan, or Poisson–Jensen for `f'/f`.  Jensen's
   formula and Borel–Carathéodory are both in Mathlib at `8e45b05`, as is Phragmén–Lindelöf;
   minimum modulus, Cartan and Poisson–Jensen are not, and neither is a holomorphic logarithm of
   a zero-free entire function.  **Cartan is not needed on half the plane**: `MinimumModulus`
   proves `‖∏(1-λ/w_j)‖ ≥ 1` for `\Re λ ≤ 0` outright, factor by factor, because the zeros are
   *positive reals* — no exceptional set, no counting function, no clustering — so
   `norm_entireQuot_le_of_re_nonpos` bounds the quotient there by the same `Γ(m)\exp(‖λ‖^{1/m})`
   that `Φ_m` obeys.  **And the off-discs bound is now proved too**,
   `MinimumModulusBands.log_norm_canonicalProduct_ge`: the factors split by size — `≥ 1` below
   `R/2`, `≥ 1-R/w_j` above `2R` with `\log(1-x) ≥ -2x`, and `≥ \mathrm{dist}(λ,w_j)/w_j ≥ η/2R`
   in the middle band — and the three assemble into a single *summable* minorant of
   `\log‖1-λ/w_j‖`, whose sum is `-2R∑_{w_j ≥ 2R}w_j^{-1} + |B|\log(η/2R)` with `B` any finite
   index set containing the middle band — the far band charged against its own **tail**, since the
   whole reciprocal sum is only `O(R)` and would leave the exponent at `1`.  No Cartan lemma and no counting function of the general theory
   enter; only that the zeros lie on a ray.  **The arithmetic is now proved too**, `ProductGrowth`: the
   middle band sits inside a `Finset.range` of size `⌈(2R)^{1/m}/c⌉` because `(cj)^m ≤ w_j` makes
   a zero below `2R` force a small index (`card_band_le`), and the far band's reciprocal sum is at
   most `j₁/(2R) + (c^m)^{-1}(j₁-1)^{-1}` for any split point `j₁ ≥ 2` (`tsum_farRecip_le`), the
   tail resting on `∑_{j≥n}j^{-2} ≤ (n-1)^{-1}` proved by telescoping.  Taking `j₁ ≈ √R` makes the
   far band cost `O(R^{1/2})` — the *whole* reciprocal sum would only have given `O(R)`, which is
   why the sharpening matters — and the middle band `O(R^{1/m}\log R)`.  Both exponents are below
   one, and only the **lower** growth bound is used; no upper bound on `w_j` is needed.
   **`eq:Phi-product` is now proved**, `PhiProduct.Phi_eq_canonicalProduct`, and Hadamard is off
   the cited list entirely.  Three things closed it, none of them the tools the general theory
   reaches for.  **The `η`-discs never had to be removed**, so no maximum principle over them
   enters: on a circle `‖λ‖ = R` the distance to a *real* zero is already
   `‖λ - w_j‖ ≥ |R - w_j|`, so a radius far from every `w_j` gives the bound at every point of
   its circle, and `RadiusSelection.frequently_dist_ge_one` produces such radii by pigeonhole —
   the candidates are spaced `3` apart, each zero blocks at most one, and `index_lt_ceil` bounds
   how many zeros can block anything.  **Constancy needs no holomorphic logarithm**: Mathlib has
   Morera for the plane (`Differentiable.isExactOn_univ`), so a primitive `F` of `g'/g` makes
   `g\exp(-F)` have zero derivative and `exists_entire_log` writes `g = \exp h` outright.  **And
   the growth hypothesis is `Λ(R) = o(R)`, not a power bound**, which is what the three bands
   actually deliver: `HadamardConstancy.eq_const_of_frequently_sphere_norm_le` takes the bound on
   a *frequent* set of circles, carries it to the disc by the maximum principle, reads it on
   `\Re h`, makes it two-sided by Borel–Carathéodory, and kills `h'` by Cauchy's estimate.
   **And that bundle is now known to be inhabited**, `MLZeroTwo.mlZeroDataTwo`: at `m = 2`,
   `Φ_2 = \operatorname{sinc}\sqrt λ`, so the zeros are `π²(j+1)²` and every field is elementary —
   `zero` and `exhaust` from `Phi_two_mul` read forwards and backwards, `simple` by differentiating
   `Φ_2(u²)u = \sin u` at a zero, where the value term drops and `\cos u ≠ 0` because
   `\sin² + \cos² = 1`.  `mlSpectrumDataTwo` carries it up the chain, so `thm:ML-spectrum`'s
   hypotheses are not vacuous and every theorem quantified over them says something.  **Building
   that witness is what found the bundle's `align` field to be off by one, and unsatisfiable at
   every `m`.**  The paper's `w_{m,j}` runs from `j = 1` and says so three
   times — `eq:Phi-product` is a product over `j ≥ 1`, `eq:Phi-sums` starts at `w_{m,1}`, and
   `m = 2` is given outright as `w_{2,j} = π²j²` — while a Lean enumeration starts at `0`, so
   `w j` is `w_{m,j+1}` and belongs against the `(j+1)`-st two-term zero.  Against the `j`-th the
   error tends to the full spacing `π/\sin(π/m)`, which `radius_lt` forbids outright, so the
   three bundles were empty and everything taking one was vacuously true.  `m = 2` is the sharpest
   witness of the indexing as well as of satisfiability: there the subdominant terms of
   `eq:root-unity-ML` are absent altogether, the zeros *are* the two-term zeros, and the corrected
   alignment holds with **zero** error.  `scripts/check_ml_index_alignment.py` runs the comparison
   for `m = 2, …, 6`.
   `MLZeroInput.MLZeroData` is the consequence: what `thm:ML-spectrum` cites is now the **zero
   set** of `E_{m,m}` — positive, increasing, exhaustive, simple, aligned — and
   `MLZeroData.toProductData` rebuilds `MLProductData` from it, the growth `(cj)^m ≤ w_j` coming
   from the alignment rather than being assumed.  **The alignment** splits the same way.  Its analytic half is the Rouché
   comparison between the discs, which `MittagLefflerAsymptotic` confines to `2ρ\sin(π/m) ≤ 1`
   only because its lower bound is the linear `|1-e^v| ≥ |v|(1-|v|)`; `MittagLefflerGap`
   removes that restriction — `1-e^v` vanishes only on `2πi\Z`, so it is bounded below on any
   closed annulus inside `‖v‖ < 2π`, and `norm_mlDom_ge_of_annulus` carries the bound out to the
   full spacing `π/\sin(π/m)`.  **The consequence that bound was for is now a theorem**,
   `exists_threshold_Phi_ne_zero`: past a threshold `Φ_m` has *no zeros on the positive real axis
   outside the discs*, the two bounds carrying the same exponential scale so that the gap
   `ϰ_m > 0` decides between `c` from below and `(m-2)e^{-ϰ_ms}` from above.  So the analytic half
   of the alignment is closed, and with it **most of what `align` was for**.  `MLSeparation`:
   two zeros in *different* Rouché discs are a full spacing apart, and past the threshold there is
   at most one zero per disc and none outside, so the zeros are **separated** — and a separated
   increasing sequence grows linearly whatever it is indexed by (`exists_growth_of_separated`).
   Which disc a zero sits in never enters.  `MLZeroData.prod_of_zeroSet` is the consequence: for
   `m ≥ 3` the factorization `eq:Phi-product`, and so everything the canonical product carries —
   local uniformity, exhaustion, simplicity, `eq:Phi-sums` — rests on the zero *set* alone, with
   the cited indexing nowhere in it.  Unboundedness of the zeros is not assumed either,
   `tendsto_atTop_of_zeros`: a bounded increasing sequence of zeros would accumulate, and the
   identity theorem against `Φ_m(0) = 1` forbids it.  What was left of the alignment was the
   *indexing*, needed by **one** consumer, `zero_asymptotic` — a statement *of* the paper rather
   than an input to anything else here — and that too is now proved, so the field is deleted from
   all three bundles.  **The indexing was never without a handle.**  Every
   bound above is asymptotic and silent below its threshold, which is why the finite count over the
   initial segment is out of their reach; `eq:Phi-sums` is not asymptotic.  It is an exact identity
   about the whole zero set, and because every term of `∑ w_j^{-1} = Γ(m)/Γ(2m)` is positive it
   bounds a single zero: `MLSpectrumData.factorial_div_le_w` puts **every** zero at or above
   `(2m-1)!/(m-1)!`, with no estimate anywhere in the proof.  Newton's identities turn the `e_j`
   into the power sums, whose `p_k^{-1/k}` increase to the first zero, so finitely many *already
   proved* identities bound it as sharply as wanted — measured in
   `scripts/check_ml_power_sums.py`, **one** clears the first Rouché disc for every `m ≥ 4` and
   **two** for `m = 3`, and `e_1` alone separates the shift from its neighbours by factors up to
   `10^{23}`.  So the finite count is not blocked on absent machinery, and the
   factorial-against-power inequality it reduces to is now most of the way built.
   **`FactorialStirling.stirling_le_factorial_ratio` is the analytic core**:
   `(2m-1)!/(m-1)! ≥ (√π/e)·(4m/e)^m`, with the *sharp* constant `4/e = 1.4715…` against the disc
   edge's `1.4204…`.  Nothing cruder serves — pairing `k` with `3m-1-k` gives `√2 m = 1.4142m`,
   which is **below** the edge, and the central-binomial route has the right constant but loses a
   factor `2(2m+1)`, which a `3.6%` margin only recovers past `m ≈ 250`.  Mathlib's
   `Stirling.sqrt_pi_le_stirlingSeq` is effective at every `n ≠ 0`, which is what makes the sharp
   constant available at all.  `MLSpectrumData.lt_rpow_w_of_lt` is the reduction it feeds: any
   level whose `m`-th power is under the ratio lies below every zero.

   **That arithmetic is now done**, `EdgeInequality`, and with it the paper's
   "the index `j = 0` is carried by the two-term function alone ... no zero transfers" is a
   theorem for `m ≥ 4` rather than a citation: `MLSpectrumData.firstEdge_lt_rpow_w` puts every
   zero of `Φ_m` strictly beyond the first Rouché disc's lower edge, by a route that touches none
   of the asymptotics.  `Real.sin_gt_sub_cube` carries `x - x³/6`, not the `x³/4` a cruder reading
   expects, which gives `K_m ≤ m + 1.86/m`; the edge scaled by `e/(4m)` is then under `1 - 0.48/m`,
   and `1 - x ≤ e^{-x}` raises that to `e^{-0.48}` however large `m` is; and `e^{-0.48} < √π/e` is
   `e^{1.04} < π`, which `e^{0.04} ≤ 1/0.96` settles.  `m = 4` is separate and exact,
   `\sin(π/4) = √2/2` making the edge `√2(5π/4 - 1/4)` outright.  **And `m = 3` is closed too**,
   `MLPowerSum`: there the first symmetric function alone is short — `60` against an edge of
   `61.3` — so the *second* is used, through the second power sum `p_2 = e_1^2 - 2e_2 = 1/5600`,
   which puts every zero at or above `√5600 = 74.8`.  Newton's identity is proved at the
   truncations, where it is the ordinary expansion of a square over
   `Finset.powersetCard_succ_insert`, and carried to the limit by `tendsto_recEsymm`.
   `MLSpectrumData.firstEdge_lt_rpow_w_ge_three` is the two cases together: **no zero of `Φ_m`
   reaches the first Rouché disc, for every `m ≥ 3`** — the whole range where the two-term
   function has a subdominant remainder at all, `m = 2` having its zeros outright in `MLZeroTwo`.

   What was left of the indexing was the count over the discs *between* the first and the
   threshold, and **it is now closed**.  It was never going to close on the analytic side: the
   number of such discs grows like `m\log m/4π^2`, so there is no uniform finite verification,
   every bound in `MittagLefflerGap` is asymptotic and silent there, and the power sums reach the
   *first* zero only because a single reciprocal cannot exceed their total.  Worse, **no termwise
   bound reaches the interior discs at all**: at `s_k` the subdominant terms sit simultaneously
   near zeros of their own cosines, because `\sin a_ν ≈ (2ν+1)\sin a_0` makes every
   `s_k\sin a_ν` an odd multiple of `π/2` at once, so the residuals alternate in sign and the true
   remainder falls below the triangle-inequality bound by up to `10^6`
   (`scripts/check_ml_interior_count.py` measures it).  The count comes from the **coefficient**
   side instead.  `TaylorGap`: writing `Φ_m(λ) = ∑(-1)^nc_nλ^n` with
   `c_n = (m-1)!/((n+1)m-1)!`, the consecutive ratios `c_{n-1}/c_n = ∏_{i<m}(nm+i)` are blocks of
   `m` consecutive integers, and consecutive blocks separate by a factor `≥ 16` as soon as
   `4(k+1) ≤ m` — a Hadamard gap.  So on the circle `|λ| = ((k+1)m)^m` the `k`-th coefficient
   dominates the whole rest of the series, and Rouché against the monomial
   (`Shields.zeroCount_eq_of_dominant`, fed by the two-sided geometric comparison
   `tsum_ite_le_of_geometric`) counts **exactly `k`** zeros inside.  `GapPlacement` supplies the
   pairing bound `(a(a+m-1))^m ≤ (∏_{i<m}(a+i))^2 ≤ (2a+m-1)^{2m}/4^m` that places the circle, and
   `CountEnumeration` reads the count back onto the enumeration as `w_{k-1} < ((k+1)m)^m ≤ w_k`.
   The circle is an exact `m`-th power, so `DiscPlacement` turns that into two comparisons of
   linear expressions, `s_k + ρ < (k+1)m < s_{k+1} - ρ`, needing only `m ≤ K_m ≤ m + 1.86/m`.
   **`IndexAlign` splices the two regimes.**  `SubdominantGeom` sums the subdominant terms
   geometrically — `\cos(π/m) - \cos a_ν ≥ 4\sin(2π/m)ν/m` across the whole range, giving a
   criterion with **no factor of `m`** in it — so from `k_0 = ⌊m/5⌋ - 1` upward the Rouché
   comparison is effective: each disc holds exactly one zero (`existsUnique_Phi_zero_disc_geom`),
   the gaps between them hold none (`Phi_ne_zero_gap`), and each disc holds a *real* one by the
   sign change (`exists_real_zero_disc`).  An induction propagates the interleaving upward from
   the coefficient count's last disc, and `MLSpectrumData.align_of` is the result.
   **Its three numeric criteria are discharged**, `AlignDischarge`, so
   `MLSpectrumData.align_holds` carries no hypothesis but `m ≥ 10`: the alignment holds at the
   radius `ρ_m = 1/(8\sin(π/m))`, exactly the cap `DiscPlacement` is stated at, so no constant
   moves.  Two facts make it uniform.  `\sin(π/m)` cancels out of the geometric exponent at a
   two-term zero, `4\sin(2π/m)s_k/m = 8π\cos(π/m)(k+1/2-1/m)/m`, leaving nothing transcendental
   but `\cos(π/m) ≥ 19/20`; and `k_0 = ⌊m/5⌋ - 1` satisfies **both** `1 ≤ k_0` and `5k_0 ≥ m-9`,
   whose convex combinations beat either — weight `1/2` gives `k_0 + 1/2 - 1/m ≥ m/10`, weight
   `4/5` gives `k_0 + 3/2 - 1/m ≥ (4m+4)/25`.  The floor bound alone does not: it leaves the gap
   exponent below what it needs at `m = 10, 11, 12` and 2% above it at `m = 13`, which no crude
   `\exp` bound survives.  What is left after that is `\exp(19π/25) > 10` and
   `\exp(152π/125) > 20`, from `e^2 > 7.389`, `e^3 > 20.08` and `e^x ≥ 1 + x`.
   `scripts/check_ml_align_discharge.py` measures every step of the chain.
   **Below `m = 10` the base comes from the first Rouché disc instead**, `SmallIndexBase`, so
   `MLSpectrumData.align_holds_of_three_le` carries no hypothesis but `m ≥ 3` and the citation
   is the zero set alone over the whole range where `Φ_m` has a subdominant remainder at all.
   Nothing was wrong with the induction there: `align_base`, `align_step` and `align_from` are
   stated at `3 ≤ m` throughout, and their three criteria hold at `k_0 = 1` for every `m ≥ 3`,
   the tightest clearing by a factor of five.  What is silent below `m = 10` is only the
   coefficient count, whose `5(k_0+1) ≤ m` admits no `k_0 ≥ 1` there.  The disc supplies the
   base directly: `MLPowerSum.firstEdge_lt_rpow_w_ge_three` puts every zero above
   `s_1 - ρ'_m` with `ρ'_m = 1/(4\sin(π/m)) = 2ρ_m`, and `exists_Phi_zero_unique` puts exactly
   one in that disc, so the one it holds is `w_0` and `w_1` is beyond it — which is
   `align_from`'s pair of inputs at `k_0 = 1`, with room to spare because the alignment radius
   is half the disc's.  The same cancellation runs again, twice: `ϰ_m = 2\sin(2π/m)\sin(π/m)`
   makes `ϰ_m·\mathrm{firstEdge}(m) = 2\sin(2π/m)(π(3/2-1/m) - 1/4)`, and `4ρ'_m\sin(π/m) = 1`
   clears the radius out of both threshold arguments, leaving one inequality per criterion over
   seven values.  The disc route and the count route are complementary rather than redundant —
   the disc's circle threshold fails at `m = 11` — so neither covers the whole range alone.
   `scripts/check_ml_small_m_base.py` measures every step of that one.
   Positivity and reality *are* closed, and reality twice over.  **Gauss's
   multiplication formula is no longer on this list.**  Mathlib carries the `k = 2` duplication
   formula only, with the general case an explicit TODO in
   `Analysis/SpecialFunctions/Gamma/BohrMollerup.lean`, and `eq:Phi-hypergeom` was recorded here
   as waiting on it.  It does not need it: the identity is used at integer arguments, where the
   multiplication formula is a statement about factorials and reduces to reindexing a finite
   product.
4. **Pólya frequency sequences and Schoenberg–Edrei.**  Absent, and no open PR.  This is the
   ambient setting of §2's eleven imports.  The **Laguerre–Pólya class itself is no longer a
   gap**: `Shields.Analysis.Complex.LaguerrePolya` defines it, closes it under locally uniform
   limits, and proves the zero-attraction statement, which is what `cor:appNF-LP` needs.
5. **`lem:appNF-effective-rank` is no longer on this list.**  The step recorded here as
   analytic geometry — the choice of `λ^0` "in the dense open subset on which the generic value
   is attained, `\deg\gcd` being upper semicontinuous" — is not analytic geometry.  It is the
   Bézout comparison plus one compactness, and it is now proved:
   `GcdSemicontinuity.isClosed_hasCommonFactor` shows `\{\deg\gcd ≥ d\}` closed for **any**
   family whose coefficients merely vary *continuously*, since a common factor of degree `≥ d`
   is a nonzero syzygy `AP + BH = 0` in a fixed finite-dimensional space, and normalizing
   `(A,B)` to the unit sphere makes the projection a closed map.  Nothing analytic is used.
   Openness of `\{r_{\mathrm{eff}} ≥ k\}` then makes the dense open subset unnecessary rather
   than merely available: an open set whose complement is dense is empty, so "`r_{\mathrm{eff}}
   < k` generically" and "`r_{\mathrm{eff}} < k` everywhere" are the same hypothesis
   (`ExposedFamily.Jk_eq_zero_iff` and `Jk_eq_zero_iff_forall`), and the converse only ever
   needed one point.

6. **`eq:mobius-edge-expansion` and `eq:mobius-symmetric-bounds` are no longer on this list.**
   Neither needed the machinery recorded here.  The edge expansion was to have used a
   quantitative implicit function theorem; it uses one-variable Rouché on the eliminated
   equation, at a radius set by the error, which gives existence *and* rate together.  The
   differentiated symmetric bounds were to have used differentiation under the contour integral
   in `x`; affineness of the pencil in the parameter puts the parameter in a resolvent instead,
   where `Shields.hasDerivAt_circleIntegral_inv_sub` differentiates by an algebraic identity on
   the difference quotient.  The tail this item used to carry — that the data bounds
   enter `EdgeRate` and `SymmetricDerivative` as hypotheses rather than being computed from
   `Symbol` — is **stale**: `PencilPacket` computes them for the named symbol.  `packetEta` is
   the explicit `O(E^{1/2})` with every constant, the four `(j,\ell)` clauses of
   `eq:mobius-raw-normal-form` are `norm_packetF_sub_le` and its three companions,
   `norm_criticalPoly_pencil_le` is the `𝔊`-level bound they feed, and
   `exists_critical_pencil_pos`/`_neg` are the edge expansion itself.  What is assumed is
   `PacketHyp`, whose fields are conditions on the symbol and the radius — the slice, positivity,
   `r^2 = radiusSq`, `r ≥ c√E`, and smallness of the residual masses against the contour — not
   undischarged analysis.

**On the hypothesis bundles, and whether they are inhabited.**  Appendix A is stated over bundles
— `hyp:appNF-packet` is `PacketExpansion.PacketData`, the order strata are
`StrataExhaustive.AdaptedStratum`, the scaling-invariant family of `lem:appNF-effective-rank` is
`EffectiveRankGeneric.ExposedFamily` — and **a theorem quantified over an empty bundle is
vacuously true**.  Nothing in a green build notices: the axiom guards pass, `#print axioms` is
clean, and a coverage table reads "proven".  This was not hypothetical here: `MLZeroData` *was*
empty, its index alignment off by one and unsatisfiable at every `m`, so the whole
`thm:ML-spectrum` chain proved nothing until `MLZeroTwo` was built and the field corrected.

`NonVacuity` now supplies a smallest witness for **every** bundle in the tree, each chosen to be
non-degenerate in the field that would otherwise be satisfied vacuously:

| bundle | witness |
|---|---|
| `PacketExpansion.PacketData` | `packetDataTwoNodes` — two *distinct* nodes and an entire numerator, so `F` is a genuine ratio |
| `PacketConstruction.PacketFamily` | `packetFamilyOnePole`, its count by `Shields.zeroCount_eq_card` |
| `PacketConstruction.PacketHypothesis` | `packetHypothesisOnePole`, through `toHypothesis` |
| `StrataExhaustive.AdaptedStratum` | `adaptedStratumConst` — the orders are *attained*, not dodged |
| `MonomialStratum.MonomialStratum` | `monomialStratumConst`, on `paramOrder_nonneg` |
| `EffectiveRankGeneric.ExposedFamily` | `exposedFamilyLinear` — the weighted scaling **acts**, `λ ↦ cλ` moving the root of `X - λ`, so `actP` constrains something; on a one-point space it would be a tautology |
| `RepeatedFactor.IsFaceRoots` | `isFaceRoots_rootsOfUnity` |
| `SESymbol.OnSlice` | `onSlice_sliceSymbol`, and `onSlice_packetSymbol` |
| `OnSliceN` | `onSliceN_indicator` |
| `OpeningAsymptotics.OpeningRegime` | `openingRegime_oneDivSucc` — a residual mass that really tends to `0` |
| `SESymbol.PacketHyp` | `packetHyp_witness` |
| `OsgoodPolydisc.PolyHyp` | `polyHyp_prod`, which was already there |
| `MLZeroInput.MLZeroData` | `MLZeroTwo.mlZeroDataTwo` |

`SESymbol` itself carries no proof field, so it is inhabited for free.  One of these was not a
formality: **`PacketHyp` cannot be witnessed by a symbol of zero residual mass**, since
`eq:mobius-p0-r` reads `radiusSq = α₁β₁E + (1-E)E_AE_C`, which vanishes with `E` and takes
`r_pos` with it — so `packetSymbol` carries two tails of `1/1024`, small enough for the contour
conditions and large enough for `r > 0`.

**A correction to the previous version of this file.**  It listed Andréief's identity and
"contour-integral asymptotics — localization, saddle-point control, the `2^k`-fold expansion"
among the unreachable items, and concluded that a complete formalization "would be a multi-year
effort".  Both claims were wrong.  Andréief was already proved in the sibling development and is
now copied in, closing `lem:appNF-Andreief` outright.  And the appendix's proof uses contour
deformation, Rouché, Cauchy–Binet, the residue theorem and Hurwitz — **the word "saddle" does not
occur in Appendix A at all**; its three occurrences in the paper are in §1, §5 and §6, naming the
index `a(r)` of the escaping-pole regime that `rem:appNF-scope` explicitly places outside the
theorem.  So the absence of stationary-phase machinery from Mathlib does not block the appendix.
What survives from that list is items 1, 3 and 4 above.

**One internal coupling to know about.**  `RepeatedFactor.Phi_eq_mlSeries` is proved by `rfl`.
That is deliberate — it is what certifies that the transverse-face profile and
`MittagLefflerZeros.Phi` are the same function rather than two lookalikes — but it makes the
*definitional form* of `Phi` load-bearing outside its own module.  The constraint is recorded at
the definition site.

## Verification

Every headline result has its `#print axioms` footprint pinned by `#guard_msgs` in
`NewtonBoundary/AxiomCheck.lean` — 655 guards.  All but two report
`[propext, Classical.choice, Quot.sound]`; `appNF_termination_needs_k_le_r` and
`appNF_step_bound_sharp` report the shorter `[propext, Quot.sound]`, their proofs being pure
`omega`.  Pinning the *actual* footprint rather than the ambient one is the point of the guard,
and every pin was measured rather than written by hand.

The guards are a regression test, not documentation, and the negative test is **run against this
development, not assumed**: injecting a `sorry` into `fugacity_linearization_exact` makes its
footprint report `sorryAx`, `#guard_msgs` errors on the mismatch, the failure propagates to
`fugacity_scaling_increment` downstream, and `lake build` exits 1.

`../scripts/` is the numerical companion; `../scripts/verify_coalescence_recentering.py` checks
the same zero lattice at four separations and enumerates the case (B) arithmetic.

## License

MIT — see `LICENSE.txt` in this directory. This directory is also subject to
the patent and trademark terms in the LICENSE.txt at the root of the
repository.
