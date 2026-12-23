# Lean formalization

Lean 4 / Mathlib formalization of *Reconstruction of Schoenberg–Edrei symbols from a
limiting zero measure*.  Namespace `EdreiRecon`, toolchain
`leanprover/lean4:v4.34.1`, Mathlib `v4.34.1`.

```bash
lake exe cache get
lake build
```

The build must end exit 0.  Do **not** build on `/mnt/c` — use an ext4 working copy;
`~/edreirecon-lean-setup.sh` makes one, reusing the sibling papers' package clones since
the pinned toolchain and manifest revisions agree.

**A green build does not prove the root re-export is complete.**  The `lean_lib` glob
compiles every module under `EdreiRecon/` whether or not `EdreiRecon.lean` imports it, so
a module can build, report exit 0, and still be unexported.  Check the re-export against
the directory listing, not against the build:

```bash
comm -13 <(grep -oP '^import EdreiRecon\.\K\S+' EdreiRecon.lean | sort) \
         <(cd EdreiRecon && ls *.lean | sed 's/\.lean$//' | sort)
```

Anything printed is a module the glob builds and the root does not export.  Two distinct
objects sharing one name are invisible to the glob and fatal to the re-export, which is
how `pencil` — a power series in one module, a matrix in another — went undetected.

**Neither that check nor the build finds a duplicate *name*.**  Two import-independent modules
may each declare the same one: each compiles green, because neither sees the other, and the root
re-export imports both and silently keeps whichever elaborates last.  A second instance turned up
this way — `norm_mul_ofReal_le`, declared with the identical statement in both `Stability` and
`XiTransform` — and it was harmless only because the two statements agreed; had they drifted, every
proof downstream would have been reading a lemma its author never wrote.  Scan for it directly, by
collecting the declared names per module and reporting any name declared twice.  The fix is not
always an import: here `XiTransform`'s copy is used only inside its own file, so it became
`private`, while `Embedding` — which imports `Stability` and not `XiTransform` — goes on using the
public one.

## Coverage

The paper carries **38 labeled results and 2 conjectures**.  **All 38 have Lean coverage.**
The conjectures are open in the paper and are not formalized.

Coverage is not the same as unconditionality, so what is still carried as a hypothesis is
listed here in one place.  **Quoted from elsewhere, and not this paper's debt:** the **Edrei
direction** of the Aissen--Schoenberg--Whitney--Edrei classification, which gates
`thm:Hausdorff-Toeplitz` (2)⇒(1), `prop:app-Pade` membership and `thm:mobius-rigidity` (1)⇒(4)
(`InfiniteSymbol`, `PolyaFrequency`); **the Littlewood--Richardson input is no longer among them** — see below.  **Littlewood--Richardson positivity is discharged**, at an arbitrary coefficient sequence and
not only on the classes the paper applies it to.  `TriangularCriterion.skewNonnegOfStraight_of_isCoeffSeq`
proves the implication `HausdorffToeplitz.SkewNonnegOfStraight` states — nonnegativity of every
straight test forces it for every *skew* one — so `isTN_iff_forall_jacobiTrudi_nonneg'` is
`thm:Hausdorff-Toeplitz` (2)⟺(3) unconditionally, and `TriangularCriterion.quasiInitialCriterion`
discharges the other face, `FiniteDepth.QuasiInitialCriterion`, giving
`minorsNonneg_toeplitzLower_iff'` for `prop:app-finite-depth`.  The route is not
Littlewood--Richardson and needs none of its combinatorics: it is `Pinkus2010TotallyPositive`
Thm. 2.8, the triangular criterion, whose proof is elementary and whose engine is the three-term
minor identity `Fekete` already carried.  What was proved at the two Pieri inner shapes in
`ColumnPieri` and `RowPieri` is subsumed, and those modules stay as the record of the Pieri route
and of what a deformation argument can and cannot reach.  Skew Jacobi--Trudi itself is no longer
quoted at all:
`SuperHook.skewJacobiTrudi_homog_eq_skewSchur` proves `lem:app-skew-Schur`'s identification
`det[d̂_{λ_i-ν_j-i+j}] = s_{λ/ν}(ρ_μ)` at **every** skew shape, over
`Shields.skewJacobiTrudi`; the Delvaux--Duits absolute continuity, one of the two unproved clauses
of `cor:atomic-compactification` (`Terminal`) -- **the closed forms of the multiplicities
`δ_0(n,k)`, `δ_1(n,k)` are no longer among them**, `EndpointMultiplicity` and `EndpointDual`
proving that `eq:delta0` and `eq:delta1` *are* the endpoint multiplicities of `P_{n,k}`; and
`thm:riesz` on the nonrational part of `eq:Tk-mu` (`FunctorLimit`).

**All eight of this paper's own debts are now discharged**, each by a theorem rather than by a
narrowing of the statement.  Seven are below; the eighth, which stood longest and was sharpened
twice before it fell, has its own table after them:

| what | where | how |
|---|---|---|
| the cleared-quotient identity | `ClearedQuotient` | `pencilQuotient_eq_normP'` holds over **any** commutative ring at **any** `p`.  The cancellation consumes only regularity of `p`, and `X` is regular in `R[X]` whatever `R` is, so the identity holds over `R[X]` at `p = X` and `Polynomial.eval p` carries it down — `pencilQuotient` commuting with the hom by `RingHom.map_det`, and `normP` because `redB_eq_sum` replaces the pencil inverse by a finite sum |
| `prop:app-hook4`'s measure input | `HausdorffMoments` | `hausdorff3R_of_measure` proves all eleven conditions for the moments of any probability measure on `[0,1]`, each as one instance of `moment_comb_nonneg` — a cubic nonnegative on `[0,1]` integrates to a nonnegative combination of `1, m₁, m₂, m₃`.  Integrability is derived.  `Hook4` runs over `ℚ` for exact enumeration, so `hausdorff3_of_measure` casts back |
| `W₁` against the transport cost | `Kantorovich` | `W1_le_transportCost` and `W1_le_infTransportCost`: the dual supremum is at most every coupling's cost, hence at most the Monge--Kantorovich infimum, with the product measure witnessing a coupling exists.  This is the direction the paper needs — `Stability` bounds germ differences *above* by `W1`, so `W1 ≤ W₁` strengthens every such bound.  Mathlib has no Wasserstein distance, no coupling API and no duality theorem at revision `8e45b054` or in any open PR, searched by statement shape as well as by name |
| `prop:no-Markov`'s initial value | `TerminalAnchor` | `staircaseMinor_terminal_anchor_of_spec` proves `𝒟_{b,R}(p) = K_{A,C}p^b` of `eq:terminal-resultant` from the generating-function identity `eq:fAC` alone, in three steps: `candMinor_eq_pow_mul_det` extracts `p^b`, `toeplitzMinor_rank_shift` slides the window from the numerator degree out to `R` at the cost of `B_*^{R-a}`, and `toeplitzMinor_ratio_eq_resultant` evaluates it at `a` as `∏_{i,j}(αᵢ+βⱼ)` by induction on `a` through the companion pencil of the recurrence.  `toeplitzMinor_terminal_anchor` carries it to size `R` and shift `b` on the *pencil's* coefficients, which is the form the collapse needs, and the `*_of_spec` theorems restate `Terminal`'s collapses and both `prop:no-Markov` witnesses without `hinit` |
| `thm:spectral-image` (1)⇒(3), coefficient side | `SymbolCoefficients` | `isGenFun_seSeqInf`: the analytic symbol `seSymbol` **is** the generating function of the combinatorial coefficients `seSeqInf`, absolutely convergent, on the disk `(1+γ+Σα+Σβ)‖u‖ < 1/2`.  Two halves, and neither needs a Cauchy integral.  The finite one has no limit in it: `IsGenFun.mul` is the Cauchy product formula, `isGenFun_convSeqList` folds it over the atom list, and `seSeqTrunc` *is* that fold, so `isGenFun_seSeqTrunc` is the finite product expansion.  The limit one is Tannery's theorem against `seSeqTrunc_le_pow`'s geometric bound — which reads the two total masses and so does not move with the truncation — paired with `tendsto_seSymbolTrunc`, the partial products converging because both infinite products are already `HasProd` and the denominator's limit is a nonzero exponential |
| `thm:transfer` oscillation | `SuperAlphabet`, `SuperHook`, `SkewHook` | `oscillatoryCriterion_transferBlock_of_hook` proves the Gantmacher–Krein criterion on every strict rank-`k` stratum of a **rational** symbol with `k < R`, `R = max(a,b)` — the paper's own hypothesis wherever the terminal analysis runs, so nothing is narrowed.  Two steps, neither quoted.  `SkewHook` identifies the deleted minor as a skew test against a single **column** and proves Pieri there, reducing `hhook` to the `k+2` staircases `((k+1)^j, k^{s-j})`, `j ≤ k+1`; `SuperHook` then proves all `k+2` of them from the **hook law** `𝒮_λ > 0 ⟺ λ_{b+1} ≤ a`, which the shared library proves supersymmetrically (`Shields.skewJacobiTrudi`, over Lindström–Gessel–Viennot) and `SuperAlphabet` transports to *this* symbol.  That transport is the one thing that had to be built: `completeHom_eq_homSeq` and `elemHom_eq_elemSeq` say the one-row and one-column Schur polynomials are the coefficients of `∏(1-β_j z)⁻¹` and `∏(1+α_i z)`, each by peeling the largest letter off a path fiber rather than off a tableau, and `edreiSeq_eq_superHom` folds the two into the rational symbol.  So the hook law needs no collapse onto a dominating shape, and the stratum the rectangle route missed — `k = a < b` at sizes `s > b`, where `Δ_{s,k+1}` vanishes — is inside `k < R`, with the complementary sizes `s ≤ b` covered too.  `oscillatoryCriterion_transferBlock_superSeq` discharges total nonnegativity as well, leaving only the window's own nonsingularity, which is what a strict stratum *is*.  `ShapeMonotone`'s `oscillatoryCriterion_transferBlock_of_toeplitzMinor` stays as the **general-`d`** form: it asks only `Δ_{s,k+1} > 0` and knows nothing about parameters, so neither theorem subsumes the other |
| `cor:atomic-compactification`, existence | `AtomicExistence` | `exists_clusterPt_of_carried_Icc`: probability measures carried by `[0,1]` form a compact set (Mathlib's Prokhorov theorem at `K_n = [0,1]`, `u_n = 0`), so any family of them has a cluster point carried by `[0,1]`.  The corollary is named for this compactness.  It gives existence and never identification |

**The eighth**, which the two Pieri shapes reached only in part, is closed outright by the
triangular criterion.  Its row is kept at length because it is also the record of what the
deformation route reaches and where it stops:

| what | where | how |
|---|---|---|
| `prop:app-finite-depth`, converse | `FiniteDepth`, `TriangularCriterion`, `ColumnPieri`, `RowPieri` | **proved, the cited theorem discharged.**  `TriangularCriterion.quasiInitialCriterion` proves `QuasiInitialCriterion` for every normalized sequence and every window, so `minorsNonneg_toeplitzLower_iff'` is the converse unconditionally.  What follows is the record of the reduction and of the Pieri route it replaces.  `minorsNonneg_toeplitzLower_of_initialMinors` derives the converse from `QuasiInitialCriterion` alone -- Fallat--Johnson Lem. 3.3.4, that an invertible lower-triangular matrix is totally nonnegative as soon as its quasi-initial minors are, which is what the paper's own proof cites.  The rest of that proof is index bookkeeping the tree already had: a quasi-initial minor on a row set is the straight test of the partition that row set names (`det_initialMinor_eq_jacobiTrudi`), and a straight test's Jacobi--Trudi row set *is* that row set, so the window means the same on both sides.  Specialized to a Toeplitz matrix it delivers the same implication as `HausdorffToeplitz.SkewNonnegOfStraight` -- a quasi-initial minor is a straight test and a general minor a skew one -- so the two citations are two routes to one implication and either would close this row; the criterion is the more general statement, holding for lower-triangular matrices that are not Toeplitz.  **The Pieri route, kept as the record of what a deformation argument reaches.**  `ColumnPieri.skewJacobiTrudi_colShape_nonneg_of_straight` proves it outright when the inner shape is a single **column** and `RowPieri.skewJacobiTrudi_rowShape_nonneg_of_straight` when it is a single **row**, in both cases from the straight tests alone and with no hypothesis on the rows -- exactly the two shapes whose Littlewood--Richardson coefficients are all `0` or `1`, so the skew test is a *sum* of straight tests.  The two routes are not the same argument.  At a column the coefficients are the vertical-strip indicators and `SkewHook`'s Pieri identity supplies them directly, an empty row being trimmed rather than excluded (`skewJacobiTrudi_colShape_castSucc`).  At a row they are the horizontal-strip indicators, and the deformation `d ↦ d·(1-wt)^{-1}` supplies them by being read twice: `jacobiTrudi_geomConv_eq_sum` clears every column but the first with the bidiagonal `bidiagInv` and expands that one, giving `𝒮_λ(D) = Σ_c w^c·𝒮_{λ/(c)}(d)`; `jacobiTrudi_geomConv_eq_sum_selections` is Cauchy--Binet over the inner index window, giving `Σ_f G_f·𝒮_{μ_f}(d)` with every `𝒮_{μ_f}` a *straight* test; and `geomMinor_det_eq_zero_or_pow` says each `G_f` is a single power of `w` or zero.  Reading the coefficient of `X^c` off both over `ℝ[X]` is the theorem.  The interlacing condition that decides `G_f` **is** the horizontal-strip condition, and no step has to say so, which is what keeps the coefficients out of the argument.  What the Pieri route leaves is every inner shape that is neither a single row nor a single column — closed instead by `TriangularCriterion`, whose route needs no coefficients at all — and the bound on the Pieri route is the identity rather than the argument: there the coefficients exceed 1, so no Pieri rule reaches them -- `scripts/check_super_hook.py` §6 and `scripts/check_row_pieri.py` §(v) both exhibit `s_{(3,2,1)/(2,1)}` carrying coefficient 2 at `κ = (2,1)`, over a generic coefficient sequence.  And the two shapes are the whole of the reachable ground rather than a convenient pair: `check_row_pieri.py` §(vii) counts the Littlewood--Richardson coefficients a second time, straight from the rule and independently of any determinant, agrees with the determinant expansion on 1,232 of them, finds them all `0` or `1` at every single-row and single-column inner shape, and finds some coefficient at least 2 at every inner shape to size 6 with two or more rows *and* two or more columns.  Two further limits are now measured rather than presumed, in `scripts/check_lr_deformation_limit.py`: a deformation in several parameters expands with Schur coefficients whose monomial coefficients are Kostka numbers, so matching a monomial returns the target skew test plus corrections from every dominating shape; and those corrections cannot be removed by evaluating, since `2s_{(2)} - s_{(1,1)}` is positive on the whole open quadrant with a negative coefficient.  The mixed deformation `d ↦ d·(1+wt)/(1-vt)` is supported on hooks and does not help either — its hook coefficients are binomials, `w²v + wv²` at `(2,1)` — so monomial matching, which is what the mechanism runs on, is available exactly at the two shapes already proved.  Mathlib at revision `8e45b054` carries none of the four primitives either route needs -- no Littlewood--Richardson coefficients, no Robinson--Schensted--Knuth, no jeu de taquin, no Neville elimination or bidiagonal factorization of a totally nonnegative matrix -- and no open pull request supplies one, searched by statement shape and by title against a control query |

Nothing else stands open: `thm:power-sums`' root localization, `thm:spectral-image` (2)⇒(3) at
both finite and countable parameter families, `thm:riesz`'s two potential-theoretic inputs, and
`cor:topological-embedding` (2) on the full class are all proved rather than assumed.

Three bins, never blurred: **proved** is unconditional; **conditional** carries its missing
input as a hypothesis in the *type* of the theorem, never as an axiom or a `sorry`;
**missing** has no Lean statement.

### Section 2 — results quoted from the companion classification paper

These four are quoted, not proved, by this paper.  A formalization of this paper does not
owe them; they are listed so the denominator stays honest.

| Result | Lean | Status |
| --- | --- | --- |
| `thm:mobius-rigidity` | `MobiusRigidity`, `MobiusPositivity` | (4)⇒(1) and (4)⇒(3) proved: the Möbius family has `d₂² − d₁d₃ = 0` identically (`mobius_hook_eq_zero`, footprint `[propext]` alone) and its mixed staircases vanish at every `n ≥ 2`.  (3)⇒(1) proved at every `n` over an infinite integral domain (`hankel_eq_zero_of_det_mixedStaircase_eq_zero`), via `coeff_mixedStaircasePoly_top`: the mixed staircase polynomial's leading coefficient is the Hankel `d_n² − d_{n−1}d_{n+1}` at every `n`, not just at 2, 3, 4.  (2) **closed at every rank** (`MobiusPositivity.coeff_eq_zero_of_det_mixedStaircase_eq_zero'`): it asks only for *some* `q > 0`, and one root of a nonzero polynomial carries no information on its own — but every coefficient of the `q`-expansion of `det(T_{n,2} + qS_n²)` is nonnegative for a totally nonnegative symbol (`coeff_mixedStaircasePoly_nonneg`, each coefficient a sum of minors of `T_{n,2}` by the generalized Laplace expansion along the `k` unit rows, `Shields.det_of_unitRows`), and a polynomial with nonnegative coefficients vanishing at a positive point is identically zero.  In particular `det T_{n,2} = 0`.  (1)⇒(4) needs the Schoenberg–Edrei classification and is not claimed |
| `thm:riesz` | `Potential`, `PotentialTheory`, `RieszMeasure`, `WeakLimit`, `RankKPowerSums`, `TruncationTransfer`, `SecondDifference` | **both potential-theoretic inputs discharged** for the objects the theorem applies them to: `PotentialTheory.missing_of_tendsto_powerSum` builds the whole `Potential.Missing` bundle from convergence of the normalized power sums.  `l1_loc` holds because monicity makes each approximant *equal* to the logarithmic potential of its empirical zero measure, so the `L¹` continuity of the kernel carries it; `laplacian` needs no distributional Laplacian at all, the zeros lying in `[0,1]` making the weak convergence Hausdorff moment convergence.  `Missing` stays in the statement as the record of what the potential-theoretic route rests on, with `missing_nonvacuous` the witness that it is not vacuous.  `RieszMeasure.riesz_delta_empirical` then says what the **Riesz measure** of an approximant actually is, which discharging `laplacian` by discarding its antecedent never had to: summing `Shields.riesz_delta` over the root family gives `m⁻¹ ∑_j ∫ log‖z-ρ_j‖ Δφ → 2π ∫ φ dμ`, i.e. `μ = (2π)^{-1}Δ𝒰` for the approximants, as an area integral over the region where the kernel is regular.  No distributions: Green's identity on an annulus via the polar Laplacian, Mathlib's divergence theorem being stated on a box.  The rank-`k > 1` input the theorem still rests on is **reduced, not closed**: `RankKPowerSums` takes the law \(p_\ell(n,k)=n\,m_\ell^{(k)}+\gamma_\ell^{(k)}+O(\theta^n)\) as a hypothesis and derives \eqref{eq:weak-exterior} from it, and two modules weaken what has to be supplied.  `TruncationTransfer` exchanges the limits of a uniformly approximated power sum, the direction Mathlib lacks (`Filter.Tendsto.curry` is the other one).  `SecondDifference` recovers the affine law from a geometric bound on its *second* difference in \(n\), which names neither constant, the summation returning both as limits with the constant inflated by \((1-\theta)^{-2}\).  Neither hypothesis is proved, so the conditional results stay conditional.  The one unconditional piece is \(\ell=1\) at a fixed point of \eqref{eq:reflection}, where \(p_1(n,k)=(n-k)/2\) exactly -- measured over \(\mathbb{Q}\), not formalized |
| `thm:transfer` | `Transfer`, `TransferSpectrum`, `OscillationSpectrum`, `PrimitivePerron`, `SkewHook`, `ShapeMonotone`, `SuperAlphabet`, `SuperHook` | quoted by the paper, and now proved here on its own scope: `K̂` has every minor nonnegative (`minorsNonneg_transferBlock`), is nonsingular (`det_transferBlock_ne_zero`), and **satisfies the Gantmacher–Krein criterion** on every strict rank-`k` stratum of a rational symbol with `k < R` (`oscillatoryCriterion_transferBlock_of_hook`).  `OscillatoryCriterion` records the three hypotheses and `oscillatoryCriterion_transferBlock_of_minors` proves two, reducing the third to positivity of the deleted-row/deleted-column minors of `W` at adjacent index pairs — the skew-hook estimate.  `SkewHook` takes that estimate apart: the minor deleting row `v` and column `k+u` from the transposed window *is* the skew test of the staircase `((k+1)^{k+u}, k^{s-k-u})` against the single column `(1^v)` (`det_submatrix_symbolWindow_succAbove`), and **Pieri against a single column is proved there** (`skewJacobiTrudi_colShape_eq_sum`) — one polynomial, the straight test of `lam` for `f(t)(1+wt)`, expanded once by row and once by column multilinearity, the column expansion collapsing because a shifted column set that is not an initial segment repeats a column.  So `hhook` follows from positivity of the `k+2` staircases `((k+1)^j, k^{s-j})`, `j ≤ k+1`, with the witness for a pair constructed explicitly; adjacency is what bounds `k+u-v` by `k+1` and is load-bearing.  `ShapeMonotone` collapses the family onto its largest member: `jacobiTrudi_mul_coeff_one` is Pieri for multiplication by `d_1` — `𝒮_λ d_1 = Σ_a 𝒮_{λ+□_a}` for a shape with an empty last row, itself the single-column identity at a column of height `q` — so one positive term forces `𝒮_λ > 0`, and iterating gives `shapeMonotone_of_isTN`.  `SuperHook` then decides the survivor by the **hook law** `𝒮_λ > 0 ⟺ λ_{b+1} ≤ a`: the supersymmetric skew Jacobi–Trudi identity is `Shields.skewJacobiTrudi`, and `SuperAlphabet` transports it to this symbol by identifying the one-row and one-column Schur polynomials with the coefficients of `∏(1-β_j z)⁻¹` and `∏(1+α_i z)`.  `OscillationSpectrum` and `PrimitivePerron` close the **spectral** half.  `TransferSpectrum` had it against a hypothesis called compound positivity — every surviving `∧^r K̂` entrywise positive — and that hypothesis is **refuted**: `not_forall_compoundPos_of_oscillatoryCriterion` exhibits a `3 × 3` Jacobi matrix (`oscWitness = L Lᵀ` for the bidiagonal root factor at `x = 1`) that satisfies the criterion and has a zero entry, so `∧^1` of it already fails to be positive, and the criterion constrains only the three central diagonals.  The witness is not degenerate: its square is totally positive (`minorsPos_oscWitness_sq`), so it is honestly oscillatory, and its own spectrum is real — what fails is the hypothesis, not the conclusion.  The true hypothesis is **oscillation**, `IsOscillatory A : ∃ p ≥ 1, A^p totally positive`, which is what the Gantmacher–Krein criterion is a criterion *for*, and `exists_charpoly_eq_prod_of_isOscillatory` proves the splitting from it: `compound_pow` makes `∧^r(A^p) = (∧^r A)^p`, so every compound is **primitive** rather than positive, and `PrimitivePerron` carries the four Perron facts the argument needs across that gap — a primitive matrix has a strictly positive eigenvector (`exists_pos_eigenvector_of_pow_pos`, the telescoping sum `Σ_{k<p} ρ^{-k} M^k w`), its eigenvalue dominates in modulus (`norm_le_of_pow_pos`), it is the only eigenvalue of that modulus (`eq_of_norm_eq_of_pow_pos`, through the complex alignment lemma `exists_smul_norm_of_eigenvector` and `eigenvalue_eq_of_pos_eigenvectors`), and it is one of the `r`-fold products.  `exists_charpoly_eq_prod_transferBlock_of_isOscillatory` is the transfer-block form.  `criterion ⟹ oscillatory` is **proved** here, not quoted.  `quasiPrincipalPos_of_oscillatoryCriterion` is Gantmacher--Krein Thm. 10's Step A: general Sylvester for bordered minors (`SylvesterIdentity.det_borderedMinorMatrix`, a corollary of `Matrix.det_fromBlocks₁₁` through the Schur complement) gives Fischer's inequality (`FischerInequality.det_le_loBlock_mul_hiBlock`, which is GK Sec. 6 Thm. 7) and hence positivity of every contiguous principal minor of a nonsingular totally nonnegative matrix (`det_contig_pos`), and that with the rank lemmas of `RankTotNonneg` (`det_eq_zero_of_row_dep`, `det_eq_zero_of_corner`, `Pinkus2010TotallyPositive` Prop. 1.16--1.17) forces every quasi-principal minor positive at **general** order -- the contradiction being that with `α = max(I_0, J_0)` the separation clause pushes both index systems past `α + q + 1`, so the contiguous principal minor `A(α..α+q+1)` sits inside both ranges.  `isOscillatory_of_oscillatoryCriterion` is Step B, the chain construction over that positivity, and `CriterionSpectrum` composes the pair with each of the four routes to the criterion, so oscillation is a hypothesis at none of them.  Alongside it there is also an **independent sufficient route** to oscillation, needing no classical input: `ChainPos A p`, that any two selections of the same size are joined by `p` steps each of which is an index pair with a positive minor.  `chainPos_iff_minorsPos_pow` proves the chain criterion **equivalent** to total positivity of `A^p` for a totally nonnegative `A`, so it is a restatement of oscillation in the positivity pattern of the minors of `A` rather than a strengthening: `det_submatrix_pow_pos_of_chain` turns a chain into positivity of the corresponding minor of `A^p` — Cauchy–Binet across `A^p = A · A^{p-1}` picks out the term along the chain while `minorsNonneg_pow` makes every other term nonnegative — and `isOscillatory_of_chainPos` is the conclusion; conversely `exists_chain_of_det_pow_pos` extracts a chain from a positive minor of `A^p`, a positive sum of products along chains having a positive summand whose factors are then each positive.  `NearDiagPos A`, that every minor whose selections differ by at most one in each position is positive, supplies the chains explicitly (`chainPos_of_nearDiagPos`): each index walks one place toward its target (`chainStep`), the intermediate selections stay strictly increasing, and the walk lands in at most `n` steps because two indices of `Fin n` differ by less than `n`.  `exists_charpoly_eq_prod_of_nearDiagPos` is the whole route to the split characteristic polynomial.  **`NearDiagPos` is sufficient and not necessary**, and the criterion does not imply it: `not_forall_nearDiagPos_of_oscillatoryCriterion` exhibits `chainWitness = !![2,1,1;1,1,1;0,1,2]`, which satisfies the criterion and is oscillatory (`chainWitness ^ 2` is totally positive) while its minor on rows `{0,1}` against columns `{1,2}` vanishes — that pair being near-diagonal with both of its own diagonal entries positive, so the same witness refutes the reading of the classical positivity criterion that would have given `NearDiagPos` for free.  It does hold at `oscWitness`, on all 17 of that matrix's index pairs (`nearDiagPos_oscWitness`), the two pairs it does not ask about being exactly the two zero entries — but **not** at `K̂` itself: `scripts/check_oscillation_spectrum.py` §(xi) measures the transfer block on two strict strata with `k < R` and finds it totally nonnegative, not totally positive, failing the near-diagonal criterion, and oscillatory with a small minimal power.  So the near-diagonal walk is not the route for `K̂`; what is, is a chain adapted to its own zero pattern, and `chainPos_iff_minorsPos_pow` says such a chain is exactly what oscillation is.  Note nothing downstream consumes oscillation anyway: `charpoly_roots_pos` and `logistic_mem_Ioo_of_charpoly_root` get the paper's conclusion from total nonnegativity and nonsingularity alone |
| `cor:atomic-compactification` | `Terminal` | the **arithmetic of the weights** proved: `theta0`, `theta1` as \eqref{eq:atomic-measure} writes them piecewise, their density `tendsto_theta_zero`/`tendsto_theta_one`, at most one endpoint atom, and `omega_pos` — `ω_k > 0`, which is where the hypothesis `k < R` is load-bearing — with `omega_eq_one_of_balanced` the `a = b` case `prop:no-Markov` uses.  **The count is proved too**, so the density theorems are about the multiplicity and not merely about a sum of ceilings: `EndpointMultiplicity.rootMultiplicity_zero_candPoly` gives `ord_{p=0}𝒟_{n,k} = k + δ₀(n,k)` on `b ≤ a`, `k ≤ a`, `EndpointDual.rootMultiplicity_one_candPoly` gives `ord_{p=1}𝒟_{n,k} = δ₁(n,k)` on `a ≤ b`, `k ≤ b`, and `delta0_cast_eq_sum` identifies the sum of ceilings the density theorems run on with `Packing.delta0` — `eq:delta0` itself — so `tendsto_normPoly_rootMultiplicity_density` and its `θ₁` mirror run from the multiplicity straight to the weight.  The two clauses that were **not** proved have both moved.  Existence is `AtomicExistence`, by Prokhorov at the constant compact `[0,1]`.  The residual clause is **split, and one half is unconditional**: `EndpointNoCollapse.le_measure_singleton_of_tendsto` is portmanteau at a singleton, so `μ{0} ≥ limsup_n μ_n{0}` with no hypothesis at all and \eqref{eq:atomic-measure}'s weights are lower bounds for the limit's endpoint atoms, with `measure_Ioo_le_of_tendsto_atoms` bounding the residual's mass by `ω_k` on the same footing.  The reverse inequality is what carries the content, and it is **not** absolute continuity: `NoCollapseAt` asks only that the approximants' mass on a punctured neighborhood be uniformly small, which says nothing about the limit's regularity anywhere except at the one point, and `measure_Ioo_eq_of_noCollapse` and `exists_residual_probabilityMeasure` carry it the rest of the way to `μ^cont` as a probability measure on the open interval.  The criterion is sharp — `not_noCollapseAt_uniform_shrinking` is the family that fails it, and it is exactly the family whose weak limit is `δ₀` with no atom at any index — and it is supplied by a bounded `s`-th negative moment at **any** `s > 0` (`noCollapseAt_zero_of_lintegral_rpow_le`).  The exponent is not slack: `check_endpoint_no_collapse.py` measures the `s = 1` moment's envelope growing on all five strata, so the first hypothesis one would reach for is false here, while the shell mass falls like `δ^s` with `s` measured at `0.24`–`0.54`.  So what remains quoted is the moment bound at one `s < 1`, not Delvaux–Duits.  The odd-`k` hypothesis does not enter |

### Section 3 — the scalar spectral image

| Result | Lean | Status |
| --- | --- | --- |
| `lem:reversed` | `ReversedPolynomial` | proved |
| `thm:power-sums` | `ReversedPolynomial.exact_power_sums`, `.exists_tendsto_empirical_of_reversed`, `SturmPencil` | the exact power sums proved.  **Real-rootedness is no longer quoted in method**: `SturmPencil` derives it from `eq:app-T-system`, which at size `n` and shift `1` reads `𝒟_{n,1}² = 𝒟_{n,0}·𝒟_{n,2} + 𝒟_{n-1,1}·𝒟_{n+1,1}`, so at a zero of `𝒟_{n,1}` the two size-neighbors multiply to `-𝒟_{n,0}·𝒟_{n,2}` — exactly the interior sign relation `Shields.IsSturmFamily` asks for.  `candMinor_shift_zero` makes `𝒟_{n,0} = 1` with no hypothesis (the matrix is triangular with `c₀ = 1`), and `candMinor_shift_two_pos` makes `𝒟_{n,2}(p) > 0` on `(0,1)` from total nonnegativity plus rank-two survival, since `𝒟_{n,2}(p) = pⁿ·det(T_{n,2} + qS_n²)` at `q = (1-p)/p` and every coefficient of that polynomial is nonnegative (`MobiusPositivity.coeff_mixedStaircasePoly_nonneg`).  `card_roots_of_candMinor` then gives `m` roots, `exists_sturmRoots_of_candMinor` that they are simple and interior, and `exists_strict_interlacing_of_candMinor` the interlacing, which no route through Brändén–Leite supplies.  Notably **no three-term recurrence** is used, which is what makes this consistent with `prop:Jacobi-no-go`.  All three of the once-named hypotheses are now discharged: `candMinor_one_eq_normQPoly` is the `eq:Qn` bridge at a *real* spectral parameter (walked through `candMinor_one`, `pencilCoeff_eq_mul` and `redB_eq_sum`, so no polynomial identity has to be specialized), and `eval_zero_normQPoly`, `eval_one_normQPoly` are the two endpoint signs, the second by `candMinor_one_one` — at `p = 1` the deformed coefficients are the symbol's own, so `ᴰ_{n,1}(1) = Δ_{n,1}`.  `PowerSumsUnconditional.exists_tendsto_empirical_of_symbol` closes the loop: it *constructs* the root vector and the `eq:Rn` factorization from the Sturm data and derives `hroot`, so `exists_tendsto_empirical_of_reversed`'s root hypothesis is no longer assumed anywhere.  The remaining hypotheses are all minor positivity of the symbol — `IsTN`, `d_n > 0`, `Δ_{n,1} > 0`, `Δ_{n,2} > 0` — and `d_n > 0` cannot be dropped: at `f(t) = 1 - t` every `Δ_{n,1}` is positive while `d₂ = 0`, and `Q₁` acquires a zero at the endpoint |
| `thm:reconstruction` | `XiTransform.reconstruct_symbol`, `XiAnalytic` | proved.  `XiTransform` proves it as an identity of *formal* power series in the moment sequence, over any commutative `ℚ`-algebra and at an arbitrary sequence, which is the strongest form of the algebra; `XiAnalytic` supplies the layer the paper states it on.  For a probability measure carried by `[0,1]`, `hasSum_momentMeas_momExp` and `hasSum_momentMeas_logExp` prove that the moment transform `∫dμ(p)/(1-wp)` and the exponent `-∫log(1-wp)dμ(p)` of `eq:Xi-mu` *are* the sums of `mser` and `lser` at that measure's own moments, on the whole disk `‖w‖ < 1`, each by one application of dominated convergence for series against the bound `‖w‖^ℓ` a probability measure integrates to `(1-‖w‖)⁻¹`.  `isGenFun_coeff_lser` and `isGenFun_coeff_mser` state that in `SymbolCoefficients`' `IsGenFun` form, so the formal series and the analytic functions are one object; `mul_dlogExp_eq_momExp_sub_one` is `w·L'(w) = M(w) - 1`, the engine of the theorem, read off the two series rather than off the formal identity; and `XiFun_eq_paper` records that `XiFun` is `eq:Xi-mu` itself rather than a rearrangement.  The kernels are `Stability`'s, which needed them only on `‖w‖ ≤ 1/6` where its Lipschitz constants are sharp.  **And the transform is injective**: `eq_of_XiFun_eventuallyEq` proves that two probability measures on `[0,1]` whose `Ξ` agree near the origin are equal, `XiFun_eventuallyEq_iff` both directions.  Two steps.  `hasFPowerSeriesAt_logExp` makes the exponent analytic at `0` with the coefficients of `lser` as its Taylor coefficients — half the disk suffices, `HasFPowerSeriesAt` asking only for *some* positive radius, so the bound `m_ℓ ≤ 1` at `r = 1/2` is the whole radius estimate — and Mathlib's uniqueness of a one-dimensional expansion then pins the moments, which `WeakLimit.eq_of_forall_moment_eq` turns into equality of measures.  Getting from `Ξ` to the exponent is `logExp_eventuallyEq_of_XiFun_eventuallyEq`: `exp` is injective only modulo `2πi`, and what excludes the branch is that `L_ν` is continuous at the origin and vanishes there, so both exponents sit inside a ball of radius `1` and differ by less than `2 < 2π`.  This is the measure-side half of `eq:rigidity-equivalence`; the symbol-side half is `XiTransform.rescale_eq_rescale_of_xi_eq` |
| `cor:variance-defect` | `XiTransform.variance_defect_field` | proved |
| `cor:all-arrays-recovered` | `CountLaw.symbolSeries_rigid`, `toeplitzMinor_dilate`, `RigidityInfinite.seSymbol_rigid` | **the rigidity half proved, finite and countable** — the parameters themselves; the downstream readings (`Q_n`, the zero multisets, the limiting exterior measures) are the finite-case machinery this corollary chains onto.  The finite proof reads the parameters off the roots of `alphaPoly`, `betaPoly` and needs `e^{γz}` times a nonzero polynomial to be a polynomial only at `γ = 0`.  At countably many parameters those polynomials become entire functions, and the route taken instead needs no Hadamard factorization: the parameters are already an object, the measure `τ_μ = γδ_0 + Σ_i α_i δ_{α_i} + Σ_j β_j δ_{-β_j}` of `eq:tau-Edrei`, and for a normalized family it is a probability measure carried by the compact `[-1,1]`.  Three facts already in the tree then close it: `SymbolLogDerivative.logDeriv_seSymbol` (`f'/f = K_{τ_μ}(-u)`), `ParamWeakLimit.hasSum_kernelMeasure` (the Taylor coefficients of `K_τ` are the moments of `τ`), and `Shields.eq_of_forall_integral_pow_eq` (Hausdorff determinacy on a compact interval).  Equal symbols near the origin give equal logarithmic derivatives, hence equal kernels, hence equal moments, hence `τ_μ = τ_{μ'}` — and the parameters come off the atoms rather than off zeros of an entire function: `γ` is the mass at `0` (`tauEdrei_singleton_zero`), a numerator parameter `t > 0` carries mass `t` times its multiplicity (`tauEdrei_singleton_pos`), a denominator parameter sits at `-t` (`tauEdrei_singleton_neg`), and the two half-line masses are `Σα` and `Σβ`.  `paramMult` is the multiplicity, which is what `Multiset.map` compares in the finite statement.  Rigidity stays projective: the normalization `γ + Σα + Σβ = 1` is a hypothesis throughout, exactly as the corollary normalizes by `d_1` first |
| `cor:count-law` | `CountLaw.pgf_countLaw`, `CountLawInfinite` | proved for finite symbols, **and its analytic half proved at countably many parameters**: `hasSum_seSeq` computes `∑_n d_n = e^γ ∏(1+α_i) ∏(1-β_j)^{-1}`, the paper's `D(1)`, from a summation calculus for the convolution (`hasSum_convCoeff`, `hasSum_convSeqList`) rather than by positing it, and `summable_seSeqInf` carries it to the limit symbol: `1+x ≤ e^x` and `(1-y)^{-1} ≤ e^{y/(1-b)}` bound every truncation's total by `e^γ·e^{Σα}·e^{Σβ/(1-b)}`, free of the truncation index, and the truncations increase coefficientwise, so the partial sums inherit the bound.  `hasSum_normalized_seSeqInf_of_lt_one` is the payoff — the normalized coefficients are a probability distribution on `ℕ₀`, with the uniform `b < 1` supplied by `CountLaw.exists_bound_lt_one` rather than assumed.  What is **not** attempted is naming that law as an independent sum of a Poisson, countably many Bernoullis and countably many geometrics: that is an infinite convolution of `PMF ℕ` |
| `lem:reflection-duality` | `Reflection`, `WeakLimit` | proved |
| `prop:mixed-moments` | `MixedMoments` | proved |

### Section 4 — characterization of the image

| Result | Lean | Status |
| --- | --- | --- |
| `thm:spectral-image` | `PickImage`, `HerglotzReduction`, `SymbolCoefficients` | **all four legs proved** for finitely supported parameter measures.  (1)⇒(3), (3)⇒(2), (3)⇒(1) in `PickImage`; (2)⇒(3) in `HerglotzReduction.three_of_two_of_pick`, from clause (2) as the paper states it — `R` meromorphic on `ℂ` with simple poles at the real `λᵢ` of residue `-cᵢ`, real on the axis, Pick on the upper half-plane.  The classical input (canonical representation plus Donoghue's reflection lemma) is **not** assumed and not used: `Shields.eq_affine_of_neg_le_im_mul_im` needs only that `Im E · Im z` be bounded below, and a real pole contributes at most `cᵢ` to that defect.  The **analytic** input is no longer what confines this to finitely many parameters: `Shields.eq_affine_add_regularizedParts_of_pick` proves the representation at an infinite pole family too, assuming only `Σ cᵢ/λᵢ² < ∞` — the paper's own integrability condition — via the sharp identity `λ²(Im z)² ≤ ‖z‖²|λ − z|²`, which buys quadratic slack where the finite case had a constant, with the slope's sign then read off the imaginary axis (`Shields.nonneg_slope_of_pick`).  That construction gap is now closed too: `HerglotzInfinite.three_of_two_infinite` builds the measure at **countably** many poles as an honest `Measure ℝ` of the same shape as `InfiniteParamMeasure.tauEdrei`, and proves everything clause (3) asserts of it — probability, the atom mass `cᵢ/λᵢ²` at `1/λᵢ`, quantization at every nonzero atom, containment of the atoms in `[-1,1]`, and the germ identity off the poles.  The normalization is `R'(0) = 1` read through **term-by-term differentiation of the tsum** (`hasDerivAt_herglotzTsum_zero`): the bound `‖cᵢ/(λᵢ−u)²‖ ≤ 4cᵢ/λᵢ²` is uniform on `‖u‖ < δ/2`, and the series converges at the center because every regularized summand vanishes there.  Containment is not an added hypothesis — `cᵢ = nᵢ|λᵢ|` with `nᵢ ≥ 1` makes the atom mass at least `1/|λᵢ|`, so total mass one forces `|λᵢ| ≥ 1`.  `three_of_two_infinite_of_pick` states the leg on clause (2) as the paper writes it.  So the leg now holds on the full Schoenberg--Edrei class, and `ParamMeasure`'s finite support is a convenience of the finite stratum rather than a restriction on the theorem.  On the (1)⇒(3) side the coefficient identification at infinitely many parameters is `SymbolCoefficients.isGenFun_seSeqInf`: the analytic symbol is the generating function of the combinatorial coefficients, so the two descriptions of `eq:SE-symbol` the leg moves between are the same object |
| `cor:tau-duality` | `PickImage`, `Reflection`, `LowOrderObstruction` | proved |
| `thm:Hausdorff-Toeplitz` | `PolyaFrequency`, `InfiniteSymbol`, `HausdorffToeplitz`, `TriangularCriterion` | **(2)⟺(3) now unconditional** (`isTN_iff_forall_jacobiTrudi_nonneg'`), the Littlewood--Richardson input discharged by the triangular criterion.  (1)⇒(2) proved at **finitely** many parameters (`PolyaFrequency`, the Aissen–Schoenberg–Whitney half) and at **infinitely** many (`InfiniteSymbol`), where the obstruction was not total nonnegativity but convergence of the coefficient `d_k` as an infinite sum — `MinorsNonneg` being closed under entrywise limits.  (2)⇒(1) is the **Edrei** direction and is not claimed |
| `cor:topological-embedding` | `Embedding`, `Stability`, `WeakLimit`, `ParamWeakLimit`, `InfiniteParamWeakLimit` | (1)⇔(3) proved, including (3)⇒(1) in the corollary's own form, with the limit measure not presupposed.  (2) proved on the **finite-parameter** stratum (`ParamWeakLimit`), where `τ_μ` is a `ParamMeasure`: `hasSum_kernelOf` gives the moments of `τ` as the Taylor coefficients of `K_τ` on the unit disk, and `tendsto_toProbabilityMeasure_iff` turns moment convergence into weak convergence on the fixed compact `[-1,1]` — the two halves of the corollary's own one-sentence proof.  **And at infinitely many parameters too** (`InfiniteParamWeakLimit`): the general symbol's `τ_μ` is `InfiniteParamMeasure.tauEdrei`, and the corollary's argument does not care that it has countably many atoms rather than finitely many.  `tendsto_tauEdreiProb_iff_tendsto_moments` is weak convergence ⟺ moment convergence, licensed by the support bound `[-1,1]` being **uniform** — forced by the normalization `γ + Σαᵢ + Σβⱼ = 1` alone (`param_le_one`), which is the same fact the paper cites in saying the measures sit in a fixed compact.  Neither finiteness nor quantization enters |
| `cor:W1-stability` | `Stability.norm_germ_sub_germ_le_W1` | proved, at the paper's `2/25` and a sharper `1/14` |

### Section 5 — the scalar-to-exterior transform

| Result | Lean | Status |
| --- | --- | --- |
| `thm:moment-Toeplitz` | `MomentToeplitz.det_pencil_dilate` | proved |
| `prop:functor-logistic` | `MomentToeplitz` | proved determinantally |
| `cor:fugacity-reconstruction` | `MomentToeplitz` | proved |
| `thm:Hessenberg` | `Hessenberg` | proved |
| `prop:Jacobi-no-go` | `JacobiNoGo`, `Hessenberg` | proved, with `Q₁…Q₄` derived from the operator rather than transcribed |
| `cor:functor-limit` | `FunctorLimit`, `TerminalUnbalanced`, `Terminal` | proved on the three terminal strata, none of which needs a limit theorem: the **balanced** rank `k = R` (`FunctorLimit`), where `eq:balanced-collapse` makes `𝒯_{n,R}(μ_f)` independent of `n`, and both **unbalanced** strata (`TerminalUnbalanced`), where `eq:terminal-resultant` makes the terminal factorization exact so the zeros and multiplicities are read straight off it — no `δ₀(n,k)`, `δ₁(n,k)` closed forms needed.  The nonrational branch is `thm:riesz`, whose inputs `PotentialTheory` discharges, and the rational branch is `cor:atomic-compactification` |
| `thm:exterior-Xi` | `FunctorLimit` | proved at the balanced terminal rank, the branch of its domain needing no convergence theory; the logarithmic potential it uses elsewhere is `Shields.Analysis.Complex.LogPotential` via `LogKernel` |
| `prop:terminal-Xi` | `MomentToeplitz` | proved for odd `R`, by Vieta |
| `prop:no-Markov` | `AffineTransport`, `NoMarkov`, `Terminal`, `TerminalAnchor`, `NoMarkovTerminal` | proved, **in the affine strength the proposition is stated**: `AffineTransport.no_affine_transform` rules out every affine map on the Borel probability measures, with the fixed Markov kernel and the universal pushforward as the two clauses it also carries (`isAffineOnProb_bind`, `isAffineOnProb_map`).  The paper's extension to the cone of finite positive measures is `coneExtend`, additive by `coneExtend_add` and mass-preserving by `coneExtend_apply_univ`; the truncation runs in `ℝ≥0∞` densities so no signed measure enters, and `lintegral_iInf` sends the tail mass to `0`.  Its overlap hypothesis is the paper's `μ₂ ≪ μ₁`.  For the two special cases alone `NoMarkov.no_universal_kernel_or_pushforward` is sharper, asking only `¬ μ₁ ⟂ₘ μ₂`.  The balanced collapse it rests on is proved for every odd `r` by `Terminal.balanced_collapse_staircaseMinor`, and on the `eq:candD` determinant itself by `Terminal.balanced_collapse_candCoeffZ`.  Both took the initial value \(\cD_{R,R}(p)=K_{A,C}p^R\) of `eq:terminal-resultant` as a hypothesis, and `TerminalAnchor` **discharges it**: `balanced_collapse_candCoeffZ_of_spec`, `cayley_three_collapse_of_spec` and `shiftedPole_three_collapse_of_spec` state the collapse and both witnesses from `eq:fAC` alone.  `no_universal_kernel_or_pushforward` took the two *values* `T μᵢ = δ_{qᵢ}` as hypotheses, bundling the collapse with the identification of \(\mathcal T_k\) as the limit of the empirical zero measure (`thm:moment-Toeplitz`); `NoMarkovTerminal` unbundles them.  `no_markov_of_collapsed_roots` asks only that `T` send each witness to the empirical measure of a root family and derives the point mass from the family sitting at one point, and `root_eq_collapsePoint` supplies that from the collapse with `hinit` discharged by the anchor — so nothing about the *value of the transform* is assumed and the identification is what is left.  The distinctness of the two collapse points stays as a side hypothesis, which is a fact about the parameters rather than about the transform, and `NoMarkov.pStar_ne` proves it at the paper's two witnesses.  On this stratum that identification at one `n` suffices and is *weaker* than the limit statement, the collapse making the empirical measures independent of `n` |

### Appendix A — spectral-image Schur tests

| Result | Lean | Status |
| --- | --- | --- |
| `prop:app-Lagrange-coefficients` | `LagrangeInversion` | proved; all six coefficients derived, not transcribed |
| `lem:app-skew-Schur` | `SchurBridge`, `SuperSchur`, `SkewHook`, `SuperHook`, `ColumnPieri`, `RowPieri`, `TriangularCriterion` | index half proved, and the **skew-Schur identification now proved at every skew shape**: `SuperHook.skewJacobiTrudi_homog_eq_skewSchur` is `det[d̂_{λ_i-ν_j-i+j}] = s_{λ/ν}(ρ_μ)` for the appendix's alphabet, the two-alphabet identity `Shields.skewJacobiTrudi` at zero odd letters, where the branching sum collapses to the ordinary skew Schur polynomial.  The remaining direction — from the straight tests back to the skew ones — is **proved at both Pieri shapes**, from the straight tests alone and with no hypothesis on the rows: a single column in `ColumnPieri.skewJacobiTrudi_colShape_nonneg_of_straight` (`SkewHook.skewJacobiTrudi_colShape_nonneg` is the earlier form, off total nonnegativity) and a single row in `RowPieri.skewJacobiTrudi_rowShape_nonneg_of_straight`, the latter with no constraint relating the row length to the number of rows either.  Pieri supplies the coefficients as strip indicators, vertical at a column and horizontal at a row, so in both cases the skew test is a sum of straight tests.  For an inner shape that is neither, the coefficients exceed 1 and no Pieri rule reaches it — but the implication itself is **proved anyway**, at every shape and every coefficient sequence, by `TriangularCriterion.skewNonnegOfStraight_of_isCoeffSeq`: the triangular criterion of `Pinkus2010TotallyPositive` Thm. 2.8 needs no Littlewood--Richardson coefficients |
| `prop:app-finite-depth` | `FiniteDepth` | the count `2^{N-1}-1`, the rectangle count `H(H+1)/2`, the beta-set bijection and the row-set correspondence all proved — and the equivalence itself is **not** unformalized: `jacobiTrudi_nonneg_of_minorsNonneg_trunc` is the forward direction outright, the hook bound `h₁₁(λ) ≤ N-1` being exactly what puts the Jacobi--Trudi row set inside the `N × N` window (`jtRows_le_hookLen`), so the minor computing `𝒮_λ` is a minor of the truncation.  The converse is the conditional half, `minorsNonneg_toeplitzLower_of_initialMinors`, and it carries `QuasiInitialCriterion` in its type — see the standing-hypothesis row above.  `minorsNonneg_toeplitzLower_iff` now states the equivalence itself, with the forward direction supplied unconditionally by `jacobiTrudi_nonneg_of_minorsNonneg_trunc'` (the hook bound of the hook-form version is used only to put the row set inside the window, so the row-set form is the one both halves share, and `jtRows_le_hookLen` turns it back into `eq:app-finite-depth-condition`) |
| `prop:app-automatic-block` | `Hook4` | proved |
| `lem:app-Bernoulli` | `BernoulliFamily` | proved, with the sign intervals as iffs |
| `cor:app-automatic-hook4` | `Hook4` | proved |
| `prop:app-strict-rectangles` | `Fekete.jacobiTrudi_pos_of_rectangles` | the ungraded statement — every rectangle positive gives every straight-shape determinant positive — proved at every size.  The graded form here, `jacobiTrudi_pos_of_rectangles_upTo`, is **not** the paper's grading, and the two are incomparable: it bounds the rectangle's *number of rows* by `N` while quantifying over every offset, and concludes for every partition of length at most `N`, whereas the paper bounds the *sum* of the two indices by \(h_{11}(\lambda)+1\) and decides the single partition \(\lambda\).  Neither hypothesis implies the other, and neither form is derived from the other here.  Only the paper's is a finite test: bounding the sum bounds both indices, while an unbounded offset leaves infinitely many rectangles to check |
| `prop:app-T-system` | `TSystem.t_system` | proved for every `r` and `k` |
| `prop:first-boundary-levels` | `Hook4` | proved |
| `prop:app-hook4` | `Hook4.prop_app_hook4` | proved for all fifteen shapes with `h₁₁ ≤ 4` |
| `prop:app-Pade` | `Pade` | uniqueness and the root-location equivalence proved; membership in the image conditional on the classification |
| `prop:app-no-finite` | `FractionalCayley`, `CayleyHook`, `CayleyEdrei` | the `a = 11/10` counterexample and the persistence argument proved, and **the hook input is now discharged at every `M ≥ 1`** (`CayleyEdrei.exists_noninteger_all`), where `CayleyHook` had it only at `M = 1`.  `Fekete` reduces it to rectangle positivity, avoiding Jacobi–Trudi entirely, and the rectangles need the *parameters*: the bound `M` is sharp, `R_{r,k}` vanishing once `r` and `k` both exceed `M`, so no determinantal induction reaches them.  `cayleyHatOf_eq_edreiSeq` supplies them by identifying the germ at `a = M` with the rational symbol carrying `M` numerator and `M` denominator parameters, all equal to `1/(2M)` — both sides solve `(1 - c²z²)Y' = Y` at `Y(0) = 1`, which is the recursion defining `cayleyHatOf` on one side and a two-line consequence of `(1-cz)G = 1` on the other, and `eq_of_cayleyODE` says that equation has one solution.  `SuperHook`'s hook law then decides every rectangle of at most `M` rows, such a shape having `λ_{M+1} = 0 ≤ M`.  On the exclusion side the germ is now ruled out of **the shape every finite-parameter symbol has**, not merely out of rationality: such a symbol is `e^{γz}` times a rational function, and `CayleyNotExpRational.cayleySeries_not_isExpRational` excludes that shape for `cayleySeries a` at every noninteger `a` — the same object `cayleySeries_not_rational` speaks about, so the two statements are directly comparable and the second strictly contains the first (`isExpRationalSeries_of_isRationalSeries`).  The argument is the same residue count as `cayleySeries_not_rational`, and the exponential is invisible to it: transporting the ODE through `Q·D_a = e^{γz}P` gives `(1-z²)(P'Q - PQ') = (2a - γ(1-z²))·PQ`, whose extra term vanishes at the singular point `z = 1` where the multiplicity count is taken, so `a = k - m` is forced exactly as before.  What is left is the **countable** stratum, where the symbol is not `e^{γz}` times a rational function and the paper's non-meromorphy argument is the route — that needs the analytic germ, a radius of convergence for `cayleySeries` and its continuation, neither of which this development has, against `Mathlib/Analysis/Meromorphic/Order.lean` which does carry the order of a meromorphic function.  The Stieltjes inversion identifying `μ_a` is also still not attempted |

## What Mathlib does not have

Checked by statement shape against the pinned revision, and against the open pull requests.
Where a gap was closed by material from the sibling paper's tree, the module carries a
`[COPIED] from` banner naming its source.

| Needed for | Absent from Mathlib | Resolution |
| --- | --- | --- |
| `prop:app-Lagrange-coefficients` | Lagrange–Bürmann inversion | proved here, `LagrangeInversion` |
| `prop:app-T-system` | Desnanot–Jacobi | proved here; upstream PR 37716 will retire `Condensation` |
| `eq:candD` | dual Jacobi–Trudi | proved here, `DualJacobiTrudi` |
| `prop:app-strict-rectangles` | the triangular initial-minor criterion | proved here, `Fekete`.  That is the step the paper's proof consumes; the depth grading \(r+k\le h_{11}(\lambda)+1\) it is applied through is not formalized — see the row above |
| `cor:topological-embedding` | Hausdorff moment determinacy on a compact interval | copied, `WeakLimit` |
| `lem:app-skew-Schur` | Schur and skew Schur polynomials | copied, `Schur` and `SuperSchur` |
| `cor:W1-stability` | Wasserstein-1 and Kantorovich–Rubinstein duality | `W₁` defined dually, which is the only side the paper uses |
| `cor:topological-embedding` | Rouché's theorem | not needed — the inverse branch is a Banach contraction |
| `thm:spectral-image` (2)⇒(3) | the half-plane Herglotz–Nevanlinna representation, Stieltjes inversion, Donoghue's reflection lemma | **not needed** — proved here without any of them, `Shields/Analysis/Complex/EntirePick`, at a finite pole family *and* at an infinite one (`eq_affine_add_regularizedParts_of_pick`), with the countable-atom parameter measure constructed from it in `HerglotzInfinite.three_of_two_infinite` |
| `thm:Hausdorff-Toeplitz` | the Aissen–Schoenberg–Whitney–Edrei classification | the **Edrei** direction only; the Aissen–Schoenberg–Whitney direction is proved here, `PolyaFrequency` and `InfiniteSymbol` |
| `thm:riesz` | subharmonic `L¹_loc` convergence and its distributional Laplacian | **not needed** — `PotentialTheory` discharges both from power-sum convergence, neither through subharmonic function theory nor through a distributional Laplacian |

Mathlib's `Nevanlinna` files are value-distribution theory, and `Matrix.TotallyUnimodular`
is entries in `{0, ±1}` — neither is the notion needed here.

## Module map

```
EdreiRecon.lean                     root re-export; must list every module
EdreiRecon/Core.lean                coefficient sequences, Toeplitz minors, Jacobi--Trudi
EdreiRecon/Condensation.lean        Desnanot--Jacobi at full generality
EdreiRecon/TSystem.lean             the rectangle T-system, every r and k
EdreiRecon/SturmPencil.lean         real-rootedness of the rank-one pencil, from the T-system
EdreiRecon/PowerSumsUnconditional.lean  `thm:power-sums` with the root hypothesis derived
EdreiRecon/ClearedQuotient.lean     eq:Pnk's two cleared forms, over any ring
EdreiRecon/HausdorffMoments.lean    the Hausdorff conditions from a measure
EdreiRecon/Kantorovich.lean         the dual W1 against the transport cost
EdreiRecon/AtomicExistence.lean     the compactness in cor:atomic-compactification
EdreiRecon/LagrangeInversion.lean   Lagrange--Bürmann for formal power series
EdreiRecon/ReversedPolynomial.lean  the reversed-polynomial identity and exact power sums
EdreiRecon/XiTransform.lean         the exponential transform and reconstruction
EdreiRecon/XiAnalytic.lean          eq:Xi-mu analytically, against the moment series
EdreiRecon/CayleyEdrei.lean         the Cayley germ at a = M as a rational SE symbol
EdreiRecon/CayleyNotExpRational.lean  the germ is not e^{gamma z} times a rational function
EdreiRecon/CountLawInfinite.lean    the count law's D(1) at countably many parameters
EdreiRecon/RigidityInfinite.lean    SE rigidity at countably many parameters, off the atoms of τ
EdreiRecon/PrimitivePerron.lean     Perron-Frobenius for a primitive matrix
EdreiRecon/OscillationSpectrum.lean the spectrum of an oscillatory matrix, and what the criterion does not give
EdreiRecon/SylvesterIdentity.lean   general Sylvester's identity for bordered minors, out of the Schur complement
EdreiRecon/FischerInequality.lean   Fischer's inequality, and positivity of every contiguous principal minor
EdreiRecon/RankTotNonneg.lean       rank lemmas for totally nonnegative matrices: dependent rows, and the zero corner
EdreiRecon/CriterionSpectrum.lean   the real split spectrum from each of the four routes to the criterion
EdreiRecon/RankKPowerSums.lean      the rank-k power-sum law as a hypothesis, and eq:weak-exterior from it
EdreiRecon/TruncationTransfer.lean  exchanging the limits of a uniformly approximated power sum
EdreiRecon/SecondDifference.lean    the affine law recovered from a geometric bound on its second difference
EdreiRecon/TriangularCriterion.lean the triangular criterion at a Toeplitz matrix
EdreiRecon/NoMarkovTerminal.lean    prop:no-Markov with the two point masses derived
EdreiRecon/MixedMoments.lean        mixed moments and the bivariate transform
EdreiRecon/DualJacobiTrudi.lean     the two forms of the staircase minor
EdreiRecon/Reflection.lean          Edrei reflection duality
EdreiRecon/Hessenberg.lean          the Toeplitz--Hessenberg realization
EdreiRecon/JacobiNoGo.lean          the Jacobi no-go
EdreiRecon/MomentToeplitz.lean      the moment--Toeplitz pencil, logistic map, fugacity
EdreiRecon/NoMarkov.lean            no universal pushforward, no fixed Markov kernel
EdreiRecon/AffineTransport.lean     no affine transform of the scalar measure
EdreiRecon/PickImage.lean           the quantized Pick characterization
EdreiRecon/HerglotzReduction.lean   thm:spectral-image(2)=>(3), with no canonical representation
EdreiRecon/HerglotzInfinite.lean    the same leg at countably many parameters
EdreiRecon/Stability.lean           topological stability, W_1
EdreiRecon/Embedding.lean           the equivalence (1) <-> (3) of cor:topological-embedding
EdreiRecon/Embedding.lean           the topological embedding, (1) <=> (3)
EdreiRecon/CountLaw.lean            the count law and projective rigidity
EdreiRecon/MobiusRigidity.lean      the Möbius family and its mixed staircases
EdreiRecon/MobiusPositivity.lean    every mixed-staircase coefficient nonnegative, at every rank
EdreiRecon/Transfer.lean            the exterior transfer block and the pencil determinant
EdreiRecon/TransferSpectrum.lean    K-hat's spectrum through Gantmacher--Krein
EdreiRecon/HausdorffToeplitz.lean   total nonnegativity and the straight Schur tests
EdreiRecon/PolyaFrequency.lean      the Aissen--Schoenberg--Whitney direction, finite symbols
EdreiRecon/JacobiTrudiLGV.lean      `IsJacobiTrudi`, discharged
EdreiRecon/InfiniteSymbol.lean      thm:Hausdorff-Toeplitz (1)=>(2) at infinitely many parameters
EdreiRecon/InfiniteParamMeasure.lean  the parameter measure at infinitely many parameters
EdreiRecon/InfiniteParamWeakLimit.lean  cor:topological-embedding (2) at infinitely many parameters
EdreiRecon/SymbolLogDerivative.lean the logarithmic derivative of a Schoenberg--Edrei symbol
EdreiRecon/SymbolGeneratingFunction.lean  the coefficient sequence is the symbol's Taylor sequence
EdreiRecon/ParamWeakLimit.lean      cor:topological-embedding clause (2): weak limits of parameter measures
EdreiRecon/PotentialTheory.lean     discharging the potential-theoretic inputs of thm:riesz
EdreiRecon/RieszMeasure.lean        the Riesz measure of an approximant, as an area integral
EdreiRecon/LogKernel.lean           the logarithmic kernel as a continuous curve in L^1
EdreiRecon/FunctorLimit.lean        cor:functor-limit and thm:exterior-Xi at the balanced terminal rank
EdreiRecon/TerminalAnchor.lean      the terminal anchor and its resultant-free constant
EdreiRecon/TerminalUnbalanced.lean  cor:functor-limit at the unbalanced terminal ranks
EdreiRecon/Terminal.lean            the terminal rank and the balanced collapse
EdreiRecon/Packing.lean             lem:app-packing and the ceiling arithmetic of eq:delta0
EdreiRecon/EndpointOrder.lean       lem:app-Laplace over row subsets
EdreiRecon/EndpointMultiplicity.lean  eq:delta0 as the multiplicity of p = 0 in P_{n,k}
EdreiRecon/EndpointDual.lean        eq:delta1 as the multiplicity of p = 1, by reflection
EdreiRecon/EndpointNoCollapse.lean  the endpoint atoms of the limit, and what absolute
                                    continuity is not needed for
EdreiRecon/Potential.lean           exterior potentials and the reflection p -> 1 - p
EdreiRecon/WeakLimit.lean           weak limits from moments on a compact interval
EdreiRecon/Schur.lean               Schur polynomials from semistandard tableaux
EdreiRecon/SuperSchur.lean          skew Schur and the supersymmetric hook criterion
EdreiRecon/SchurBridge.lean         complete homogeneous, Toeplitz minors, the hook test
EdreiRecon/Fekete.lean              the triangular criterion for initial-block minors
EdreiRecon/TotalPositivity.lean     total positivity of the coefficient Toeplitz matrix
EdreiRecon/FiniteDepth.lean         the hook-bounded family, beta sets, and its count
EdreiRecon/Hook4.lean               completeness through largest hook length four
EdreiRecon/BernoulliFamily.lean     the two-point family and its Schur tests
EdreiRecon/Rectangles.lean          the rectangle tests at low order
EdreiRecon/LowOrderObstruction.lean the first obstruction and its Edrei duality
EdreiRecon/LagrangeCoefficients.lean the reconstructed coefficients at low order
EdreiRecon/Pade.lean                Pade reconstruction under a degree bound
EdreiRecon/FractionalCayley.lean    the fractional Cayley germ
EdreiRecon/CayleyHook.lean          the hook hypothesis, reduced to rectangles
EdreiRecon/AxiomCheck.lean          axiom-footprint regression guards
EdreiRecon/AxiomCheckAll.lean       one guard per module headline result
```

## Copied material

`Condensation.lean` and `LagrangeInversion.lean` are **re-export shims**: their content lives in
`../../_lean_shared/Shields`, shared across the papers.  `LagrangeInversion.lean` keeps the moment
coefficients below the export block, which are this paper's and not Mathlib material.

`TriangularCriterion.lean` and `Fekete.lean` are **split**, not shims: the paper-independent half
of each is in the shared library and the rest is proved here.  `Shields.…TotallyNonneg.TriangularCriterion`
carries the three-term minor identity at an arbitrary column family, the transposed embedding
`detT` that turns a row deletion into a column deletion, the block-triangular step and the
criterion itself (`det_pos_of_initialPosOn`), together with the vanishing lemma
`det_submatrix_eq_zero_of_row_lt_col` that was in `TotalPositivity`;
`Shields.…Determinant.SnocBorder` carries the two reindexings and the border collapse the
identity is assembled from; `Shields.Order.Monotone.Fin` carries the monotone-tuple index lemmas
the dispersion induction runs on.  Each is re-exported at its original path, so every reference in
this development resolves unchanged.  What stays here is the Toeplitz half — the exponential
rectangle, the perturbation, and the two hypotheses it discharges — which is about coefficient
sequences rather than about matrices.

`Schur.lean`, `SuperSchur.lean`, `Potential.lean`, `WeakLimit.lean`, `Terminal.lean` and
`MobiusRigidity.lean` are still copied from
`edrei-spectral-classification/lean/EdreiClass/`, each opening with a `[COPIED] from`
banner naming its source file.  The other paper's section and equation labels are
replaced by this paper's throughout, since a docstring naming labels that do not exist
here would be false.

The Desnanot–Jacobi identity in `Shields` is unconditional: it holds over every commutative
ring, with no integral domain and no condition on `det A`.  That is what the T-system over an
arbitrary coefficient sequence needs, neither hypothesis being available there, and it is
reached by cancelling the extra `det A` through base change to the generic matrix rather than
by dividing by it.

## Verification

Every headline result reports exactly `[propext, Classical.choice, Quot.sound]` under
`#print axioms` — except `hook4_complete`, whose proof needs no choice and reports the
shorter `[propext, Quot.sound]`.  There are **275 `#guard_msgs` directives over 269
distinct results**: 237 in `EdreiRecon/AxiomCheckAll.lean`, 15 in
`EdreiRecon/AxiomCheck.lean`, and 23 in four modules' own guard sections (`Hook4` 7,
`FiniteDepth` 7, `Embedding` 6, `TSystem` 3).  Six results are pinned twice — a module's own
section and the central file both cover its headline — which is deliberate redundancy, not
drift.  Count these line-anchored (`grep '^#print axioms '`): several docstrings mention
`#print axioms` in prose, and an unanchored count reads higher.  Every guard file lives under
`EdreiRecon/`, which is what the `lean_lib` glob covers — a guard file placed at the root of
`lean/` would be outside the build and would never run.  Pinning the *actual* footprint rather than the ambient one is the
point of the guard.  The guards are a
regression test, not documentation: a `sorry` anywhere in a dependency chain makes the
footprint report `sorryAx`, `#guard_msgs` then errors, and `lake build` fails.

There is no `sorry` and no `axiom` in this development.  Everything recorded above as
missing is *absent*, not assumed: nothing depends on it, so the results are unconditional
except where a hypothesis appears in the theorem's own type.

**A scan that cannot see the answer is worse than none.**  Checking whether a result
depends on the `thm:riesz` bundle by walking transitive constant closures reports CLEAN
regardless, because `ci.value?` yields nothing for theorems and proof terms are never
walked.  The test that settles it is blunt: excise the bundle from `Potential.lean` and
rebuild.  `WeakLimit` compiles green with it absent, which is the evidence for the
unconditionality claimed above.

## License

MIT — see `LICENSE.txt` in this directory. This directory is also subject to
the patent and trademark terms in the LICENSE.txt at the root of the
repository.
