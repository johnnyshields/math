# Lean 4 formalization — An area induction for the combinatorial classification of skew Schur functions

Formalizes the problem statement of the global classification of skew Schur equivalence, the
McNamara–van Willigenburg conjecture [3], against Mathlib (`leanprover/lean4:v4.34.1`, Mathlib
`v4.34.1`, namespace `SkewAreaInduction`).  **There is no `sorry` and no project axiom
anywhere in the tree**, and every guarded result reports `[propext, Classical.choice, Quot.sound]`
under `#print axioms`.  The classification itself is open: it is stated as a proposition,
`GlobalClassification`, and is not assumed anywhere.

Two connected skew diagrams have equal skew Schur functions if and only if they are related by a
finite sequence of translations, rotations, legal compositions and factor reversals.  Soundness is
the composition theorem of Olson-Harris [1].  The necessity direction is shown equivalent to
terminal rigidity together with rooted-key invariance in every connected Schur class [2], and to an
area induction.  The rooted-key step is formalized from the lower package; rootedness transfer
and root existence are the remaining obligations.

The proofs in the paper are noncomputational and do not depend on the code here.

## Build

```
lake exe cache get   # fetch the pinned Mathlib build cache (once)
lake build
```

## Result coverage

**Work in progress.**  All proofs in the paper are unconditional and noncomputational.  A row
marked **⚠️ Partial** or **❌ Missing** below reflects the state of the Lean formalization, not of
the paper.

`SkewAreaInduction/AxiomCheck.lean` guards the axiom footprints of the main theorems.

| Where | Result | Status | Lean |
| --- | --- | --- | --- |
| Problem §2, req. 6 | Equality of skew Schur functions is equality of the integer skew Schur polynomials in every number of variables | ✅ Full | `schurFn_eq_iff_schurPoly_eq`, `SkewShape.map_schurPoly` |
| Problem §2 | Every finite-variable skew Schur polynomial is symmetric | ✅ Full | `schurPoly_isSymmetric` |
| G1 | Every skew cell set, and every rotated shape, is a translate of a shape `λ / μ` | ✅ Full | `exists_skewShape_of_isSkew`, `SkewShape.exists_rotate_cells` |
| G2 | Elementary moves preserve connectedness | ✅ Full | `MvWEquiv.isConnectedSkew_iff` |
| G3, G4, G5 | Legal composition, factor reversal and rotation preserve the skew Schur function | ✅ Full | `cellSchur_compose_of_cellSchur_eq`, `cellSchur_reverse_of_cellSchur_eq`, `cellSchur_rotate_invariant` |
| G6 | The generated relation is an equivalence relation | ✅ Full | `mvwEquiv_equivalence`, `SkewShape.elemEquiv_equivalence` |
| (A) | Soundness: elementarily equivalent shapes have equal skew Schur functions | ✅ Full | `SkewShape.ElemEquiv.schurEquiv`, `SkewShape.ElemEquiv.schurPoly_eq` |
| G7 | Completeness: every skew Schur equality of connected diagrams is explained by elementary moves | ❌ Missing | stated as `Completeness` |
| G8 | Global classification, `s_D = s_E ↔ D ≈ E` | ❌ Missing | stated as `GlobalClassification` |
| G8 ⇔ G7 | Given soundness, the classification is equivalent to completeness on cell sets | ✅ Full | `globalClassification_iff_completeness` |
| G7 ⇔ (TR) ∧ (RI) | Completeness is equivalent to terminal rigidity and rooted-key invariance in every class, and to common composition presentations | ✅ Full | `completeness_iff_terminalRigidityAndKeyInvariance`, `completeness_iff_commonPresentations`, `completeness_iff_towersExhaustClasses` |
| `def:joint-package` | Area is constant on a connected Schur class; the area-bounded package `J(n)` | ✅ Full | `card_eq_of_cellSchur_eq`, `JointPackage` |
| `prop:joint-equivalences` | `TR_{≤n} ⇔ Restore_{≤n} ∧ Exists_{≤n}` (rootedness transfer and root existence) | ✅ Full | `terminalRigidityLE_iff`, `terminalRigidityAt_iff` |
| `thm:conditional-area-step` | The area step from the lower package and restoration and existence at the new area | ✅ Full | `jointPackage_succ_of_restore_exists` |
| `cor:conditional-global-necessity` | Starting at `J(0)`, restoration and existence under the lower package imply the global classification | ✅ Full | `globalClassification_of_obligations` |
| R1, R2 | Rootedness transfer and root existence at the new area under the lower package | ❌ Missing | stated as `RestoreAt`, `ExistsAt` |
| R3-a | Ribbon-outer period rigidity: with `J(n)` below, a ribbon larger-period outer and no proper line-inner chart in the class, the source-minimal periods agree | ✅ Full | `ribbon_period_rigidity`, `jointBelow_succ_iff` |
| `rr-thm:recognition` (R3-b) | Ribbon-outer recognition: the periods agree and the second diagram lies in the prescribed full marked fiber | ✅ Full | `SkewRibbonRecognition.recognition_final_marked`, `ribbonRecognition`, `ribbonEqualPeriodRecognition` |
| R4, primitive comparison | Primitive period comparison for source-minimal empty charts with ribbon outers | ✅ Full | `primitivePeriodComparison` (statement `PrimitivePeriodComparison`) |
| `mf-thm:discrete-transport` (ii) | Discrete-outer probes: Schur-equal proper probes through the two marked inners, of area at most `\|F\| - p` | ✅ Full | `SkewMarkedFactor.discrete_transport`; `discreteTransportProbes` projects the conclusions used by R5 |
| `lem:r5-finish` | R5: at equal periods over a nonempty discrete outer, with `K_{≤n}` and nonline inners, the inners are rotation mates and the keys agree | ✅ Full | `discreteEqualPeriodStrong` (statement `DiscreteEqualPeriodStrong`); `discreteOuterEqualPeriod` specializes it to classes without proper line-inner charts |
| `cd-thm:transport`, `rp-lem:faithful` | Corner children of one composite are children of every Schur-equal composite of no larger period; equal keys of children with the marked inners `ω`, `η` give equal parent keys and rotation-mate inners | ✅ Full | `exists_child_eq`, `exists_inner_child`, `uniform_of_eqvGen`, `key_eq_of_child_key`, `key_eq_of_probes` |
| `lem:line-class-key`, `lem:ribbon-leaf` | Rooted mates in a class with a proper line-inner chart, or whose larger-period outer is a ribbon, have equal keys | ✅ Full | `key_eq_of_lineInner`, `key_eq_of_mem_fiber` applied to `ribbonRecognition` |
| `prop:nonsingleton-key` | With `K_{≤n}`, nonline inners and a nonsingleton component of the larger-period outer interior, the keys agree; a non-discrete interior has such a component | ✅ Full | `nonsingleton_key_strong` (statement `NonsingletonKeyStrong`), `exists_component_two_le_card_of_not_discrete`, `nonsingletonCaseKey` |
| `prop:discrete-strict`, first assertion | Over a nonempty discrete larger-period outer, a smaller period `q ∣ p` is impossible | ✅ Full | `discreteStrictDivisibleExcluded` (statement `DiscreteStrictDivisibleExcluded`) |
| `lem:ribbon-inner-uniform`, including O1 | In the strict nondividing comparison with a ribbon source inner, the supplied candidate interior has the same component count `t` as the source. Each candidate component is a ribbon with transported child of Schur function `s_E`, and the candidate corner is `s_V^t`. Positive candidate mark width forces all supplied row gaps to be positive. | ✅ Full | `ribbon_inner_uniform_readout`, from `ribbon_inner_inventory`, `ribbon_inner_inventory_readout`, and `ribbon_inner_no_zero_row_gap_readout`; `row_transport_exponent_eq_card_zero_gaps` identifies the mark exponent and `o1_excluded` gives the zero-gap contradiction |
| `prop:discrete-strict`, nondividing branch | Exclude a strict nondividing comparison over a nonempty discrete outer | ✅ Full | `discreteStrictNondivisibleExcluded` uses `strict_discrete_parent` with lower restoration and keys derived from `J(n)`; the imported empty-candidate proof includes both square-cap branches |
| `prop:discrete-strict` | The strict discrete comparison is excluded | ✅ Full | `discreteStrictExcluded` combines the divisible and nondividing branches |
| `thm:key-by-topology` | Rooted-key invariance at area `n + 1` from `J(n)` alone | ✅ Full | `keyInvarianceAt_succ` combines the line-inner, ribbon, nonsingleton, and discrete cases |

## Structural coverage

| Where | Item | Status | Lean |
| --- | --- | --- | --- |
| Problem §2 | Skew Young diagram `λ / μ`, its cells, area and connectedness | ✅ Full | `SkewShape`, `SkewShape.cells`, `SkewShape.area`, `SkewShape.IsConnected` |
| Problem §2, req. 4 | Semistandard tableaux with bounded entries form a finite type; the tableau-sum form of the polynomial | ✅ Full | `Shields.BoundedSkewSSYT`, `SkewShape.schurPoly`, `SkewShape.schurPoly_eq_sum` |
| Problem §2 | The skew Schur function in the ring of symmetric functions | ✅ Full | `SkewShape.schurFn` |
| Problem §3 | Elementary equivalence: translation, rotation, legal composition (Hypotheses I–IV), factor reversal | ✅ Full | `MvWEquiv`, `SkewShape.ElemEquiv` |
| `def:joint-package` | Terminal rigidity, key invariance, restoration and existence at bounded and exact area | ✅ Full | `TerminalRigidityLE`, `KeyInvarianceLE`, `RestoreLE`, `ExistsLE`, `TerminalRigidityAt`, `KeyInvarianceAt`, `RestoreAt`, `ExistsAt` |
| A/C/E partition | Each connected skew diagram lies in exactly one of the three least-site cases | ✅ Full | `OwnerPureDiagonal`, `OwnerStrictBelowDiagonal`, `OwnerOffDiagonalTie`, `owner_partition` |
| P01 · `lem:lower-rooted-transport` | Lower fiber transport, current-area fiber membership after a chart is constructed, and the actual witness and owner adapters | ✅ Full | `mem_fiber_of_strict_lower_mate`, `mem_fiber_of_current_rooted_mate`, `has_proper_chart_of_line_inner_mate`, `exists_rooted_witness_of_chart`, and `restore_exists_of_owner_handlers`. Current-area key comparison requires an actual chart on the specified mate. |
| P02 · Native Jacobi–Trudi boards | Connect actual cell sets to complete normalized integer lists in the one physical alphabet, retaining units, true ends, and occupied-area receipts for flag deletions | ✅ Full | `cellProfile`, `cellProfile_eq_iff`, `cellSchur_of_isConnectedSkew`, `area_of_native_flags`, `area_of_native_flag_deletion`. Deletion requires an actual realization of the surviving flags. |
| P03 · Physical observations | Differentiate in one complete generator at every occurrence, and distinguish feasible weak minors from connected lower diagrams | ✅ Full | `pderiv_profile_schur`, `pderiv_profile_schur_of_unique_site`, `profile_deleted_minor_ne_zero_iff`, and `CornerGluing.interiorSchur_eq_of_cellSchur_eq`. Nonzero weak minors need not be connected. |
| P04 · Complete native decoder | Construct a proper chart of the specified diagram from a full legal Mark, its phases, and the two closed native words; keep the one-cell outer distinct | ✅ Full | `MarkedInner.decoder`, `proper_chart_of_native_words`. A coarse span of at least two pays both strict factor areas. |
| P05 · Fixed-context modular rigidity | Recover literal flags from divisibility by the common whole in one literal connected cap context; recover the selected port from the separate fixed-exterior observer | ✅ Full | `splice_multiplier_vars_le`, `fixed_cap_rigidity_of_dvd`, `fixed_left_bare_observer_rigidity`, `fixed_right_bare_observer_rigidity`. The observer uses its own full equality and recovers the selected numerical port. |
| P06 · Complete coframe products | Decode a whole two-factor product at a supplied common span, including unit coframes | ✅ Full | `decode_normalized_coframe_product` uses the existing coherent irreducibility and normalization by the unit letter, not arbitrary specialization. |
| P07 · Actual-class half-band | Establish the strict-half first discrepancy, full half-band rank, literal multiplicity recovery, and ordered tensor independence | ✅ Full | `cell_strict_half_of_cellSchur_eq`, `cellHalfBand_rank`, `halfBand_multiset_eq`, and `cellHalfBand_ordered_products`. The rank proof derives the marked cap expansions and uses the lower joint package and actual common whole. Multiplicity recovery requires the supplied physical sum band. |
| P08 · Arbitrary-mate lower anchor | Extract the unique embedded interior component for a connected noncell outer interior, prove strict occupied area, and land it in the prescribed lower fiber | ✅ Full | `exists_unique_lower_anchor`, `lower_anchor_mem_fiber_and_chart`. The chart is of the embedded component, not of the parent. |
| P09 · Pure least sites | Recover the arbitrary mate's uncontracted run-whole multiset with internal units, and the complete one-separator observation at the repeated-class two-run entrance | ✅ Full | `pure_mate_run_inventory`, `pure_repeated_two_run_one_entrance`, and `pure_repeated_two_run_exact_normalized`. The last two retain the four positioned ends and the full native and normalized observations, not a root of either original. |
| P10 · Unique strict least site | Produce the connected deletion child, unordered matching of the two actual coface wholes, and both strict coface budgets; keep the weak pivot separate | ✅ Full | `strict_singleton_full_packet` derives all four signed minors from the positioned strict single-site source. `SingletonGeometry.area_ledger` records the separate child and coface deficits. |
| P11 · Unit-free mixed inventory | Recover the narrow mixed run-whole multiset under the unit-free, weakly clean hypotheses, distinguishing contracted blocks from original runs | ✅ Full | `unit_free_mixed_run_inventory` uses actual connected contractions and the complete physical unit count before recovering the uncontracted multiset. It does not order the runs or include unit-bearing sources. |
| P12 · Aligned original covers | Restore a proper chart on the unchanged original from a compatible two-coface cover or a coherent restored atlas; retain typed insertions and strict factor areas | ✅ Full | `SingletonGeometry.proper_chart_of_aligned_cofaces`, `CoherentRestoredCover.proper_chart`, and `proper_chart_of_periodic_private_pairs` return the original chart and both strict factor areas. Periodic insertion realizes the enlarged inner and proves legality and phase in the supplied normalized gauge. |
| P13 · Inactive-row wrapper | Prove the actual native-list area identity, strict piece areas, and equality of prefix areas from parent and terminal whole equalities | ✅ Full | `InactiveWrapper.area`, `InactiveWrapper.pieces_strict`, `InactiveWrapper.prefix_area_eq`. No prefix whole equality or parent chart follows from the area receipts. |
| P14 · Original-return assembly | Compose the source-qualified suppliers and consumers into proper-chart and rooted-witness conclusions, with the original area and exact caller hypotheses | ✅ Full | `SingletonFullPacket.mem_fiber_of_aligned_mate`, `SingletonFullPacket.root_witness_of_aligned_mate`, `lower_anchor_mem_fiber_and_chart`, and `exists_rooted_witness_of_chart` give the respective local returns. The global assembler still requires `RestoreAt` and `ExistsAt`. |
| T.280 · Single-anchor restoration | Restore the specified equal mate when at least one exterior has width one period | ⚠️ Partial | `restore_single_anchor_two_periods` derives both windows and returns the prescribed fiber. `literal_original_of_single_anchor_tail` returns the actual mate once the common closed tail is known; it proves the singular first-event exclusion and imposes no bound on the other margin. The unequal-margin source still needs the coherent short-window assembly and its prescribed-fiber return. |
| T.290 · One-column quartet | Construct an original-area rooted witness on the specified quartet family, including the unit boundary | ✅ Full | `quartet_chart_of`, `quartet_chart_areas`, and `quartet_rotated_chart_of` certify the four charts. `quartet_whole_eq` proves equality on the two named boards, and `quartet_exists_rooted_witness` returns a member of the original Schur class. This does not classify all members of that class. |
| Q02 · Complete PATH inverse | Return an admitted homogeneous path from complete original observations | ⚠️ Partial | `PathRun.original_eq_of_minors_eq` consumes the full matching polynomial and one oriented endpoint minor. `PathRun.original_eq_or_rotate_of_free_cap_nonresonant` derives the minor in the correct whole orientation from the full polynomial and the free-cap presentation, for distinct endpoints or nonconstant boundary difference. `ContinuantPath.resonant_interior_word` proves the constant-resonance recursion at the paid interior entrance; its adapter from the original free-cap data remains open. |

## Differences from the paper

| Lean | Difference |
| --- | --- |
| `SkewShape.schurFn` | The ring of symmetric functions has rational coefficients.  Equality over the integers is recovered through `schurFn_eq_iff_schurPoly_eq`. |
| `SkewShape.cells` | Rows and columns are indexed from `0`, and tableau entries run over `0, …, n-1`. |
| `MvWEquiv` | Reversal acts on a whole marked inner and composition replaces the outer factor; a reversal nested inside a composite inner is reached through left-associated presentations (`completeness_iff_commonPresentations`). |
| `DiscreteTransportProbes` | `discreteTransportProbes` projects part (ii) of `SkewMarkedFactor.discrete_transport` to the data consumed by `lem:r5-finish`: connected outers of at least two cells, equal probe functions, and the area bound on the first probe. |
| `strict_discrete_parent` | The companion's empty-candidate proof performs the complete end-band and aligned-root argument in its own chart API. The direct full-window construction is also formalized as `discreteStrictFullWindowExcluded_of_lower_child`, which takes the complete end bands as explicit inputs. |

## Dependencies

This development uses the repository-wide `_lean_shared/` tree and copies of the relevant Lean
modules from the gluing, corner-descent, ribbon-period, marked-factor, ribbon-recognition, and
period-comparison papers.

| Component | Used by | Description |
|---|---|---|
| `SkewGluing` | every module | Composition of skew diagrams with legal marked inners, the Olson-Harris composition theorem [1], the bridge from cell diagrams to tableau skew Schur polynomials, and the reduction of composition necessity to terminal rigidity and rooted-key invariance [2] |
| `SkewRibbonPeriod` and its imports (`GluingCore`, `CornerGluing`, `SkewClassInflation`, `SkewMarkedFactor`, `SkewRibbonCoarsenings`, `SkewJacobiNegative`, `SkewBoundaryReconstruction`, `SkewCofactorIndependence`, `SkewCoframeRigidity`, `SkewCornerDescent`) | `PeriodComparison`, for `SkewRibbonPeriod.period_rigidity_unconditional`; `ChildKeys` and `KeyAssembly`, for corner transport, fixed-mark faithfulness, the outer-independent minimum, lower landing and aligned reassociation | Ribbon-outer period rigidity [4] and the developments it rests on |
| `SkewCornerDescent.FullWindowProper` and its imports | `FullWindowBoundary`, for `SkewCornerDescent.fullWindow_boundary_proper_root` | Reconstructs a proper nonline empty root from literal equal end windows and the actual joining edge [7] |
| `SkewMarkedFactor.DiscreteComparison` and its imports | `PeriodComparison`, for `SkewMarkedFactor.discrete_transport` | Equal-period comparison for nonempty discrete outer interiors [5]; uses the existing `SkewGluing` chart and Schur definitions |
| `SkewRibbonRecognition.Children.RecognitionMarked` and its imports | `PeriodComparison`, for `SkewRibbonRecognition.recognition_final_marked` | Recognition of ribbon-outer compositions [6]; uses the same charts, fibers, and joint lower-area package |
| `SkewPeriodComparison.ConditionalCoverage`, `SkewPeriodComparison.PrimitiveParallelFinish`, and their imports | `PeriodBridge`, `DiscretePeriodDispatch`, and `PeriodComparison` | Primitive period comparison and strict nondividing exclusions [8]; the bridge carries source minima, restoration and rooted-key invariance between the two gluing APIs |
| `Shields.Combinatorics.Young.SkewSchurPolynomial` | `Polynomial`, for `Shields.skewSchur` and `Shields.BoundedSkewSSYT` | Skew Young diagrams and skew Schur polynomials |
| `Vendor.AlgebraicCombinatorics.SymmetricFunctions.Definitions` | `Polynomial`, for `hsymm` and `hsymm_isSymmetric` | Complete homogeneous symmetric polynomials.  Vendored from facebookresearch/algebraic-combinatorics (Fabian Gloeckle, GitHub `faabian`), a formalization of Grinberg's *An Introduction to Algebraic Combinatorics* |

## License

Code is made available under the MIT license (see `LICENSE.txt`), or as otherwise noted in the
comments of the file.  The vendored modules under `_lean_shared/Vendor` are the latter: each keeps
its upstream header.

This directory is also subject to the patent and trademark terms in the LICENSE.txt at the root of
the repository.

## References

1. N. Olson-Harris, *Some applications of combinatorial Hopf algebras to integro-differential
   equations and symmetric function identities*, Ph.D. thesis, University of Waterloo, 2024.
   [hdl:10012/20710](https://hdl.handle.net/10012/20710)
2. J. Shields, *Local common-factor gluing and reduction of composition necessity for skew Schur
   functions*, 2026. [doi:10.5281/zenodo.23133702](https://doi.org/10.5281/zenodo.23133702)
3. P. R. W. McNamara and S. van Willigenburg, *Towards a combinatorial classification of skew
   Schur functions*, Trans. Amer. Math. Soc. **361** (2009), 4437–4470.
   [doi:10.1090/S0002-9947-09-04683-2](https://doi.org/10.1090/S0002-9947-09-04683-2)
4. J. Shields, *Minimal-period rigidity for ribbon-outer skew Schur compositions*, 2026.
   [doi:10.5281/zenodo.23482349](https://doi.org/10.5281/zenodo.23482349)
5. J. Shields, *Factor Schur functions of marked compositions from differential operators*, 2026.
   [doi:10.5281/zenodo.23665183](https://doi.org/10.5281/zenodo.23665183)
6. J. Shields, *Recognition of ribbon-outer skew Schur compositions*, 2026.
   [doi:10.5281/zenodo.23644527](https://doi.org/10.5281/zenodo.23644527)
7. J. Shields, *Corner descent and repeated inners in skew Schur compositions*, 2026.
   [doi:10.5281/zenodo.23133721](https://doi.org/10.5281/zenodo.23133721)
8. J. Shields, *Primitive period comparison and smaller skew Schur probes*, 2026.
   [doi:10.5281/zenodo.23665232](https://doi.org/10.5281/zenodo.23665232)

Refer to the paper for references.
