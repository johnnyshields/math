/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewParityWord.Criterion
import SkewParityWord.Degree
import SkewParityWord.Example
import SkewParityWord.Example.Batches
import SkewParityWord.Intervals
import SkewParityWord.Layers
import SkewParityWord.Layers.Equal
import SkewParityWord.Layers.LastBlock
import SkewParityWord.Layers.MaxSum
import SkewParityWord.Layers.Paths
import SkewParityWord.Layers.Prefix
import SkewParityWord.Layers.Residual
import SkewParityWord.Layers.Runs
import SkewParityWord.LastEven
import SkewParityWord.Minor
import SkewParityWord.Schur
import SkewParityWord.Schur.Connected
import SkewParityWord.Schur.Dictionary
import SkewParityWord.Schur.Independence
import SkewParityWord.Schur.Occupied
import SkewParityWord.SchurCriterion
import SkewParityWord.SignedLastEven

/-!
# Axiom regression guard

A build-time check that the development stays sorry-free and axiom-free.  Each
`#guard_msgs in #print axioms …` pins the axiom footprint of one result to Lean's three standard
axioms `[propext, Classical.choice, Quot.sound]` and nothing else.  If a `sorry` or a stray
`axiom` ever enters a dependency, the reported footprint changes and `#guard_msgs` turns the
mismatch into a build error.

The guard binds in both directions: a footprint that grows fails the build, and so does one that
shrinks, since the pinned string no longer matches either way.

The expected strings are copied from the build's own output by
`_scripts/gen_axiom_check.py`, never typed.  The guarded results are the rows of `README.md`'s
coverage tables; a helper is pinned transitively, since a `sorry` anywhere beneath a guarded
result changes that result's footprint.
-/

namespace SkewParityWord

/-! ### Finite histories and interval ideals (`sec:intervals`) -/

/--
info: 'SkewParityWord.FlagPair.two_mul_le_b'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FlagPair.two_mul_le_b

/--
info: 'SkewParityWord.FlagPair.disp_last_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FlagPair.disp_last_le

/--
info: 'SkewParityWord.FlagPair.disp_le_succ'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FlagPair.disp_le_succ

/--
info: 'SkewParityWord.FlagPair.disp_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FlagPair.disp_le

/--
info: 'SkewParityWord.FlagPair.ideal_isLowerIdeal'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FlagPair.ideal_isLowerIdeal

/--
info: 'SkewParityWord.extensions_equiv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms extensions_equiv

/--
info: 'SkewParityWord.FlagPair.C_eq_card_linExts'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FlagPair.C_eq_card_linExts

/--
info: 'SkewParityWord.subideal_flagPair'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms subideal_flagPair

/--
info: 'SkewParityWord.FlagPair.exists_hist'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FlagPair.exists_hist

/--
info: 'SkewParityWord.FlagPair.bidegree'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FlagPair.bidegree

/--
info: 'SkewParityWord.FlagPair.initial_O_max'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FlagPair.initial_O_max

/--
info: 'SkewParityWord.FlagPair.halfTurn_C'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FlagPair.halfTurn_C

/--
info: 'SkewParityWord.equal_s_different_bidegree'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms equal_s_different_bidegree

/--
info: 'SkewParityWord.FlagPair.card_target_lt_odd'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FlagPair.card_target_lt_odd

/-! ### The skew Schur function and its positivity (`sec:intro`) -/

/--
info: 'SkewParityWord.FlagPair.alphabetEval_s_eq_skewSchur'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FlagPair.alphabetEval_s_eq_skewSchur

/--
info: 'SkewParityWord.FlagPair.onesEval_s_pos'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FlagPair.onesEval_s_pos

/--
info: 'SkewParityWord.exists_flagPair_of_skew'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms exists_flagPair_of_skew

/--
info: 'SkewParityWord.FlagPair.alphabetEval_s_ofSkew'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FlagPair.alphabetEval_s_ofSkew

/--
info: 'SkewParityWord.cellsConnected_skewCells_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cellsConnected_skewCells_iff

/--
info: 'SkewParityWord.FlagPair.cellsConnected_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FlagPair.cellsConnected_iff

/--
info: 'SkewParityWord.FlagPair.unpaddedConnected_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FlagPair.unpaddedConnected_iff

/--
info: 'SkewParityWord.exists_unpaddedConnected_of_connected'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms exists_unpaddedConnected_of_connected

/--
info: 'SkewParityWord.exists_unpaddedConnected_of_cellsConnected'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms exists_unpaddedConnected_of_cellsConnected

/--
info: 'SkewParityWord.alphabetEval_X_injOn'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms alphabetEval_X_injOn

/--
info: 'SkewParityWord.FlagPair.s_mem_supported_Icc'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FlagPair.s_mem_supported_Icc

/--
info: 'SkewParityWord.s_eq_iff_schurEq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms s_eq_iff_schurEq

/-! ### The parity-word criterion (`thm:parity`, `sec:equivalence`) -/

/--
info: 'SkewParityWord.eq_minor'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms eq_minor

/--
info: 'SkewParityWord.FlagPair.coeff_sorted'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FlagPair.coeff_sorted

/--
info: 'SkewParityWord.FlagPair.totalDegree_s_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FlagPair.totalDegree_s_eq

/--
info: 'SkewParityWord.FlagPair.exists_support_N'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FlagPair.exists_support_N

/--
info: 'SkewParityWord.FlagPair.eq_of_s_eq_connected'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FlagPair.eq_of_s_eq_connected

/--
info: 'SkewParityWord.parity_criterion'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms parity_criterion

/--
info: 'SkewParityWord.parity_criterion_connected'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms parity_criterion_connected

/--
info: 'SkewParityWord.schurEq_iff_C_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms schurEq_iff_C_eq

/--
info: 'SkewParityWord.schurEq_criterion_connected'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms schurEq_criterion_connected

/-! ### Cutting at the last even letter (`sec:reduction`) -/

/--
info: 'SkewParityWord.FlagPair.last_even'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FlagPair.last_even

/--
info: 'SkewParityWord.FlagPair.exists_residual'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FlagPair.exists_residual

/--
info: 'SkewParityWord.FlagPair.last_even_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FlagPair.last_even_iff

/--
info: 'SkewParityWord.FlagPair.height_fill'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FlagPair.height_fill

/--
info: 'SkewParityWord.FlagPair.height_residual'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FlagPair.height_residual

/--
info: 'SkewParityWord.FlagPair.residual_weak_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FlagPair.residual_weak_iff

/--
info: 'SkewParityWord.FlagPair.sign_fill'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FlagPair.sign_fill

/--
info: 'SkewParityWord.FlagPair.sign_residual'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FlagPair.sign_residual

/--
info: 'SkewParityWord.FlagPair.sign_eq_pB'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FlagPair.sign_eq_pB

/--
info: 'SkewParityWord.signed_last_even'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms signed_last_even

/-! ### The eight-cell example (`eq:four-residuals`) -/

/--
info: 'SkewParityWord.Example.cellF_s_eq_cellZ_s'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Example.cellF_s_eq_cellZ_s

/--
info: 'SkewParityWord.Example.residuals'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Example.residuals

/--
info: 'SkewParityWord.Example.no_common_summand'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Example.no_common_summand

/--
info: 'SkewParityWord.Example.signed_sums_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Example.signed_sums_eq

/--
info: 'SkewParityWord.Example.pre_cellF'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Example.pre_cellF

/--
info: 'SkewParityWord.Example.pre_cellZ'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Example.pre_cellZ

/--
info: 'SkewParityWord.Example.slot8'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Example.slot8

/-! ### Run sizes and maximizing deletions (`sec:batches`) -/

/--
info: 'SkewParityWord.FlagPair.greedy_block'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FlagPair.greedy_block

/--
info: 'SkewParityWord.FlagPair.take_gamma'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FlagPair.take_gamma

/--
info: 'SkewParityWord.FlagPair.cutTarget_weak'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FlagPair.cutTarget_weak

/--
info: 'SkewParityWord.FlagPair.rank_cut'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FlagPair.rank_cut

/--
info: 'SkewParityWord.FlagPair.cut_s_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FlagPair.cut_s_eq

/--
info: 'SkewParityWord.FlagPair.cut_area_lt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FlagPair.cut_area_lt

/--
info: 'SkewParityWord.FlagPair.blocks_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FlagPair.blocks_iff

/--
info: 'SkewParityWord.FlagPair.isGreatest_maxBlock'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FlagPair.isGreatest_maxBlock

/--
info: 'SkewParityWord.FlagPair.plateau_widths'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FlagPair.plateau_widths

/--
info: 'SkewParityWord.FlagPair.pathSizes_eq_of_maxBlock_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FlagPair.pathSizes_eq_of_maxBlock_eq

/--
info: 'SkewParityWord.Paths.eq_of_edgesIn_largest'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Paths.eq_of_edgesIn_largest

/--
info: 'SkewParityWord.FlagPair.max_sum'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FlagPair.max_sum

/--
info: 'SkewParityWord.FlagPair.card_avail_eq_mVal'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FlagPair.card_avail_eq_mVal

/--
info: 'SkewParityWord.FlagPair.exists_suffix_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FlagPair.exists_suffix_iff

/--
info: 'SkewParityWord.FlagPair.max_sum_unique'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FlagPair.max_sum_unique

/--
info: 'SkewParityWord.FlagPair.max_sum_unique_s'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FlagPair.max_sum_unique_s

/--
info: 'SkewParityWord.Example.fourPath_cellF'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Example.fourPath_cellF

/--
info: 'SkewParityWord.Example.fourPath_cellZ'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Example.fourPath_cellZ

end SkewParityWord
