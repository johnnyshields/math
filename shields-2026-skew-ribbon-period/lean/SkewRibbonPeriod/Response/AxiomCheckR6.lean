/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Coincident.Entry.EdgeResidue
import SkewRibbonPeriod.Coincident.Entry.StairChart

/-!
# Axiom guards: residues at a transcendental element, the highest pole of the clock trace

Pins the axiom footprint of `Entry.PoleOrder`, `Entry.StairResidue`, `Entry.StairCoframe`, `Entry.EdgeResidue` and `Entry.StairChart` (`lem:coincident-reader`,
the simple pole of each internal block and the extraction of the highest pole of the band-path
sum).
-/

/-- info: 'SkewRibbonPeriod.PoleOrder.resAt_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.PoleOrder.resAt_eq

/-- info: 'SkewRibbonPeriod.PoleOrder.resAt_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.PoleOrder.resAt_mul

/-- info: 'SkewRibbonPeriod.PoleOrder.IsRegAt.inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.PoleOrder.IsRegAt.inv

/-- info: 'SkewRibbonPeriod.PoleOrder.resAt_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.PoleOrder.resAt_top

/-- info: 'SkewRibbonPeriod.PoleOrder.transcendental_affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.PoleOrder.transcendental_affine

/-- info: 'SkewRibbonPeriod.PoleOrder.stairInvBlock_reg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.PoleOrder.stairInvBlock_reg

/-- info: 'SkewRibbonPeriod.PoleOrder.term_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.PoleOrder.term_top

/-- info: 'SkewRibbonPeriod.PoleOrder.sum_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.PoleOrder.sum_top

/-- info: 'SkewRibbonPeriod.PoleOrder.stairBorder_clock_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.PoleOrder.stairBorder_clock_top

/-- info: 'SkewRibbonPeriod.PoleOrder.interiorWt_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.PoleOrder.interiorWt_pair

/-- info: 'SkewRibbonPeriod.PoleOrder.SimpleRankOne.of_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.PoleOrder.SimpleRankOne.of_det

/-- info: 'SkewRibbonPeriod.PoleOrder.endV_residue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.PoleOrder.endV_residue

/-- info: 'SkewRibbonPeriod.PoleOrder.startV_residue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.PoleOrder.startV_residue

/-- info: 'SkewRibbonPeriod.PoleOrder.stairBorder_clock_coframes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.PoleOrder.stairBorder_clock_coframes

/-- info: 'SkewRibbonPeriod.PoleOrder.edge_clock_residue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.PoleOrder.edge_clock_residue

/-- info: 'SkewRibbonPeriod.PoleOrder.edge_hall_residue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.PoleOrder.edge_hall_residue

/-- info: 'SkewRibbonPeriod.chartMatV_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.chartMatV_eq

/-- info: 'SkewRibbonPeriod.chartMatP_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.chartMatP_eq
