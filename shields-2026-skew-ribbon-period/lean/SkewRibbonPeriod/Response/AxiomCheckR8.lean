/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Coincident.Entry.BandBlock

/-!
# Axiom guards: the band blocks of the coincident source

Pins the axiom footprint of `Entry.BandBlock` (`lem:coincident-reader`: each internal band block
is the Jacobi–Trudi matrix of the interior components it carries).
-/

/-- info: 'SkewRibbonPeriod.BandBlock.xi_window_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.BandBlock.xi_window_iff

/-- info: 'SkewRibbonPeriod.BandBlock.zeta_window_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.BandBlock.zeta_window_iff

/-- info: 'SkewRibbonPeriod.BandBlock.mem_window_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.BandBlock.mem_window_iff

/-- info: 'SkewRibbonPeriod.BandBlock.winSet_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.BandBlock.winSet_eq

/-- info: 'SkewRibbonPeriod.BandBlock.window_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.BandBlock.window_det

/-- info: 'SkewRibbonPeriod.BandBlock.window_components' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.BandBlock.window_components

/-- info: 'SkewRibbonPeriod.window_block_schur' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.window_block_schur

/-- info: 'SkewRibbonPeriod.band_block_schur' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.band_block_schur

/-- info: 'SkewRibbonPeriod.betaDet_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.betaDet_ne_zero
