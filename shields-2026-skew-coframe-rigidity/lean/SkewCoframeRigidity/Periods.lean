/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewCoframeRigidity.Periods.RootsOfUnity
import SkewCoframeRigidity.Periods.WeightInjective
import SkewCoframeRigidity.Periods.GcdAssembly
import SkewCoframeRigidity.Periods.KerEval
import SkewCoframeRigidity.Periods.Ordinary
import SkewCoframeRigidity.Periods.OrdSchur
import SkewCoframeRigidity.Periods.Graph
import SkewCoframeRigidity.Periods.StrictRows
import SkewCoframeRigidity.Periods.Restrict
import SkewCoframeRigidity.Periods.Series
import SkewCoframeRigidity.Periods.CyclotomicDvd
import SkewCoframeRigidity.Periods.PeriodicGcd
import SkewCoframeRigidity.Periods.FirstRejecting
import SkewCoframeRigidity.Periods.Periodic
import SkewCoframeRigidity.Periods.ShiftMinor
import SkewCoframeRigidity.Periods.PeriodicIff
import SkewCoframeRigidity.Periods.FinMinor
import SkewCoframeRigidity.Periods.Erase
import SkewCoframeRigidity.Periods.GenericAlphabet
import SkewCoframeRigidity.Periods.Scaling
import SkewCoframeRigidity.Periods.Erasure
import SkewCoframeRigidity.Periods.CutBridge
import SkewCoframeRigidity.Periods.CutWindow
import SkewCoframeRigidity.Periods.GcdDescent
import SkewCoframeRigidity.Periods.ResidueErasure
import SkewCoframeRigidity.Periods.Witness

/-!
# Periodic refinements of coframe exchange: periods, erasure and the cut window

Formalizes `shields-2026-skew-coframe-rigidity.tex`, «Periodic refinements of coframe exchange»
(`sec:periodic-exchange`): `thm:periodic-gcd` (`Periods.PeriodicGcd`, `Periods.PeriodicIff`),
`sc:first-rejecting-row` (`Periods.FirstRejecting`), `sc:componentwise-erasure`
(`Periods.Erasure`) and `sc:coequal-cut-window` (`Periods.CutWindow`), `rem:period-gcd-refinement`
(`Periods.GcdDescent`) and `rem:residue-erasure` (`Periods.ResidueErasure`).
-/
