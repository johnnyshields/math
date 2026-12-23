-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/CoincidentSeam.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/CoincidentSeam.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/CoincidentSeam.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.TwoCoincidentSeam
import SkewRibbonPeriod.Reduction.One.BandSingleOne
import SkewRibbonPeriod.Reduction.OneClauses.OneCoincidentProof
import SkewRibbonPeriod.Coincident.Clock.PrivateProof
import SkewRibbonPeriod.Coincident.Entry.Reader

/-!
# Period rigidity with the coincident inputs discharged

Formalizes `shields-2026-skew-ribbon-period.tex`, `thm:main` and its proof in section "Finite
synchronization and the legal gcd chart" (`sec:fold`, "Completion of period rigidity"), together
with `app:coincident`: `lem:mark-pair`, `lem:one-coincident-entry`, `prop:two-coincident` and
`prop:one-coincident`.

`period_rigidity_coincident` is `period_rigidity_two_coincident` with the one-coincident inputs
proved as well: the coincident-side outer is a line (`oneCoincidentLine`), and the wide counterpart
has one span-`u` component per internal band (`counterpartBandSingleOne`) and is invariant under its
period vector (`counterpartShiftOne`).  The remaining inputs are the noncell core lift, the clock
synchronization of `lem:coincident-reader` and the cap window filter of `prop:clocks`;
`period_rigidity_clock` also discharges the clock synchronization (`clockSynchronization`), which
gives `lem:coincident-reader` (`coincidentReader`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

/-- **`thm:main`** with every coincident input proved. -/
theorem period_rigidity_coincident (hRC : RibbonClassification) (hNL : NoncellCoreLift)
    (hSync : ClockSynchronization) (hCW : CapWindowFilter)
    {n : ℕ} {F H : Diagram} {χ χ' : Chart} (hJ : JointBelow n)
    (hline : ∀ G : Diagram, connectedClass (cellSchur F) G → ¬ HasProperLineInnerChart G)
    (hs : cellSchur F = cellSchur H) (hn : F.card = n)
    (hF : χ.IsSourceMinimal F) (hH : χ'.IsSourceMinimal H)
    (hpq : χ'.period ≤ χ.period) (hD : interior χ.D = ∅) :
    χ.period = χ'.period :=
  period_rigidity_two_coincident hRC hNL (oneCoincidentLine hRC) counterpartBandSingleOne
    counterpartShiftOne hSync hCW hJ hline hs hn hF hH hpq hD

/-- **`lem:coincident-reader`.**  The original counterpart supplies none of the three clock equations
on the coincident source. -/
theorem coincidentReader : CoincidentReaderStatement :=
  coincidentReader_of_sync clockSynchronization

/-- **`thm:main`** with every coincident input and the clock synchronization proved. -/
theorem period_rigidity_clock (hRC : RibbonClassification) (hNL : NoncellCoreLift)
    (hCW : CapWindowFilter)
    {n : ℕ} {F H : Diagram} {χ χ' : Chart} (hJ : JointBelow n)
    (hline : ∀ G : Diagram, connectedClass (cellSchur F) G → ¬ HasProperLineInnerChart G)
    (hs : cellSchur F = cellSchur H) (hn : F.card = n)
    (hF : χ.IsSourceMinimal F) (hH : χ'.IsSourceMinimal H)
    (hpq : χ'.period ≤ χ.period) (hD : interior χ.D = ∅) :
    χ.period = χ'.period :=
  period_rigidity_coincident hRC hNL clockSynchronization hCW hJ hline hs hn hF hH hpq hD

end SkewRibbonPeriod
