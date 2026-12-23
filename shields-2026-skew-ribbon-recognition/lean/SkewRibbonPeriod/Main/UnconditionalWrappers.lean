-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/UnconditionalWrappers.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Main.PeriodRigidityUnconditional
import SkewRibbonPeriod.Reduction.ExitsAll
import SkewRibbonPeriod.Reduction.CoprimeExit
import SkewRibbonPeriod.Reduction.CoincidentExits
import SkewRibbonPeriod.Reduction.CoincidentCoreChain
import SkewRibbonPeriod.Reduction.CounterpartCorner
import SkewRibbonPeriod.Reduction.BandClassParts
import SkewRibbonPeriod.Reduction.BandSingle
import SkewRibbonPeriod.Main.TwoCoincidentSeam
import SkewRibbonPeriod.Main.CoincidentSeam
import SkewRibbonPeriod.Aligned.AlignedAssembly

/-!
# Binder-free forms of the exit propositions

Formalizes `shields-2026-skew-ribbon-period.tex`, `prop:aligned-reconstruction`,
`prop:noncell-realization`, `cor:integer-exit`, `cor:nonline-outer-exit`, `prop:coprime-exit`,
`prop:zero-remainder`, `prop:two-coincident` and `thm:reduction`.

Each statement is the earlier theorem with its hypothesis-Props (the noncell core lift, aligned
reconstruction, outer-independent minimality, the ribbon classification, the mixed core chart, the
regrouping statements and the coincident inputs) instantiated by the terms proved in this tree.
Only the data of the comparison and the paper's own setting remain as arguments.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

/-- **`prop:noncell-realization`**, the fine composite of the noncell branch, unconditional. -/
theorem noncellComposite_unconditional : NoncellComposite :=
  noncell_composite_of_lift noncellCoreLift

/-- **`prop:noncell-realization`**, unconditional. -/
theorem noncellRealization_unconditional : NoncellRealization :=
  noncell_realization_of_composite noncellComposite_unconditional

/-- **`prop:aligned-reconstruction`**, unconditional. -/
theorem alignedReconstruction : AlignedReconstruction :=
  aligned_reconstruction_of_lift noncellCoreLift

/-- **`cor:integer-exit`**, unconditional. -/
theorem integer_exit_unconditional
    {n : ℕ} (hJ : JLower n) {F H : Diagram} {χ χ' : Chart}
    (hline : ∀ G : Diagram, connectedClass (cellSchur F) G → ¬ HasProperLineInnerChart G)
    (hs : cellSchur F = cellSchur H) (hn : F.card = n)
    (hrib : (χ.D.filter fun x => x + eCell ∈ χ.D) = ∅) (hχ : χ.IsSourceMinimal F)
    (hχ' : χ'.IsSourceMinimal H)
    {k : ℕ} (hk : 2 ≤ k) (hp : χ.period = k * χ'.period) : False :=
  integer_exit alignedReconstruction outerIndependentMinimality hJ hline hs hn hrib hχ hχ' hk hp

/-- **`cor:nonline-outer-exit`**, for any positive or empty fine mark, unconditional. -/
theorem nonline_outer_exit_any_unconditional {n : ℕ} {F H : Diagram} {χ χ' : Chart}
    (c : Comparison n F H χ χ') (hnd : ¬ c.q ∣ c.p) (hk : markKind χ.ω = .distinct)
    (hnl : ¬ IsLine χ.D) : False :=
  nonline_outer_exit_any alignedReconstruction mixedCoreChart regroupMixed c hnd hk hnl

/-- **`cor:nonline-outer-exit`**, unconditional. -/
theorem nonlineOuterExit_unconditional : NonlineOuterExit :=
  nonlineOuterExit alignedReconstruction mixedCoreChart regroupMixed

/-- **`prop:coprime-exit`**, unconditional. -/
theorem coprimeExit_unconditional : CoprimeExit :=
  coprimeExit alignedReconstruction ribbonClassification mixedCoreChart regroupMixed

/-- **`prop:coprime-exit`, ordinary marks**, unconditional. -/
theorem coprime_exit_ord_unconditional {n : ℕ} {F H : Diagram} {χ χ' : Chart}
    (c : Comparison n F H χ χ') (hord : ¬ χ.ω.case.IsMixed) (hord' : ¬ χ'.ω.case.IsMixed)
    (hcop : Nat.Coprime c.p c.q) : False :=
  coprime_exit_ord alignedReconstruction outerIndependentMinimality regroupOrd
    ribbonPeriodAgreement' c hord hord' hcop

/-- **`prop:zero-remainder`** (ii), unconditional. -/
theorem zeroRemainderOneEmpty_unconditional : ZeroRemainderOneEmpty :=
  zeroRemainderOneEmpty ribbonClassification alignedReconstruction

/-- **`prop:zero-remainder`** (i), unconditional. -/
theorem zeroRemainderLines_unconditional : ZeroRemainderLines :=
  zeroRemainderLines ribbonClassification alignedReconstruction

/-- The counterpart ribbon-line input, unconditional. -/
theorem counterpartRibbonLineTwo_unconditional : CounterpartRibbonLineTwo :=
  counterpartRibbonLineTwo_of ribbonClassification alignedReconstruction

/-- The coincident band class, unconditional. -/
theorem coincidentBandClass_unconditional : CoincidentBandClass :=
  coincidentBandClass_of_parts bandSingleComponent
    (indicatorWhole_of_seam
      (indicatorSeamEquality_of_parts counterpartRibbonLineTwo_unconditional
        counterpartHeightsOne counterpartBandSingleOne counterpartShiftOne))

/-- The coincident marked class, unconditional. -/
theorem coincidentMarkedClass_unconditional : CoincidentMarkedClass :=
  coincidentMarkedClass_of_bandClass coincidentBandClass_unconditional

/-- The coincident clock equations, unconditional. -/
theorem coincidentClock_unconditional : CoincidentClock :=
  coincidentClock_of_charge
    (coincidentCounterpartCharge_of_two
      (counterpartLineOuterTwo_of counterpartRibbonLineTwo_unconditional))

/-- The two coincident entry statement, unconditional. -/
theorem twoCoincidentEntry_unconditional : TwoCoincidentEntryStatement :=
  twoCoincidentEntry_of_parts (twoCoincidentSplit_of_line (twoCoincidentLine ribbonClassification))
    coincidentCoreChain coincidentMarkedClass_unconditional coincidentClock_unconditional

/-- The one coincident entry statement after the outer reduction, unconditional. -/
theorem coincidentEntryOfRibbon_unconditional : CoincidentEntryOfRibbon :=
  coincidentEntryOfRibbon_of_parts
    (oneCoincidentFrame_of_line (oneCoincidentLine ribbonClassification))
    coincidentCoreChain coincidentMarkedClass_unconditional coincidentClock_unconditional

/-- **`prop:two-coincident`**, unconditional. -/
theorem two_coincident_exit_unconditional : TwoCoincidentExit :=
  two_coincident_exit_of_sync alignedReconstruction twoCoincidentEntry_unconditional
    clockSynchronization

/-- **`prop:one-coincident`**, unconditional. -/
theorem one_coincident_exit_unconditional : OneCoincidentExit :=
  one_coincident_exit_of_sync
    (coincidentEntry_of_ribbon alignedReconstruction mixedCoreChart regroupMixed
      coincidentEntryOfRibbon_unconditional) clockSynchronization

/-- **`thm:reduction`**, unconditional: every strict-period original comparison satisfies the hard
domain. -/
theorem reduction_unconditional {n : ℕ} {F H : Diagram} {χ χ' : Chart}
    (c : Comparison n F H χ χ') : HardDomain c :=
  reduction alignedReconstruction outerIndependentMinimality coprimeExit_unconditional
    (emptyExit ribbonClassification) zeroRemainderOneEmpty_unconditional
    zeroRemainderLines_unconditional two_coincident_exit_unconditional
    one_coincident_exit_unconditional nonlineOuterExit_unconditional
    (lineEntry mixedCoreChart) c

/-- **`thm:main`** through the two-coincident route, unconditional. -/
theorem period_rigidity_two_coincident_unconditional
    {n : ℕ} {F H : Diagram} {χ χ' : Chart} (hJ : JointBelow n)
    (hline : ∀ G : Diagram, connectedClass (cellSchur F) G → ¬ HasProperLineInnerChart G)
    (hs : cellSchur F = cellSchur H) (hn : F.card = n)
    (hF : χ.IsSourceMinimal F) (hH : χ'.IsSourceMinimal H)
    (hpq : χ'.period ≤ χ.period) (hD : interior χ.D = ∅) :
    χ.period = χ'.period :=
  period_rigidity_two_coincident ribbonClassification noncellCoreLift
    (oneCoincidentLine ribbonClassification) counterpartBandSingleOne counterpartShiftOne
    clockSynchronization capWindowFilter hJ hline hs hn hF hH hpq hD

end SkewRibbonPeriod
