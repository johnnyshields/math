/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/RestorationAssemblyR2.lean (cited tensor)
import SkewRestorationTensor.RibbonSpanningHeads
import SkewRestorationTensor.RestorationAssembly

/-!
# The ribbon-outer interface of the assembly, discharged

Formalizes `lem:ribbon` inside the induction of `thm:restoration` (`sec:transfer`): the interface
`RibbonSpanningHeadInclusions` of `RestorationAssembly` is a theorem
(`ribbonSpanningHeadInclusions_proved`, from `ribbon_spanning_head_inclusions`).  A ribbon outer of
any overlap width has at most two varying residues and the restoration conclusion
(`restore_ribbon_all`): width zero by the empty-overlap route, positive width by the head inclusions
of the nonspanning and spanning cases.  `thm:restoration` and `cor:fiber` then hold from the interfaces `NonribbonPrivate` and
`NonribbonNative` (`restoration_of_ribbon_proved` and the headline wrappers).

Sorry-free.
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators

/-- **The spanning case of the head inclusions of `lem:ribbon`**, the interface of the assembly. -/
theorem ribbonSpanningHeadInclusions_proved : RibbonSpanningHeadInclusions :=
  fun hF hH hS hχ hch hp ribbon hw hsp =>
    ribbon_spanning_head_inclusions hF hH hS hχ hch hp ribbon hw hsp

/-- **`lem:ribbon` and the ribbon branch of `thm:restoration`**: for a proper chart whose outer is a
ribbon, at every overlap width, every connected Schur mate has at most two varying residues and the
restoration conclusion holds. -/
theorem restore_ribbon_all {F H : Diagram} {χ : Chart} {p : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1) :
    (diagramVariesSet H p).card ≤ 2 ∧ RestorationConclusion F χ p H :=
  ⟨ribbon_mate_two_slots_of_spanning_case hF hH hS hχ hch hp ribbon
      (fun hw hsp => ribbon_spanning_head_inclusions hF hH hS hχ hch hp ribbon hw hsp),
    restore_ribbon_of_spanning_case hF hH hS hχ hch hp ribbon
      (fun hw hsp => ribbon_spanning_head_inclusions hF hH hS hχ hch hp ribbon hw hsp)⟩

/-- **`thm:restoration`** with the ribbon branch produced: the inputs left are the two nonribbon
interfaces. -/
theorem restoration_of_ribbon_proved {p : ℕ} (hpriv : NonribbonPrivate p) (hnat : NonribbonNative p)
    {F H : Diagram} {χ : Chart} (hχ : χ.IsProperLegal) (hp : χ.period = p)
    (hch : χ.IsChartOf F) (hH : IsConnectedSkew H) (hS : cellSchur H = cellSchur F) :
    RestorationConclusion F χ p H :=
  restoration_of_inputs ribbonSpanningHeadInclusions_proved hpriv hnat hχ hp hch hH hS

/-- The variation bound on every connected Schur mate of the parent of a proper chart, with the
ribbon branch produced. -/
theorem variation_of_ribbon_proved {p : ℕ} (hpriv : NonribbonPrivate p) (hnat : NonribbonNative p)
    {χ : Chart} (hχ : χ.IsProperLegal) (hp : χ.period = p) :
    ∀ H, connectedClass (cellSchur χ.parent) H → (diagramVariesSet H p).card ≤ 2 :=
  variation_of_inputs ribbonSpanningHeadInclusions_proved hpriv hnat hχ hp

/-- **`cor:fiber`** with the ribbon branch produced. -/
theorem fiber_class_eq_of_ribbon_proved {p : ℕ} (hpriv : NonribbonPrivate p)
    (hnat : NonribbonNative p) {χ : Chart} (hχ : χ.IsProperLegal) (hp : χ.period = p)
    (free : ∀ g, g ∣ p → 1 < g → g < p → ¬ HasProperPitch χ.ω.E g) :
    {H | connectedClass (cellSchur χ.parent) H} = fiberClass cellSchur χ.ω (cellSchur χ.D) :=
  fiber_class_eq_of_inputs ribbonSpanningHeadInclusions_proved hpriv hnat hχ hp free

end SkewRestorationTensor
