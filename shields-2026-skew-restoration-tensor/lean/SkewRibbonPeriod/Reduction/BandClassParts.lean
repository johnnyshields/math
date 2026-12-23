-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/BandClassParts.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/BandClassParts.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/BandClassParts.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.CounterpartCorner
import SkewRibbonPeriod.Reduction.ReductionLift
import SkewRibbonPeriod.Reduction.SeamBands
import SkewRibbonPeriod.Reduction.RibbonSeam

/-!
# The band class from one component per band and a whole indicator

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:mark-pair`, `lem:one-coincident-entry`): "Each marked band is one actual
connected span-`u` component on both sides ... Choose any class that occurs.  Its indicator has a
cut, so it is the whole column.  Therefore that class occupies every internal position on both
sides."

`CoincidentBandClass` splits into its two halves, each named:

* `BandSingleComponent`, the geometric half: every internal band of the coincident source carries
  exactly one component ("Each such band is consequently one connected actual proper component
  `B_i` of span `u`");
* `IndicatorWhole`, the analytic half: a class carried by some internal band is carried by every
  internal band ("Its indicator has a cut, so it is the whole column").

`coincidentBandClass_of_parts` assembles `CoincidentBandClass` from the two, with the nonempty
bands of `coincident_bands_nonempty`.  The proved ingredients of `IndicatorWhole` are the weighted
seam polynomial with one port ratio per band (`det_borderMatV`), its class specialization
(`seam_class_specialize`) to the indicator seam sum, which is the signed Schur function of the
indicator ribbon (`cellSchur_ribbon_seam`), and the common axis of coprime charts on Schur-equal
ribbons (`coprime_charts_axis`).  Not formalized: the identification of the top component of the
actual source with `borderMatV` when the band blocks have different sizes, and the coprime charts
of the two indicator ribbons.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

/-- **One component per band** (`app:coincident`, "Each such band is consequently one connected
actual proper component `B_i` of span `u`"). -/
def BandSingleComponent : Prop :=
  ∀ {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ') (S : Diagram) (χS : Chart)
    (A B g u m j k L r : ℕ), ¬ c.q ∣ c.p → CoincidentCase c →
    CoincidentSource c S χS A B g u m j k L r →
      ∀ i, 1 ≤ i → i < L → ∀ C ∈ bandComponents S g u i, ∀ C' ∈ bandComponents S g u i, C = C'

/-- **The indicator of an occurring class is whole** (`lem:mark-pair`, `lem:one-coincident-entry`,
"Choose any class that occurs.  Its indicator has a cut, so it is the whole column"): a Schur class
carried by a component of one internal band is carried by a component of every internal band. -/
def IndicatorWhole : Prop :=
  ∀ {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ') (S : Diagram) (χS : Chart)
    (A B g u m j k L r : ℕ), ¬ c.q ∣ c.p → CoincidentCase c →
    CoincidentSource c S χS A B g u m j k L r → ∀ φ : Lambda,
      (∃ i, 1 ≤ i ∧ i < L ∧ ∃ C ∈ bandComponents S g u i, cellSchur C = φ) →
        ∀ i, 1 ≤ i → i < L → ∃ C ∈ bandComponents S g u i, cellSchur C = φ

/-- **`CoincidentBandClass` from its two halves.** -/
theorem coincidentBandClass_of_parts (h1 : BandSingleComponent) (hW : IndicatorWhole) :
    CoincidentBandClass := by
  intro n F H χ χ' c S χS A B g u m j k L r hnd hcase hS
  by_cases hL : 1 < L
  · obtain ⟨C₀, hC₀⟩ := coincident_bands_nonempty coincidentCoreChain c hnd hcase hS le_rfl hL
    refine ⟨cellSchur C₀, fun i hi1 hiL C hC => ?_⟩
    obtain ⟨C', hC', he⟩ :=
      hW c S χS A B g u m j k L r hnd hcase hS _ ⟨1, le_rfl, hL, C₀, hC₀, rfl⟩ i hi1 hiL
    rw [h1 c S χS A B g u m j k L r hnd hcase hS i hi1 hiL C hC C' hC', he]
  · exact ⟨0, fun i hi1 hiL => absurd (lt_of_le_of_lt hi1 hiL) hL⟩

/-- **`thm:reduction`**, with the band class split into one component per band and the whole
indicator, and aligned reconstruction reduced to the noncell core lift. -/
theorem reduction_of_lift_band_parts (hLift : NoncellCoreLift) (hRC : RibbonClassification)
    (hEmp : EmptyExit) (hZ1 : ZeroRemainderOneEmpty) (hZ2 : ZeroRemainderLines)
    (hF : OneCoincidentFrame) (hT : TwoCoincidentSplit) (h1 : BandSingleComponent)
    (hW : IndicatorWhole) (hR : CounterpartRibbonLineTwo) (hSync : ClockSynchronization)
    {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ') : HardDomain c :=
  reduction_of_lift_ribbon_line_two hLift hRC hEmp hZ1 hZ2 hF hT
    (coincidentBandClass_of_parts h1 hW) hR hSync c

end SkewRibbonPeriod
