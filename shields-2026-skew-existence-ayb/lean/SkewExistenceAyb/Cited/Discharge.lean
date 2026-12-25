/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.HeadlineProofs
import SkewExistenceAyb.Classification.Necessity
import SkewExistenceAyb.Induction.Absolute
import SkewExistenceAyb.Induction.Literal
import SkewExistenceAyb.Induction.Nine
import SkewExistenceAyb.Induction.OppositeMixed
import SkewExistenceAyb.Induction.CoprimeAssembly
import SkewExistenceAyb.Induction.Templates
import SkewExistenceAyb.Induction.Cited
import SkewExistenceAyb.Induction.Consequences

/-!
# The cited companion statements

The statements of `skew-restoration-clock` that `shields-2026-skew-existence-ayb.tex` cites are
proved here from the companion theorems, and the reductions that take them as hypotheses are
restated without them.
-/

namespace SkewExistenceAyb.Cited

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification
  SkewExistenceAyb.Induction

/-! ### The cited statements -/

/-- Fixed-mark faithfulness. -/
theorem faithfulComposition : FaithfulCompositionStatement :=
  SkewRestorationClock.faithfulComposition

/-- The fixed-inner mark atlas. -/
theorem fixedInnerMark : FixedInnerMarkStatement :=
  fun h h' hE hq => SkewRestorationClock.legal_fixedInner_cases h h' hE hq

/-- Reconstruction at a given pitch. -/
theorem pitch : PitchStatement :=
  SkewRestorationClock.thm_pitch

/-- The prescribed marked fiber theorem. -/
theorem prescribedFiber : PrescribedFiberStatement :=
  SkewRestorationClock.thm_fiber

/-! ### The reductions without the cited hypotheses -/

/-- The common outer for mixed marks (`subsec:relocation`). -/
theorem mixedCommonOuter : MixedCommonOuterStatement :=
  mixedCommonOuter_of fixedInnerMark faithfulComposition

/-- The opposite mixed case (`subsec:relocation`). -/
theorem oppositeMixed : OppositeMixedStatement :=
  oppositeMixed_of mixedCommonOuter

/-- The case of `subsec:relocation` recorded as `NineStatement`. -/
theorem nine : NineStatement :=
  nine_of mixedCommonOuter

/-- The coprime mixed case (`subsec:relocation`). -/
theorem mixedCoprime (N : ℕ) : MixedCoprimeStatement N :=
  mixedCoprime_of mixedCommonOuter oppositeMixed nine N

/-- The relocation claim (`subsec:relocation`). -/
theorem relocation (N : ℕ) : RelocationStatement N :=
  relocationStatement_of_cited fixedInnerMark faithfulComposition N

/-- The two properties of a template of largest pitch in `lem:maximal`. -/
theorem maximalTemplate (N : ℕ) : MaximalTemplateStatement N :=
  maximalTemplate_of pitch fixedInnerMark faithfulComposition prescribedFiber N

/-- `lem:maximal`: the lag and divisibility clauses (`MaximalPitchStatement`). -/
theorem maximalPitch (N : ℕ) : MaximalPitchStatement N :=
  maximalPitch_of_cited pitch fixedInnerMark faithfulComposition prescribedFiber N

/-- The literal cases of `subsec:absolute`. -/
theorem literalPhases (N : ℕ) : LiteralPhasesStatement N :=
  literalPhases_of mixedCommonOuter (maximalPitch N)

/-- `lem:losses`. -/
theorem losses (N : ℕ) : LossesStatement N :=
  lossesStatement_of_cited pitch fixedInnerMark faithfulComposition prescribedFiber N

/-- `E_{<N}` from `F_{<N}`. -/
theorem orientedBelow {N : ℕ} (hF : FirstMarkBelow N) : OrientedBelow N :=
  orientedBelow_of_firstMarkBelow (maximalPitch N) hF

/-- `lem:port-quotient`, first assertion, for two charts in the same reading. -/
theorem cellSchur_outer_eq {χ χ' : Chart} {F G : Diagram} (hχ : χ.IsProperLegal)
    (hχ' : χ'.IsProperLegal) (hω : χ'.ω = χ.ω) (hF : χ.IsChartOf F) (hG : χ'.IsChartOf G)
    (h : cellSchur F = cellSchur G) : cellSchur χ.D = cellSchur χ'.D :=
  Induction.cellSchur_outer_eq faithfulComposition hχ hχ' hω hF hG h

/-- `lem:port-quotient` for two charts in the same reading with coequal parents. -/
theorem portQuotient {χ χ' : Chart} {F G : Diagram} (hF : IsConnectedSkew F)
    (hG : IsConnectedSkew G) (hχ : χ.IsProperLegal) (hχ' : χ'.IsProperLegal) (hω : χ'.ω = χ.ω)
    (chF : χ.IsChartOf F) (chG : χ'.IsChartOf G) (h : cellSchur F = cellSchur G) {f : ℕ}
    (hf : χ.period = f) (f0 : f ≠ 0) :
    cellSchur χ.D = cellSchur χ'.D ∧ ∃ S : PowerSeries HField,
      PowerSeries.constantCoeff S = 1 ∧
      (∀ k < span F, uA hG k
        = PowerSeries.coeff k (PowerSeries.expand f f0 S * PowerSeries.mk (uA hF))) ∧
      ∀ τ, (∀ j < τ, uA hχ.1 j = uA hχ'.1 j) → uA hχ.1 τ ≠ uA hχ'.1 τ →
        (∀ j, 0 < j → j < τ → PowerSeries.coeff j S = 0) ∧ PowerSeries.coeff τ S ≠ 0 :=
  portQuotient_of_charts pitch faithfulComposition hF hG hχ hχ' hω chF chG h hf f0

/-- A nonrotation pair has a common template once one member has a proper chart. -/
theorem exists_commonTemplate {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (h : cellSchur A = cellSchur B) (hχ : ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf A) :
    ∃ (T : Diagram) (_ : IsConnectedSkew T) (f : ℕ), (T = B ∨ T = rotate B) ∧ 2 ≤ f ∧
      f ≤ span A / 2 ∧ CommonTemplate f A T :=
  Induction.exists_commonTemplate pitch prescribedFiber hA hB h hχ

/-- The presentations of two Schur-equal connected diagrams, from `thm:first-mark`. -/
theorem exists_presentations_of_cellSchur_eq (hFM : FirstMarkStatement) {F G : Diagram}
    (hF : IsConnectedSkew F) (hG : IsConnectedSkew G) (hs : cellSchur F = cellSchur G) :
    ∃ P Q : Classification.Presentation, P.IsLegal ∧ P.Related Q ∧ P.Presents F ∧ Q.Presents G :=
  Classification.exists_presentations_of_cellSchur_eq hFM prescribedFiber hF hG hs

/-- `thm:connected`(i), from `thm:first-mark`. -/
theorem connectedPresentation (hFM : FirstMarkStatement) : ConnectedPresentationStatement :=
  connectedPresentation_of hFM prescribedFiber

/-! ### `sec:consequences`: the headline results from the seven cases -/

/-- `thm:first-mark` and `thm:oriented` at every span, from the seven cases. -/
theorem firstMark_and_oriented (c1 : FullBothStatement) (c2 : FullShortStatement)
    (c3 : FullOppositeStatement) (c4 : ShorterNoDropStatement) (c5 : ShorterDropStatement)
    (c6 : LaterGriddedStatement) (c7 : LaterSmallLagStatement) :
    ∀ N, FirstMarkAt N ∧ OrientedAt N :=
  Induction.firstMark_and_oriented pitch fixedInnerMark faithfulComposition prescribedFiber
    c1 c2 c3 c4 c5 c6 c7

/-- `thm:first-mark`, from the seven cases. -/
theorem firstMarkStatement_of_cases (c1 : FullBothStatement) (c2 : FullShortStatement)
    (c3 : FullOppositeStatement) (c4 : ShorterNoDropStatement) (c5 : ShorterDropStatement)
    (c6 : LaterGriddedStatement) (c7 : LaterSmallLagStatement) : FirstMarkStatement :=
  Induction.firstMarkStatement_of_cases pitch fixedInnerMark faithfulComposition prescribedFiber
    c1 c2 c3 c4 c5 c6 c7

/-- `thm:connected`(i), from the seven cases. -/
theorem connectedPresentation_of_cases (c1 : FullBothStatement) (c2 : FullShortStatement)
    (c3 : FullOppositeStatement) (c4 : ShorterNoDropStatement) (c5 : ShorterDropStatement)
    (c6 : LaterGriddedStatement) (c7 : LaterSmallLagStatement) : ConnectedPresentationStatement :=
  connectedPresentation (firstMarkStatement_of_cases c1 c2 c3 c4 c5 c6 c7)

end SkewExistenceAyb.Cited

#print axioms SkewExistenceAyb.Cited.faithfulComposition
#print axioms SkewExistenceAyb.Cited.fixedInnerMark
#print axioms SkewExistenceAyb.Cited.pitch
#print axioms SkewExistenceAyb.Cited.prescribedFiber
#print axioms SkewExistenceAyb.Cited.relocation
#print axioms SkewExistenceAyb.Cited.mixedCoprime
#print axioms SkewExistenceAyb.Cited.losses
#print axioms SkewExistenceAyb.Cited.connectedPresentation
#print axioms SkewExistenceAyb.Cited.mixedCommonOuter
#print axioms SkewExistenceAyb.Cited.exists_commonTemplate
#print axioms SkewExistenceAyb.Cited.exists_presentations_of_cellSchur_eq
#print axioms SkewExistenceAyb.Cited.orientedBelow
#print axioms SkewExistenceAyb.Cited.maximalTemplate
#print axioms SkewExistenceAyb.Cited.maximalPitch
#print axioms SkewExistenceAyb.Cited.literalPhases
#print axioms SkewExistenceAyb.Cited.cellSchur_outer_eq
#print axioms SkewExistenceAyb.Cited.portQuotient
#print axioms SkewExistenceAyb.Induction.port_quotient
#print axioms SkewExistenceAyb.Cited.firstMark_and_oriented
#print axioms SkewExistenceAyb.Cited.firstMarkStatement_of_cases
#print axioms SkewExistenceAyb.Cited.connectedPresentation_of_cases
