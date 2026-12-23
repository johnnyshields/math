-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveFinal.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveFinal.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveFinal.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.LiftSection.PositiveInnerCalibration
import SkewRibbonPeriod.Aligned.LiftSection.PhaseClosureAssemble
import SkewRibbonPeriod.Aligned.LiftSection.EmptyRealization

/-!
# The positive branch and the core lift, with every remaining input named

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`).  The positive-mark branch follows from the ordinary-(a)
branch `PositiveNoncellRealizationA` (`PositiveCaseBReduction`, the antitransposition of a
case-(b) comparison), which follows from `PositivePhasedLists`, `PositiveEndWindows` and
`PositiveCalibrationStatementU`; `PositivePhasedLists` follows from the unconditional
`positiveResidueLists_ab` and `PhaseIsMarkPhase`.  The empty branch is unconditional.

Sorry-free.
-/

namespace SkewRibbonPeriod

open PowerSeries SkewGluing SkewMarkedFactor MvPolynomial

/-- **The phase of the residue quotient is the phase of the mark.** -/
def PhaseIsMarkPhase : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ χ' : Chart) (k b u : ℕ) (P L : Lambda) (R : ℕ+),
    AlignedSetting n F H χ' → FullImageHyp F H χ χ' k b u → (R : ℕ) = k + b →
    FullImageData χ χ' u P L R → ¬ DistinctPhases χ'.ω → NoncellInterior χ' → 0 < u →
    χ'.ω.case = .a → ∀ (τ : ℕ) (J : Diagram),
      PositivePhaseData χ.ω.E χ'.period.toNat u R τ J → χ'.ω.IsPhases τ τ

/-- **The case-(b) reduction**: the positive branch follows from its ordinary-(a) part, by
antitransposing the whole comparison. -/
def PositiveCaseBReduction : Prop :=
  PositiveNoncellRealizationA → PositiveNoncellRealization

/-- The offset residue identities with the phase of the mark. -/
theorem positivePhasedLists_of_phase (hφ : PhaseIsMarkPhase) : PositivePhasedLists := by
  unfold PhaseIsMarkPhase at hφ
  intro n F H χ χ' k b u P L R hset hyp hR hdata hdist hnc hu hca
  obtain ⟨τ, J, h⟩ := positiveResidueLists_ab n F H χ χ' k b u P L R hset hyp hR hdata hdist hnc hu
  exact ⟨τ, J, h, hφ n F H χ χ' k b u P L R hset hyp hR hdata hdist hnc hu hca τ J h⟩

/-- **The positive-mark branch**, from the named inputs. -/
theorem positiveNoncellRealization_final (hφ : PhaseIsMarkPhase) (hW : PositiveEndWindows)
    (hC : PositiveCalibrationStatementU) (hB : PositiveCaseBReduction) :
    PositiveNoncellRealization :=
  hB (positiveNoncellRealizationA_of_calibrationU (positivePhasedLists_of_phase hφ) hW hC)

/-- **The core lift**, from the named inputs of the positive branch. -/
theorem noncellCoreLift_final (hφ : PhaseIsMarkPhase) (hW : PositiveEndWindows)
    (hC : PositiveCalibrationStatementU) (hB : PositiveCaseBReduction) : NoncellCoreLift :=
  noncellCoreLift_of_branches emptyNoncellRealization
    (positiveNoncellRealization_final hφ hW hC hB)

end SkewRibbonPeriod
