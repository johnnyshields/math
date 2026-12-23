/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Aligned.LiftSection.SubstituteSource
import SkewRibbonPeriod.Core.CoreFull

/-!
# The literal-composite source for a zero-free source parent

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`, `prop:core-full`, `prop:class-quotient`).

When the coarse parent is zero-free, `prop:core-full` gives its class full source-minimal fibers
at the current area from `JointBelow n`, so `substituteSource_of_fullFibers` applies.
`SubstituteSourceZeroed` is the substitute-source statement for a parent that is not zero-free;
`substituteSource_of_zeroed` derives `SubstituteSource` from it.

**Differs from the paper's route.**  The paper never asks for full fibers of a class with common
betas at the current area; it quotients the zero-free core class and reattaches the common betas
through the section lists.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

/-- **The substitute source for a parent with common betas** (statement). -/
def SubstituteSourceZeroed : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ χ' : Chart) (k b u : ℕ) (P L : Lambda) (R : ℕ+),
    AlignedSetting n F H χ' → FullImageHyp F H χ χ' k b u → (R : ℕ) = k + b →
    FullImageData χ χ' u P L R → ¬ DistinctPhases χ'.ω → NoncellInterior χ' → u = 0 →
    ¬ ZeroFreeDiagram χ.parent →
    ∃ J : Diagram, IsConnectedSkew J ∧ span J = R ∧
      cellSchur χ.ω.E = cellSchur (χ'.ω.compose J)

/-- **A zero-free coarse parent has full fibers at the current area.** -/
theorem fullFibers_of_zeroFree_parent {n : ℕ} (hJ : JointBelow n) {χ : Chart}
    (hχ : χ.IsProperLegal) (hcard : χ.parent.card = n) (hz : ZeroFreeDiagram χ.parent) :
    FullFibers (cellSchur χ.parent) := by
  have hroot : HasProperChart χ.parent := ⟨χ, hχ, ⟨0, (translate_zero).symm⟩⟩
  have hSc : IsConnectedSkew χ.parent := connected_of_chart_parent hχ
  rcases core_full (by rw [hcard]; exact hJ) hz with ⟨hno, -⟩ | ⟨-, h⟩
  · exact absurd hroot hno
  · exact fullFibers_of_fullFiberClass hSc h hroot

/-- **The substitute source reduces to a parent with common betas.** -/
theorem substituteSource_of_zeroed (hZ : SubstituteSourceZeroed) : SubstituteSource := by
  intro n F H χ χ' k b u P L R hset hyp hR hdata hdist hnc hu
  by_cases hz : ZeroFreeDiagram χ.parent
  · obtain ⟨hJ, -, hn, -⟩ := hset
    obtain ⟨hχ, hχ', hF, hH, hs, -, -, hk, hp, hw, hu', hbk, -⟩ := hyp
    have hJB : JointBelow n := hJ.toJointBelow
    have hpar : ∀ {X : Diagram} {φ : Chart}, φ.IsChartOf X →
        cellSchur φ.parent = cellSchur X := by
      intro X φ hφ
      obtain ⟨t, rfl⟩ := hφ
      rw [cellSchur_translate]
    have hcardF : χ.parent.card = n := by
      obtain ⟨t, ht⟩ := hF
      have h1 := congrArg Finset.card ht
      rw [SkewGluing.card_translate] at h1
      omega
    have hfull : FullFibers (cellSchur χ.parent) :=
      fullFibers_of_zeroFree_parent hJB hχ hcardF hz
    have hq0 : 0 < χ'.period := hχ'.2.2.2.period_pos
    obtain ⟨J, hJc, hJs, hSch⟩ := class_quotient hJB hχ hχ' hcardF.le
      (by rw [hpar hF, hpar hH]; exact hs) hfull hk hp hbk (by
        rw [hw]
        rw [hu', hu]
        push_cast
        rw [Int.toNat_of_nonneg hq0.le])
    exact ⟨J, hJc, by rw [hJs, ← hR], hSch⟩
  · exact hZ n F H χ χ' k b u P L R hset hyp hR hdata hdist hnc hu hz

/-- **`prop:noncell-realization`, empty-mark branch**, from the substitute source for a parent
with common betas. -/
theorem emptyNoncellRealization_of_zeroed (hZ : SubstituteSourceZeroed) :
    EmptyNoncellRealization :=
  emptyNoncellRealization_of_substitute (substituteSource_of_zeroed hZ)

end SkewRibbonPeriod
