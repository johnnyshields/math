-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/RotBaselineProducer.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/RotBaselineProducer.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/RotBaselineProducer.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.LandingBranchProducer
import SkewRibbonRecognition.Completion.WholeRotation
import SkewRibbonRecognition.Comparison.LandingGradient4Phases

/-!
# The baseline hypothesis of the rotated landing

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`: the opposite own field is the
whole rotation of the landing, and its baseline data is the baseline data of the rotated branch
context.

The whole rotation of a branch context is a branch context (`branchCtx_rotate`), the half-turn of
an ordinary `(a)` finer is ordinary `(a)` with phases `(v - t, v - s)` (`isPhases_rotate`), and
`ph:current` is invariant (`currentEq_rotate`).  So `emptyBaselineHyp_of_current` applies to
`L.rotate`.

* `emptyBaselineHyp_rotate_of_current`: `EmptyBaselineHyp L.rotate (v - t) (v - s) ...`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

variable {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData}

/-- **The baseline hypothesis of the rotated landing** from the branch context, the current
equality and the phases `(s, t)` of the finer: it carries the phases `(v - t, v - s)`. -/
noncomputable def emptyBaselineHyp_rotate_of_current (hb : BranchCtx n F H χ ψ L)
    (hcurE : CurrentEq L) (hc : L.μ.case = .a) {s t : ℕ} (hph : L.μ.IsPhases (s : ℤ) (t : ℤ))
    (hW : L.μ.W.Nonempty) :
    EmptyBaselineHyp L.rotate (L.μ.width - t) (L.μ.width - s) L.rotate.μ.period.toNat
      L.rotate.μ.width (natRows L.rotate) (natCols L.rotate (L.μ.width - s))
      (landingQ L.rotate) (baseBeta L.rotate (L.μ.width - t)) (baseTau L.rotate (L.μ.width - t)) := by
  have hl : L.μ.IsLegalNonempty := ⟨L.legal, hW⟩
  have hp := isPhases_rotate hl hph
  have hpr : L.rotate.μ.HasPhases ((L.μ.width - t : ℕ) : ℤ) ((L.μ.width - s : ℕ) : ℤ) := by
    right
    refine ⟨hl.rotate.2, ?_⟩
    have hz : L.μ.widthZ = (L.μ.width : ℤ) := rfl
    have h1 := hph.2.1
    have h2 := hph.2.2.2.1
    have e1 : (((L.μ.width - t : ℕ)) : ℤ) = L.μ.widthZ - t := by
      omega
    have e2 : (((L.μ.width - s : ℕ)) : ℤ) = L.μ.widthZ - s := by
      omega
    rw [e1, e2]; exact hp
  have hcr : L.rotate.μ.case = .a := by
    change L.μ.rotate.case = .a
    rw [MarkedInner.rotate_case, hc]; rfl
  exact emptyBaselineHyp_of_current (originalMark_of_branch (branchCtx_rotate hb))
    ((currentEq_rotate L).mpr hcurE) hcr hpr

end SkewRibbonRecognition
