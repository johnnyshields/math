-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/LandingAssembly.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/LandingAssembly.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/LandingAssembly.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.Landing
import SkewRibbonRecognition.Reduction.LowerLanding
import SkewRibbonRecognition.Reduction.LiteralCase

/-!
# The recognition assembly with the lower landing discharged

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Completion of marked-factor
recognition" (`sec:completion`, proof of `thm:recognition`), with `rt:lower-landing` and the
literal case of `sec:reduction`.

`lowerLanding` proves the proposition `LowerLanding` from `lower_landing`: the source-minimal
charts at the two inners are moved to their own parents by translation, and the permitted whole
rotation of the second chart is recorded by the Boolean of `CommonFiner`.
`ribbonInheritance` proves `RibbonInheritance` from `equal_width_ribbon`, and `literalBranch`
proves `LiteralBranch` from `literal_mainFiber`.  `recognition_of_landing_lowered`
is `recognition_of_landing_probed` without the landing argument, and
`recognition_of_landing_literal` drops the literal branch as well;
`recognition_of_landing_ribbon` drops ribbon inheritance.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonPeriod

/-- A source-minimal chart of `F` is a source-minimal chart of its own parent, which is a translate
of `F`. -/
theorem isSourceMinimal_parent {χ : Chart} {F : Diagram} (h : χ.IsSourceMinimal F) :
    χ.IsSourceMinimal (χ.ω.compose χ.D) ∧ ∃ t, χ.ω.compose χ.D = translate t F := by
  obtain ⟨t, ht⟩ := h.2.1
  have e : χ.ω.compose χ.D = translate (-t) F := by
    change χ.parent = _
    rw [ht, translate_translate, neg_add_cancel, translate_zero]
  refine ⟨?_, -t, e⟩
  rw [e, Chart.isSourceMinimal_translate_iff]
  exact h

/-- **`rt:lower-landing`**, as the proposition consumed by the assembly. -/
theorem lowerLanding : LowerLanding := by
  intro n F H χ ψ h hp _
  by_cases hf : MainFiber H χ
  · exact Or.inl hf
  right
  obtain ⟨η₂, μ, V, V', hη, hV, hV', hs⟩ := lower_landing h hp hf
  obtain ⟨hVm, tV, htV⟩ := isSourceMinimal_parent hV
  obtain ⟨hV'm, tV', htV'⟩ := isSourceMinimal_parent hV'
  refine ⟨⟨μ, V, V', χ.ω.width, hV.1.2.2.2, hV.1.1, hV'.1.1, hs, hVm, hV'm, ?_⟩⟩
  rcases hη with rfl | rfl
  · exact ⟨false, ⟨tV, htV⟩, ⟨tV', htV'⟩, rfl⟩
  · exact ⟨true, ⟨tV, htV⟩, ⟨tV', htV'⟩, rfl⟩

/-- **Ribbon inheritance** (first paragraph of the proof of `thm:recognition`): at equal periods
the second outer is a ribbon and the widths agree. -/
theorem ribbonInheritance : RibbonInheritance := by
  intro n F H χ ψ h hp
  have hew := equal_width_ribbon h.properF h.properH h.minF.2.1 h.minH.2.1 h.schur hp
    (ribbon_interior_empty h.ribbon)
  exact ⟨isRibbon_of_interior_empty h.properH.1 hew.2.2, hew.1⟩

/-- **The literal or rotated inner** (`sec:reduction`, the direct full-mark argument). -/
theorem literalBranch : LiteralBranch := by
  intro n F H χ ψ h hp hlit
  refine literal_mainFiber h hp ?_
  rcases hlit with ⟨t, ht⟩ | ⟨t, ht⟩
  · exact Or.inl ⟨t, by rw [ht]; rfl⟩
  · exact Or.inr ⟨t, by rw [ht]; rfl⟩

/-- `thm:recognition` with the domino probes and the lower landing discharged. -/
theorem recognition_of_landing_lowered (hp : PeriodRigidity) (hr : RibbonInheritance)
    (hl : LiteralBranch) (h2 : Preprocessing) (ho : OrdinaryEmptyBranch) (hm : MixedBranch) :
    Recognition :=
  recognition_of_landing_probed hp hr hl lowerLanding h2 ho hm

/-- `thm:recognition` with the domino probes, the literal branch and the lower landing
discharged. -/
theorem recognition_of_landing_literal (hp : PeriodRigidity) (hr : RibbonInheritance)
    (h2 : Preprocessing) (ho : OrdinaryEmptyBranch) (hm : MixedBranch) : Recognition :=
  recognition_of_landing_lowered hp hr literalBranch h2 ho hm

/-- `thm:recognition` with the domino probes, ribbon inheritance, the literal branch and the lower
landing discharged. -/
theorem recognition_of_landing_ribbon (hp : PeriodRigidity) (h2 : Preprocessing)
    (ho : OrdinaryEmptyBranch) (hm : MixedBranch) : Recognition :=
  recognition_of_landing_literal hp ribbonInheritance h2 ho hm

end SkewRibbonRecognition
