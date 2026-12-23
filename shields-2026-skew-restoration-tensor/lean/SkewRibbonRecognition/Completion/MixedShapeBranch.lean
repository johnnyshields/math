-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/MixedShapeBranch.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/MixedShapeBranch.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/MixedShapeBranch.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.LandingBranchProducer
import SkewRibbonRecognition.Completion.CurrentEqBranch
import SkewRibbonRecognition.Completion.LandingMates
import SkewRibbonRecognition.Completion.Branches
import SkewRibbonRecognition.Comparison.LandingMixed6Hp
import SkewRibbonRecognition.Comparison.LandingMixedWaveCurrentsDerived

/-!
# `MixedShape` at a mixed landing of a branch context

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:finite-block` (`ph:mixed-finite`): the
field `mixedShape` of the response identities, from the branch context and the current equality
`ph:current`.  The mates come from the branch context (`mates_of_ctx`), the first nonzero grade of
the adjugate difference exists (`exists_first_grade`), the effective currents at that grade are
derived from `CurrentEq` (`landingMixedWaveCurrents_of_first`), and `mixedShape_of_landing''`
closes.  Where the prescribed fiber fails, `CurrentEq` is `currentEq_of_branch`.

* `mixedShape_of_current`, `mixedShape_of_failure`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

variable {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData} {s t : ℕ}

/-- **`MixedShape` at a mixed landing**, from the branch context and `CurrentEq`. -/
theorem mixedShape_of_current (hb : BranchCtx n F H χ ψ L) (hcurE : CurrentEq L)
    (hc : L.μ.case = .d) (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) (σ : Fin (landingRows L).card)
    (hσ : listOf (landingColsMix L s t) (landingRows L).card σ = s) : MixedShape L s t σ := by
  obtain ⟨μ, hμ, hfirst⟩ := exists_first_grade L
  have hM : Mates L.E L.w L.Q := mates_of_ctx hb
  exact mixedShape_of_landing'' hM hc hph σ hσ μ hμ hfirst
    (landingMixedWaveCurrents_of_first hM hc hph hcurE σ hσ μ hfirst)

/-- **`MixedShape` at a mixed landing where the prescribed fiber fails.** -/
theorem mixedShape_of_failure (hb : BranchCtx n F H χ ψ L) (hmf : ¬ MainFiber H χ)
    (hc : L.μ.case = .d) (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) (σ : Fin (landingRows L).card)
    (hσ : listOf (landingColsMix L s t) (landingRows L).card σ = s) : MixedShape L s t σ :=
  mixedShape_of_current hb (currentEq_of_branch hb hmf) hc hph σ hσ

/-- **The field `mixedShape` of the response identities** where the prescribed fiber fails. -/
theorem mixedShape_field_of_failure (hb : BranchCtx n F H χ ψ L) (hmf : ¬ MainFiber H χ)
    (hc : L.μ.case = .d) {s t : ℤ} (hph : L.μ.IsPhases s t) (σ : Fin (landingRows L).card)
    (hσ : listOf (landingColsMix L s.toNat t.toNat) (landingRows L).card σ = s) :
    MixedShape L s.toNat t.toNat σ := by
  have hph0 := hph
  obtain ⟨h1, -, h3, -, -, -⟩ := hph
  have hs : ((s.toNat : ℕ) : ℤ) = s := Int.toNat_of_nonneg (by omega)
  have ht : ((t.toNat : ℕ) : ℤ) = t := Int.toNat_of_nonneg h3
  have hph' : L.μ.HasPhases ((s.toNat : ℕ) : ℤ) ((t.toNat : ℕ) : ℤ) := by
    rw [hs, ht]; exact Or.inr ⟨nonempty_of_mixed L.legal (Or.inr hc), hph0⟩
  exact mixedShape_of_failure hb hmf hc hph' σ (by rw [hσ, hs])

end SkewRibbonRecognition
