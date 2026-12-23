-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ToepMixedConv.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ToepMixedConv.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ToepMixedConv.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.ToepMixedFinalLine
import SkewRibbonRecognition.Children.MixedSkewProof
import SkewRibbonRecognition.Completion.ActiveInterface

/-!
# Conversions from the landing statement of an active mixed pair

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:first-response`: the premises of
`MixedPrivateChildrenA` (an `IsPhases` pair and an `ActiveGGAt` entry at the landing chart) give the
`HasPhases` and the fine nonvanishing entry used by `mixed_cleared_input_of_line`.

* `hasPhases_of_isPhases`: `HasPhases` from `IsPhases` at a case-(d) finer.
* `hin_landing`: the numerator-position bound at a denominator input.
* `active_hent`: the fine partial of an active pair is nonzero.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Comparison

attribute [local instance] Classical.propDecidable

noncomputable local instance (priority := 2000) oreAlgTMV {ι : Type*} :
    Algebra ℚ (CoordField ι) := OreLocalization.instAlgebra

variable {L : LandingData} {s t : ℕ}

theorem hasPhases_of_isPhases (hc : L.μ.case = .d) (hph : L.μ.IsPhases (s : ℤ) (t : ℤ)) :
    L.μ.HasPhases (s : ℤ) (t : ℤ) :=
  Or.inr ⟨nonempty_of_mixed L.legal (Or.inr hc), hph⟩

theorem hin_landing (o : OutIn L) (hk : inKind L o = false) :
    0 ≤ (inPos L o : ℤ) - L.δ := by
  rcases o with p | g
  · simp [inKind] at hk
  · have hg := g.2
    simp only [availableCols, Finset.mem_filter, Finset.mem_Ioo] at hg
    have hg0 : (0 : ℤ) ≤ g.val := by omega
    simp only [inPos, Sum.elim_inr, Int.toNat_of_nonneg hg0]
    have hδ : L.δ = (L.μ.width : ℤ) - L.w := rfl
    have : (0 : ℤ) ≤ L.w := by positivity
    omega

theorem active_hent (hc : L.μ.case = .d) (hph : L.μ.HasPhases (s : ℤ) (t : ℤ))
    (σ : Fin (landingRows L).card)
    (hσ : listOf (landingColsMix L s t) (landingRows L).card σ = s)
    (a b : OutsideG L.μ.E L.μ.width)
    (hne : firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inr a) (.inr b) ≠ 0) :
    partialField (inFine L (Sum.inr b))
      (fineMixedF L t L.μ.period.toNat L.δ (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsMix L s t) (landingRows L).card) σ 1 (Sum.inr a)) ≠ 0 := by
  intro h0
  apply hne
  rw [firstMatrix_mixed_fine hc hph σ hσ, h0, map_zero]

end SkewRibbonRecognition
