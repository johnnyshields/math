-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/OrdinaryUniqueBranch.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/OrdinaryUniqueBranch.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/OrdinaryUniqueBranch.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.OrdinaryPairSignBranch

/-!
# The active entry of a numerator row is unique, at a landing of a branch with the current equality

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-pair`: a nonzero `PG` entry
lies on the weight line `p + g = s + r + δ + t`, so for a fixed numerator input there is at most
one active denominator input.

* `firstMatrix_unique_branch`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Comparison

variable {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData} {s t : ℕ}

theorem firstMatrix_unique_branch (hb : BranchCtx n F H χ ψ L) (hcurE : CurrentEq L)
    (hW : L.μ.W.Nonempty) (hc : L.μ.case = .a) (hph : L.μ.IsPhases (s : ℤ) (t : ℤ))
    (σ : Fin (landingRows L).card)
    (p : OutsideP L.μ.E L.μ.width) (g : OutsideG L.μ.E L.μ.width)
    (hline : (p.val.toNat : ℤ) + g.val.toNat = s + L.μ.period.toNat + L.δ + t) :
    ∀ g' : OutsideG L.μ.E L.μ.width, g' ≠ g →
      firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inl p) (.inr g') = 0 := by
  classical
  have hph' : L.μ.HasPhases (s : ℤ) (t : ℤ) := Or.inr ⟨hW, hph⟩
  have Hb := emptyBaselineHyp_of_current (originalMark_of_branch hb) hcurE hc hph'
  obtain ⟨μ, hμ, hfirst⟩ := exists_first_grade L
  have hcur := landingWaveCurrents_of_first Hb μ hfirst
  have hw : 0 ≤ L.μ.width := by positivity
  intro g' hg'
  by_contra hne'
  have l1 := hline
  have l2 := ordinary_landing_PG_line Hb.o hc hph' μ hμ hfirst hcur σ p g' hne'
  apply hg'
  apply Subtype.ext
  obtain ⟨-, -, -, -, -, -, hv1⟩ := ordinary_active_index L hW p g
  obtain ⟨-, -, -, -, -, -, hv2⟩ := ordinary_active_index L hW p g'
  have : (0 : ℤ) ≤ L.μ.width := by positivity
  have e1 : ((g.val.toNat : ℕ) : ℤ) = g.val := Int.toNat_of_nonneg (by omega)
  have e2 : ((g'.val.toNat : ℕ) : ℤ) = g'.val := Int.toNat_of_nonneg (by omega)
  omega

end SkewRibbonRecognition
