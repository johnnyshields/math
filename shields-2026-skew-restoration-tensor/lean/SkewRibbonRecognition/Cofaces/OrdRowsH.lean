-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/OrdRowsH.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/OrdRowsH.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/OrdRowsH.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.OrdWordsH
import SkewRibbonRecognition.Cofaces.OrdinaryLandingRows
import SkewRibbonRecognition.Cofaces.OrdinaryBlocks

/-!
# The phases and the protected row of a case-(a) finer, ordinary or empty

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-zero`, `ph:empty-chart`: the
phase inequalities, the slot values of the closed words, `s ∉ X_J` and `r + s ∈ X_J` for the
phases of `HasPhases`.

* `ordinary_phasesH`, `ordinary_slotsH`, `phase_s_notMem_betaXH`, `rowSucc_mem_betaXH`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

section

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ} (hph : μ.HasPhases s t)
include hl hc hph

/-- The phase inequalities. -/
theorem ordinary_phasesH : 0 ≤ s ∧ s ≤ μ.width ∧ 0 ≤ t ∧ t ≤ μ.width := by
  obtain ⟨h1, h2, h3, h4, -⟩ := ordWordsH hl hc hph
  exact ⟨h1, h2, h3, h4⟩

/-- The slot values of the closed words. -/
theorem ordinary_slotsH :
    Xw μ.E s = 0 ∧ Yw μ.E t = 1 ∧ Xw μ.E (μ.period + s) = 1 ∧ Yw μ.E (μ.period + t) = 0 := by
  rcases hph with ⟨hW, hs0, ht0⟩ | ⟨hW, hphi⟩
  · obtain ⟨-, -, -, -, -, -, -, hXr, -, hXs, -, hYr, -, hYt, -⟩ := ordWordsH hl hc (Or.inl ⟨hW, hs0, ht0⟩)
    subst hs0 ht0
    refine ⟨hXs, hYt, ?_, ?_⟩
    · rw [add_zero, hXr]; simp
    · rw [add_zero, hYr]; simp
  · exact ordinary_slots hl hc hphi hW

/-- The phase `s` is not a row of `J`. -/
theorem phase_s_notMem_betaXH : s ∉ betaX μ.E := fun h => by
  have := ((mem_betaX_iff_Xw hl.1.1 s).1 h).2.2
  have := (ordinary_slotsH hl hc hph).1
  omega

/-- The row `r + s` is a row of `J`. -/
theorem rowSucc_mem_betaXH : μ.period + s ∈ betaX μ.E := by
  obtain ⟨hr1, hspan⟩ := period_span hl
  obtain ⟨-, hsv, -, -⟩ := ordinary_phasesH hl hc hph
  obtain ⟨h0, -⟩ := ordinary_phasesH hl hc hph
  exact (mem_betaX_iff_Xw hl.1.1 _).2 ⟨by omega, by omega, (ordinary_slotsH hl hc hph).2.2.1⟩

/-- The column `t` is a column of `J`. -/
theorem ordinary_t_memH' : t ∈ betaY μ.E := by
  obtain ⟨hr1, hspan⟩ := period_span hl
  obtain ⟨-, -, ht0, htv⟩ := ordinary_phasesH hl hc hph
  obtain ⟨-, -, -, -, -, hvr, -⟩ := ordWordsH hl hc hph
  exact (mem_betaY_iff_Yw hl.1.1 t).2 ⟨ht0, by omega, (ordinary_slotsH hl hc hph).2.1⟩

end

end SkewRibbonRecognition
