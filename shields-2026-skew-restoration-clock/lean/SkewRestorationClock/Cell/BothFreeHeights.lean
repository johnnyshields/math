/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.CrossFree
import SkewRestorationClock.Cell.FreeStopHeights
import SkewRestorationClock.Cell.CopyEnds

/-!
# Both end heads free force height one at both ends of the outer

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`): in the cell setting a first and a last internal head of the mate that no large
interval covers give `H_D(1) = H_D(M' - 1) = 1` on the outer of the chart source.  The two cuts of
a free head (`freeHeadCuts_of_cells`) feed `free_heads_heights`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Domino
  SkewRestorationClock.Ribbon SkewRestorationClock.Windows SkewRestorationClock.Words
  SkewRestorationClock.Grid SkewRestorationClock.Strip SkewRestorationClock.Compensation Matrix
  PowerSeries

/-- **Both end heads free imply `H_D(1) = H_D(M' - 1) = 1`.** -/
theorem both_free_heights {r kk p w M' : ℕ} {P₁ P₂ : Profile (r + 1)} (K : Profile kk)
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hM : span χ.D = M' + 1) (hM1 : 1 ≤ M')
    (hsK : Prof.span K = p + w)
    (hini : ∀ j, j < p → wordX P₂.cells j = wordX K.cells j ∧ wordY P₂.cells j = wordY K.cells j)
    (hterm : ∀ c, c < p → wordX P₂.cells (Prof.span P₂ - c) = wordX K.cells (p + w - c) ∧
      wordY P₂.cells (Prof.span P₂ - c) = wordY K.cells (p + w - c))
    (hcells : ∀ A B, IsPosComp (profRows P₂, profCols P₂) A B → p ≤ B - A → B = A + (p + w))
    (hKwin : ∀ g, IsPosComp (profRows P₂, profCols P₂) g (g + (p + w)) →
      (∀ x, 1 ≤ x → x ≤ p + w → (g + x ∈ profCols P₂ ↔ x ∈ profCols K)) ∧
        (∀ x, x < p + w → (g + x ∈ profRows P₂ ↔ x ∈ profRows K)))
    (hf1 : ¬ CoverHead P₂ p w 1) (hfM : ¬ CoverHead P₂ p w M') :
    heightB χ.D 1 = 1 ∧ heightB χ.D (M' - 1) = 1 := by
  have hfc := freeHeadCuts_of_cells K hS hχ hch hper hwid hM hsK hini hterm hcells hKwin
  have hspan : Prof.span P₂ = Prof.span P₁ := span_eq_of_schur_eq' P₂ P₁ hS.symm
  have cR : IsCut (castBoard P₂ hspan) (p + (w + 1)) := by
    have := (isCut_cast hspan (Prof.properPaddedInverse P₂) _).2 ((hfc 1 (by omega) hf1).2)
    rwa [one_mul] at this
  have cL : IsCut (castBoard P₂ hspan) ((span χ.D - 1) * p) := by
    have := (isCut_cast hspan (Prof.properPaddedInverse P₂) _).2 ((hfc M' (by omega) hfM).1)
    rwa [hM, Nat.add_sub_cancel]
  obtain ⟨hh1, hh⟩ := free_heads_heights ⟨hχ, hper⟩ hch P₁ P₂ 0
    (SkewGluing.translate_zero).symm hS hspan (by rw [hwid]; exact cR) cL
  rw [hM] at hh
  exact ⟨hh1, by rwa [show M' + 1 - 2 = M' - 1 by omega] at hh⟩

end SkewRestorationClock.Cell
