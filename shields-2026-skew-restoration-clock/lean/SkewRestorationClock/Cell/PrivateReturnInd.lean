/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.PrivateCellCalibration
import SkewRestorationClock.Cell.PropAdmissionInd

/-!
# `lem:private-return` in the cell setting from `PropAdmissionInd`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`) in the setting of `sec:cell`, with the legal marks of `prop:admission` supplied
by `PropAdmissionInd` (the induction hypothesis of `thm:pitch` below the area of the source).

`adm_of_propAdmissionInd`: the marks on the occurrence cells of a mate whose large components are all
cells: at width zero the horizontal empty mark, at positive width `PropAdmissionInd`.

`privateReturnFinal_of_cells_ind`, `privateReturnFinalW_of_cells_ind`: the conclusions of
`privateReturnFinal_of_cells`, `privateReturnFinalW_of_cells` with the hypothesis on the marks replaced by
`PropAdmissionInd` and the induction hypothesis `ThmPitchAt m` for `m` below the area `n` of the source.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Probes SkewRestorationClock.Domino SkewRestorationClock.Cell PowerSeries

/-- **The marks of `prop:admission` on the occurrence cells, from `PropAdmissionInd`.** -/
theorem adm_of_propAdmissionInd (hAI : PropAdmissionInd) {r p w n : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hD : ¬ IsRibbon χ.D)
    (ih : ∀ m < n, Ribbon.ThmPitchAt m) (hn : P₁.cells.card = n)
    (hcells : ∀ A B, IsPosComp (profRows P₂, profCols P₂) A B → p ≤ B - A → B = A + (p + w)) :
    ∀ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
      ∀ (S : Setting p w (B - A) (compProfile h0).schur P₁ P₂) (k : ℕ), 1 ≤ k → k ≤ S.O₂.r →
        AdmitsLegalMark p w (S.cellOf k) := by
  intro A B h0 hl S k hk1 hk2
  have hcB : B - A = p + w := by have := hcells A B h0 hl; omega
  rcases Nat.eq_zero_or_pos w with h0w | hpos
  · refine admitsLegalMark_of_width_zero h0w (connected_cellOf S hk1 hk2) ?_
    have e : span (S.cellOf k) = B - A := by
      obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
      rw [S.span_cellOf (i + 1) hk2, if_neg (by omega)]
    rw [e]; exact hcB
  · subst hwid
    refine hAI n ih P₁.cells χ p ⟨hχ, hper⟩ hch hn hD hpos _ P₁ P₂ 0
      (SkewGluing.translate_zero).symm hS.symm ?_ A B h0 hl S k hk1 hk2
    intro A' B' h' hl'
    have := hcells A' B' h' hl'
    omega

/-- **Every conclusion of `lem:private-return` in the cell setting from `PropAdmissionInd`**
(`w + 2 ≤ p`). -/
theorem privateReturnFinal_of_cells_ind (hAI : PropAdmissionInd) {r p w M n : ℕ}
    {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hspD : span χ.D = M) (hw2 : w + 2 ≤ p)
    (hD : ¬ IsRibbon χ.D) (ih : ∀ m < n, Ribbon.ThmPitchAt m) (hn : P₁.cells.card = n)
    (hcells : ∀ A B, IsPosComp (profRows P₂, profCols P₂) A B → p ≤ B - A → B = A + (p + w)) :
    ∃ (ωK : MarkedInner) (t : ℕ)
      (LT : Matrix (Fin (Prof.span P₂ + 1)) (Fin (Prof.span P₂ + 1)) LambdaField)
      (R R' : LambdaField⟦X⟧), 1 ≤ t ∧ (∀ a l, LargeComp P₂ p w a l → l ≤ t) ∧
      GriddedBelow p (t * p + 1) R ∧ GriddedBelow p (t * p + 1) R' ∧
      PrivateReturnFinal P₂ ωK.E LT R R' p w M (LargeComp P₂ p w) :=
  privateReturnFinal_of_cells hS hχ hch hper hwid hspD hw2 hD hcells
    (adm_of_propAdmissionInd hAI hS hχ hch hper hwid hD ih hn hcells)

/-- **The same at `w + 1 = p`.** -/
theorem privateReturnFinalW_of_cells_ind (hAI : PropAdmissionInd) {r p w M n : ℕ}
    {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hspD : span χ.D = M) (hw1 : w + 1 = p)
    (hD : ¬ IsRibbon χ.D) (ih : ∀ m < n, Ribbon.ThmPitchAt m) (hn : P₁.cells.card = n)
    (hcells : ∀ A B, IsPosComp (profRows P₂, profCols P₂) A B → p ≤ B - A → B = A + (p + w)) :
    ∃ (ωK : MarkedInner) (t : ℕ)
      (LT : Matrix (Fin (Prof.span P₂ + 1)) (Fin (Prof.span P₂ + 1)) LambdaField)
      (R R' : LambdaField⟦X⟧), 1 ≤ t ∧ (∀ a l, LargeComp P₂ p w a l → l ≤ t) ∧
      GriddedBelow p (t * p + 1) R ∧ GriddedBelow p (t * p + 1) R' ∧
      PrivateReturnFinalW P₂ ωK.E LT R R' p w M (LargeComp P₂ p w) :=
  privateReturnFinalW_of_cells hS hχ hch hper hwid hspD hw1 hD hcells
    (adm_of_propAdmissionInd hAI hS hχ hch hper hwid hD ih hn hcells)

end SkewRestorationClock.Grid
