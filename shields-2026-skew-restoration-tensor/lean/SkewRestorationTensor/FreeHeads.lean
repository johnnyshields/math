/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationTensor.DirectFreeHeads
import SkewRestorationTensor.RestorationExit

/-!
# Free heads are native to the mark on `K`

Formalizes `lem:free-heads` of `shields-2026-skew-restoration-tensor.tex`, «The marked comparison
and restoration» (`subsec:marked`).  For a nonribbon proper chart `χ` of pitch `p`, a connected
Schur mate `H` of its parent and a free internal head `j` of `H` (no large component of `H`
covers `j`), the head lists of the closed words of `H` at `0`, `j` and `M = span χ.D` are the
initial, neutral and terminal lists of one cap table (`SkewRestorationClock.Grid.FreeHeadIsNative`).
The induction hypothesis is the conclusion of `thm:restoration` (`Ribbon.ThmPitchAt`) at every
strictly smaller parent area, which is the induction of `sec:transfer`.

`selected_trial_of_chart` and `ratios_gridded_through_greatest` are the two producers of
`subsec:marked` that the proof consumes: the actual trial on the coarse children of the mate with
its layout, caps and neutral free heads, both ratios \(R_\pm\) gridded strictly below the
greatest large span (including the case \(w = p - 1\) of empty private intervals and \(w = 0\)),
and then gridded through the greatest span.

`free_heads_native` applies the closed-path proof of `DirectFreeHeads` at a selected trial.
`thmPitchAt_of_at_most_two`
converts the bound `(diagramVariesSet H p).card ≤ 2` that the closure step
`restore_of_at_most_two_slots` consumes into the hypothesis form `ThmPitchAt`.

Sorry-free.
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Cell SkewRestorationClock.Domino SkewRestorationClock.Probes
  SkewRestorationClock.Grid

/-- **`lem:free-heads`.**  Every free head of the mate is native to the mark on `K`. -/
theorem free_heads_native : SkewRestorationClock.Grid.FreeHeadIsNative :=
  free_head_is_native_from_trace

/-- **The actual marked trial** `T_K` of `subsec:marked`: from a proper legal chart `χ` of the
source, a connected Schur mate with a large component and a mark `ω` on `K` agreeing with the
mate's window, the layout of the coarse children, the selected trial, the greatest large span
`t`, and both ratios gridded below `t p + 1` and extending through every large interval. -/
theorem selected_trial_of_chart {r p M : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hspD : span χ.D = M)
    (ih : ∀ m < P₁.cells.card, SkewRestorationClock.Ribbon.ThmPitchAt m)
    {ω : MarkedInner} (hω : ω.IsLegal) (hpω : ω.period = p) (hwid : χ.ω.width = ω.width)
    (hwin : WindowsAgree p ω.E P₂.cells)
    (hlarge : ∃ A B, IsPosComp (profRows P₂, profCols P₂) A B ∧ p ≤ B - A) :
    ∃ (t r' : ℕ) (a : ℕ → ℕ) (D : ℕ → Diagram),
      SelectedTrialPrefixes P₂ ω p M t r' a D :=
  SkewRestorationClock.Grid.selectedTrialPrefixes_of_chart hS hχ hch hper hspD ih hω hpω hwid
    hwin hlarge

/-- **Both ratios are gridded through the greatest head** (`subsec:marked`: "each ratio is
gridded through `l_* p`" and the extension through `S = l_* p + w`), for `w > 0`. -/
theorem ratios_gridded_through_greatest {r p t r' : ℕ} {PF PH : Profile (r + 1)} {χ : Chart}
    (hχ : IsProperLegalOfPitch χ p) (hch : χ.IsChartOf PF.cells) (hD : ¬ IsRibbon χ.D)
    (ih : ∀ n < PF.cells.card, SkewRestorationClock.Ribbon.ThmPitchAt n)
    (hS : PF.schur = PH.schur) (hspan : Prof.span PH = Prof.span PF) {ω : MarkedInner}
    (hω : ω.IsLegal) (hper : ω.period = p) (hwid : χ.ω.width = ω.width)
    (hwin : WindowsAgree p ω.E PH.cells) (hw : 0 < ω.width) {a : ℕ → ℕ} {D : ℕ → Diagram}
    (T : SelectedTrialPrefixes PH ω p (span χ.D) t r' a D) :
    GriddedBelow p (t * p + ω.width + 1)
        (ratioP PH (ω.compose (trialOuter r' (span χ.D) a D))) ∧
      GriddedBelow p (t * p + ω.width + 1)
        (ratioM PH (ω.compose (trialOuter r' (span χ.D) a D))) :=
  gridded_through_greatest_from_trace hχ hch hD ih hS hspan hω hper hwid.symm hwin hw T

/-- The bound on the number of varying slots at parent area `n` gives `thm:restoration` at area
`n` in the form the induction of `sec:transfer` consumes. -/
theorem thmPitchAt_of_at_most_two (n : ℕ)
    (h : ∀ (F H : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      F.card = n → IsConnectedSkew H → cellSchur H = cellSchur F →
      (diagramVariesSet H p).card ≤ 2) :
    SkewRestorationClock.Ribbon.ThmPitchAt n := by
  intro F χ p hχ hF hn H hH hS
  obtain ⟨hcard, ψ, hψ, hψH, hψper, hw, hM, hE, hD1, hD2, hE1, hE2⟩ :=
    restore_of_at_most_two_slots hχ.1 hχ.2 hF hH hS (h F H χ p hχ hF hn hH hS)
  exact ⟨hcard, ψ, ⟨hψ, hψper⟩, hψH, hw, hM, hE, hD1, hD2, hE1, hE2⟩

end SkewRestorationTensor
