/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Grid.CoveredHeadLarge
import SkewRestorationClock.Grid.LargeMultiset
import SkewRestorationClock.Windows.BordersWinProperRestriction

/-!
# The proper chart of a source child, and `thm:pitch` for the matched component

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`): "At span `l p + w` with `l ≥ 2` the source has a proper chart on that
component, of occupied area at most `n - N < n`.  The induction hypothesis and `prop:two-slots`
give the matched component an actual chart of pitch `p`."

For a large component of the mate matched to a child `C'` of the interior of the source outer `D`
(`Grid.largeComponent_is_child`: the function of the component is associated to that of `ω ∘ C'`,
and `B - A = span C' * p + w`):

* `isProperLegalOfPitch_child`: the chart `⟨C', ω⟩` of the child is proper legal of pitch `p` when
  `C'` is connected of span at least `2`;
* `pitchConclusion_of_child`: the induction hypothesis at the area `m` of `ω ∘ C'` gives the
  conclusion of `thm:pitch` for any connected diagram with the function of `ω ∘ C'`, in
  particular for the component of the mate;
* `coveredHeadAt_of_matched_child`: with `Grid.coveredHeadAt_of_component_pitch`,
  `CoveredHeadAt'` at the heads of the component from the window words of the mate.

What remains outside these statements is the area: `(ω.compose C').card < (ω.compose D).card`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words

/-- **The chart of a child of the source is proper legal of the pitch of `ω`.** -/
theorem isProperLegalOfPitch_child {ω : MarkedInner} {p : ℕ} (hω : ω.IsLegal)
    (hp : ω.period = p) (hE : 2 ≤ ω.E.card) {C : Diagram} (hC : IsConnectedSkew C)
    (hs : 2 ≤ span C) : IsProperLegalOfPitch (Chart.mk C ω) p := by
  refine ⟨⟨hC, ?_, hE, hω⟩, hp⟩
  change 2 ≤ C.card
  have h2 : span C ≤ C.card := span_le_card' C
  omega

/-- **The induction hypothesis for the matched component.** -/
theorem pitchConclusion_of_child {m p : ℕ} (hIH : ThmPitchAt m) {ω : MarkedInner}
    (hω : ω.IsLegal) (hp : ω.period = p) (hE : 2 ≤ ω.E.card) {C : Diagram}
    (hC : IsConnectedSkew C) (hs : 2 ≤ span C) (hm : (ω.compose C).card = m) {H : Diagram}
    (hH : IsConnectedSkew H) (hS : cellSchur H = cellSchur (ω.compose C)) :
    PitchConclusion (Chart.mk C ω).parent (Chart.mk C ω) p H :=
  hIH _ _ p (isProperLegalOfPitch_child hω hp hE hC hs) ⟨0, SkewGluing.translate_zero.symm⟩ hm H
    hH hS

/-- Associated functions of connected skew diagrams are equal. -/
theorem skewCellSchur_eq_of_associated {D E : Diagram} (hD : IsConnectedSkew D)
    (hE : IsConnectedSkew E) (h : Associated (cellSchur D) (cellSchur E)) :
    cellSchur D = cellSchur E := by
  rw [← cellSchur_bridge hD, ← cellSchur_bridge hE] at h ⊢
  exact CornerGluing.cellSchur_eq_of_associated _ _ h

/-- **`CoveredHeadAt'` at the heads of a large component matched to a source child** (`l ≥ 2`):
from the induction hypothesis at the area of the child, the association of the function of the
component with that of `ω ∘ C` (`Grid.largeComponent_is_child`), and the window words of the
mate. -/
theorem coveredHeadAt_of_matched_child {n : ℕ} (P : Profile n) {a l p w b m : ℕ}
    (h : IsPosComp (profRows P, profCols P) (a * p) b) (hb : b - a * p = l * p + w) (hl : 2 ≤ l)
    (hp : 2 ≤ p) (hw : w < p) (hpP : p ≤ Prof.span P) (hIH : ThmPitchAt m)
    {ω : MarkedInner} (hω : ω.IsLegal) (hper : ω.period = p) (hE : 2 ≤ ω.E.card)
    {C : Diagram} (hC : IsConnectedSkew C) (hs : 2 ≤ span C) (hm : (ω.compose C).card = m)
    (hass : Associated (compProfile h).schur (cellSchur (ω.compose C)))
    (hF : ∀ k, 1 ≤ k → k < p →
      wordX P.cells (a * p + k) = wordX P.cells k ∧ wordY P.cells (a * p + k) = wordY P.cells k)
    (hL : ∀ k, 1 ≤ k → k < p →
      wordX P.cells (b - k) = wordX P.cells (Prof.span P - k) ∧
        wordY P.cells (b - k) = wordY P.cells (Prof.span P - k))
    {j : ℕ} (haj : a ≤ j) (hjl : j ≤ a + l) :
    CoveredHeadAt' P.cells p w j := by
  have hH := isConnectedSkew_compProfile h
  have hS : cellSchur (compProfile h).cells = cellSchur (ω.compose C) :=
    skewCellSchur_eq_of_associated hH (hω.isConnectedSkew_compose hC)
      (by rw [cellSchur_cells]; exact hass)
  exact coveredHeadAt_of_component_pitch P h hb hl hp hw hpP
    (pitchConclusion_of_child hIH hω hper hE hC hs hm hH hS) hF hL haj hjl

end SkewRestorationClock.Grid
