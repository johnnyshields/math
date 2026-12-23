/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeFirstCutsChart.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.FreeHeadsHeld
import SkewRestorationClock.Probes.MateEndBlocksNonribbon
import SkewRestorationClock.Cell.FreeFirstGenNone

/-!
# The cut hypotheses of `Cell.hfree_of_windows` at a chart source

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`, `a = 1`) against the cell lane's `Cell.hfree_of_windows` (`eq:free-first` at the first
internal head from the windows).

`freeFirst_cuts_chart_source`: for a proper legal chart source `P₁` of pitch `p`, width `w`, outer span
`M' + 1`, `w + 2 ≤ p`, and a Schur mate `P₂`, the cut hypotheses `cM`, `cMT` (cuts of the mate's board and its turn
at `w + 1`) hold, and so do `c1`, `c2`, `k1`, `k2` (cuts of the source's board at the end window
`a = M' p` and `a + w + 1`, and of its turn at `p`, `p + w + 1`) **provided the penultimate diagonal of the outer
has height one**, `heightB χ.D (M' - 1) = 1` (a cut at `M' p` needs the sample `H_D(M' - 1) = 1`: all outer
diagonals are one when the outer is a ribbon).

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Probes SkewRestorationClock.Cell

theorem freeFirst_cuts_chart_source {r p w M' : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hM : span χ.D = M' + 1) (hM1 : 1 ≤ M')
    (hw : w + 2 ≤ p) (hh : heightB χ.D (M' - 1) = 1) :
    (IsCut (Prof.properPaddedInverse P₂) (w + 1) ∧
      IsCut (antiT (Prof.properPaddedInverse P₂)) (w + 1)) ∧
    (IsCut (Prof.properPaddedInverse P₁) (M' * p) ∧
      IsCut (Prof.properPaddedInverse P₁) (M' * p + (w + 1)) ∧
      IsCut (antiT (Prof.properPaddedInverse P₁)) p ∧
      IsCut (antiT (Prof.properPaddedInverse P₁)) (p + (w + 1))) ∧
    M' * p + (w + 1) + p = Prof.span P₁ + 1 := by
  obtain ⟨hspF, -, -, hp2, -⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  rw [hM, hwid] at hspF
  have hN : SkewGluing.span P₁.cells = (M' + 1) * p + w := hspF
  have hspan : Prof.span P₁ = (M' + 1) * p + w := (Prof.span_cells (P := P₁)).symm.trans hN
  obtain ⟨hDM, -, -, -, hfacts⟩ :=
    chart_facts P₁.isConnectedSkew_cells hχ hch hper hwid hp2 (by omega : 2 ≤ M' + 1) (by omega) hN
  have a1 := hfacts (M' - 1) (by omega)
  have a2 := hfacts M' (by omega)
  have z2 : heightB χ.D M' = 1 := by
    have := heightB_pred hχ.1
    rwa [hDM, Nat.add_sub_cancel] at this
  have hMp : (M' + 1) * p = M' * p + p := by ring
  have hM'p : 1 ≤ M' * p := Nat.mul_pos (by omega) (by omega)
  have hhc1 : heightB P₁.cells (M' * p - 1) = 1 := by
    have h1 := a1.2.1.symm.trans (a1.1.symm.trans hh)
    rwa [show (M' - 1 + 1) * p - 1 = M' * p - 1 by
      rw [Nat.sub_add_cancel hM1]] at h1
  have hhc2 : heightB P₁.cells (M' * p + w) = 1 := a2.1.symm.trans z2
  have c1 : IsCut (Prof.properPaddedInverse P₁) (M' * p) :=
    isCut_properPadded P₁ hM'p (by omega) hhc1
  have c2 : IsCut (Prof.properPaddedInverse P₁) (M' * p + (w + 1)) :=
    isCut_properPadded P₁ (by omega) (by omega) (by rw [show M' * p + (w + 1) - 1 = M' * p + w by omega]; exact hhc2)
  refine ⟨(chart_source_end_cuts hS hχ hch hper hwid hp2 hM1 hw hN).1, ⟨c1, c2, ?_, ?_⟩, by omega⟩
  · exact isCut_antiT_of _ (by rw [show Prof.span P₁ + 1 - p = M' * p + (w + 1) by omega]; exact c2)
  · exact isCut_antiT_of _ (by rw [show Prof.span P₁ + 1 - (p + (w + 1)) = M' * p by omega]; exact c1)

/-- **The first internal head of a free-first-head mate opens its first large component beyond `2 p`.** -/
theorem largeComp_opening_ge_two {n p w j : ℕ} {P : Profile n} (hj : j = 1)
    (hfree : ¬ ∃ a l, LargeComp P p w a l ∧ a ≤ j ∧ j ≤ a + l) {a l : ℕ} (h : LargeComp P p w a l) :
    2 ≤ a := by
  subst hj
  have := h.pos
  by_contra hlt
  exact hfree ⟨a, l, h, by omega, by omega⟩

end SkewRestorationClock.Grid
