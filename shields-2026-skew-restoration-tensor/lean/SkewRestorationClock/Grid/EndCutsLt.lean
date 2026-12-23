/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/EndCutsLt.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Probes.MateEndBlocksNonribbon

/-!
# The end cuts of a chart source for `w < p`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Private return» (`lem:private-return`, proof): the four cuts at the
ends of the first and last private windows of every Schur mate, for a proper legal chart source with width `w < p`.
The heights of the source at `w`, `p - 1`, `M' p + w` and `(M' + 1) p - 1` come from `Words.chart_facts`, which needs
`w < p` only; the cuts at `w + 1` and `p` coincide for `w + 1 = p`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Strip
  SkewRestorationClock.Windows SkewRestorationClock.Ribbon SkewRestorationClock.Probes

/-- **The four end cuts of a chart source for `w < p`.** -/
theorem chart_source_end_cuts_of_lt {r p w M' : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hp : 2 ≤ p) (hM : 1 ≤ M') (hw : w < p)
    (hN : SkewGluing.span P₁.cells = (M' + 1) * p + w) :
    (IsCut (Prof.properPaddedInverse P₂) (w + 1) ∧
        IsCut (antiT (Prof.properPaddedInverse P₂)) (w + 1)) ∧
      (IsCut (Prof.properPaddedInverse P₂) p ∧ IsCut (antiT (Prof.properPaddedInverse P₂)) p) ∧
      (IsCut (Prof.properPaddedInverse P₂) ((w + 1) + M' * p) ∧
        IsCut (antiT (Prof.properPaddedInverse P₂)) ((w + 1) + M' * p)) ∧
      (IsCut (Prof.properPaddedInverse P₂) ((M' + 1) * p) ∧
        IsCut (antiT (Prof.properPaddedInverse P₂)) ((M' + 1) * p)) := by
  obtain ⟨hDM, -, -, -, hfacts⟩ :=
    chart_facts P₁.isConnectedSkew_cells hχ hch hper hwid hp (by omega : 2 ≤ M' + 1) (by omega) hN
  have hspan : Prof.span P₁ = (M' + 1) * p + w := (Prof.span_cells (P := P₁)).symm.trans hN
  have a1 := hfacts 0 (by omega)
  have a2 := hfacts M' (by omega)
  have z1 : heightB χ.D 0 = 1 := heightB_zero _
  have z2 : heightB χ.D M' = 1 := by
    have := heightB_pred hχ.1
    rwa [hDM, Nat.add_sub_cancel] at this
  have hMp : (M' + 1) * p = M' * p + p := by ring
  have hw0 : heightB P₁.cells w = 1 := by
    have := a1.1.symm.trans z1; simpa using this
  have hp1 : heightB P₁.cells (p - 1) = 1 := by
    have h0 : heightB P₁.cells (0 * p + w) = 1 := a1.1.symm.trans z1
    have h1 := a1.2.1.symm.trans h0
    rwa [show (0 + 1) * p - 1 = p - 1 by omega] at h1
  have hsl : heightB P₁.cells (Prof.span P₁ - p) = 1 := by
    rw [show Prof.span P₁ - p = M' * p + w by omega, ← a2.1]; exact z2
  have hMm : heightB P₁.cells ((M' + 1) * p - 1) = 1 := by
    have h1 := a2.2.1.symm.trans (a2.1.symm.trans z2)
    rwa [show (M' + 1) * p - 1 = M' * p + p - 1 by omega] at h1 ⊢
  refine ⟨mate_cuts_of_heights P₁ P₂ hS (by omega) (by omega) (by simpa using hw0)
      (by rw [show Prof.span P₁ - (w + 1) = (M' + 1) * p - 1 by omega]; exact hMm),
    mate_cuts_of_heights P₁ P₂ hS (by omega) (by omega) hp1 hsl,
    mate_cuts_of_heights P₁ P₂ hS (by omega) (by omega)
      (by rw [show (w + 1) + M' * p - 1 = Prof.span P₁ - p by omega]; exact hsl)
      (by rw [show Prof.span P₁ - ((w + 1) + M' * p) = p - 1 by omega]; exact hp1),
    mate_cuts_of_heights P₁ P₂ hS (by omega) (by omega) hMm
      (by rw [show Prof.span P₁ - (M' + 1) * p = w by omega]; exact hw0)⟩

end SkewRestorationClock.Grid
