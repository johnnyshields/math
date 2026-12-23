-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/CoreClass/Final.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/CoreClass/Final.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/CoreClass/Final.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.CoreClass.BetaHeightDiagram

/-!
# Equal Schur functions have equal zero-free cores, with actual diagrams

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Marked charts, boundary words, and
Jacobi-Trudi data" (`sec:charts`, `lem:core-class`, `eq:height-beta`).

For connected full beta lists `D`, `E` with equal Schur functions, the row counts and the numbers
of common betas agree and the zero-free cores have equal Schur functions.  Each core is realized
by an actual connected skew diagram, the cell diagram of its profile, whose skew Schur function is
the core determinant, and whose diagonal heights are those of the beta lists of `D`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewJacobiNegative SkewGluing

/-- The core of a connected full beta list is realized by an actual connected skew diagram whose
skew Schur function is the core determinant. -/
theorem core_realized {n : ℕ} (D : BetaDiagram (n + 1)) (hD : D.Connected) :
    IsConnectedSkew (SkewClassInflation.profileCells
        ((D.residualCore hD).toProfile (D.residualCore_connected hD))) ∧
      cellSchur (SkewClassInflation.profileCells
        ((D.residualCore hD).toProfile (D.residualCore_connected hD))) =
        (D.residualCore hD).schur := by
  set C := D.residualCore hD
  have hC := D.residualCore_connected hD
  refine ⟨SkewClassInflation.profileCells_connected _, ?_⟩
  rw [SkewClassInflation.profileCells, SkewGluing.cellSchur_cells,
    SkewClassInflation.gluingProfile_schur, Gluing.Profile.toBetaDiagram_schur,
    C.toProfile_schur hC]

/-- `lem:core-class`, with the cores realized by actual connected skew diagrams. -/
theorem core_class_actual {n m : ℕ} (D : BetaDiagram (n + 1)) (E : BetaDiagram (m + 1))
    (hD : D.Connected) (hE : E.Connected) (h : D.schur = E.schur) :
    n = m ∧ D.commonPositions.card = E.commonPositions.card ∧
      (D.residualCore hD).schur = (E.residualCore hE).schur ∧
      cellSchur (SkewClassInflation.profileCells
        ((D.residualCore hD).toProfile (D.residualCore_connected hD))) =
      cellSchur (SkewClassInflation.profileCells
        ((E.residualCore hE).toProfile (E.residualCore_connected hE))) := by
  obtain ⟨h1, h2, h3⟩ := core_class D E hD hE h
  exact ⟨h1, h2, h3, by rw [(core_realized D hD).2, (core_realized E hE).2, h3]⟩

end SkewRibbonPeriod
