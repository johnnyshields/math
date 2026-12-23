-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Core/ProfileBridge.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Core/ProfileBridge.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Core/ProfileBridge.lean (dependency closure of the cell admission)
import SkewClassInflation.ZeroFreeTransport
import SkewClassInflation.CellInflation
import SkewGluing.CellSchur
import SkewGluing.NecessityReduction.Statements

/-!
# Cell diagrams and determinant profiles

Supports `prop:core-full` in `shields-2026-skew-ribbon-period.tex`, section "Strict descent and
actual realization" (`sec:descent`).

Every connected skew diagram is a translate of the cell diagram `profileCells P` of a profile `P`
(`exists_profile_cells`), and its skew Schur function is the profile determinant
(`cellSchur_profileCells`).  `ZeroFreeDiagram` is a connected diagram whose profile has no common
beta (no Jacobi--Trudi entry of index zero).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewClassInflation SkewJacobiNegative

/-- The skew Schur function of a translate of the cell diagram of `P` is the profile
determinant. -/
theorem cellSchur_profileCells {n : ℕ} (P : SkewClassInflation.Profile n) (v : ℤ × ℤ) :
    cellSchur (translate v (profileCells P)) = profileSchur P := by
  rw [cellSchur_translate]
  unfold profileCells
  rw [cellSchur_cells]
  unfold SkewGluing.Profile.schur profileSchur
  apply congrArg Matrix.det
  apply Matrix.ext
  intro i j
  exact gluing_hh_eq_complete _

/-- Every connected skew diagram is a translate of the cell diagram of a profile. -/
theorem exists_profile_cells {H : Diagram} (hH : IsConnectedSkew H) :
    ∃ (m : ℕ) (R : SkewClassInflation.Profile m) (u : ℤ × ℤ), H = translate u (profileCells R) := by
  obtain ⟨u, hu⟩ := hH.exists_translate_cells
  refine ⟨_, ofGluingProfile (cellProfile H).2, u, ?_⟩
  exact hu

/-- A connected diagram that is a translate of the cell diagram of a zero-free profile. -/
def ZeroFreeDiagram (S : Diagram) : Prop :=
  ∃ (n : ℕ) (Q : SkewClassInflation.Profile n) (v : ℤ × ℤ), Q.ZeroFree ∧ S = translate v (profileCells Q)

end SkewRibbonPeriod
