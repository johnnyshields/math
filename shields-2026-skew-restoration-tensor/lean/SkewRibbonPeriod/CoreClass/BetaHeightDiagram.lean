-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/CoreClass/BetaHeightDiagram.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/CoreClass/BetaHeightDiagram.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/CoreClass/BetaHeightDiagram.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.CoreClass.HeightProfile
import SkewRibbonPeriod.CoreClass
import SkewClassInflation.CellProfiles

/-!
# Heights of connected full beta lists and of their zero-free cores

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Marked charts, boundary words, and
Jacobi-Trudi data" (`sec:charts`, `eq:height-beta`, `lem:core-class`).

For a connected full beta list `D`, the diagonal height of the actual cell diagram of its profile
at the absolute content `m` (`D.col_last ≤ m < D.row_0`) is the beta-list height
`#{y : y ≤ m} - #{x : x ≤ m}` of `D`, and deleting every common beta (the zero-free core) leaves
it unchanged, so the height of the diagram of `D` and that of its core agree.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewJacobiNegative SkewGluing

/-- Translating both beta sets by the same integer shifts the content of the height. -/
theorem height_image_sub (X Y : Finset ℤ) (c k : ℤ) :
    height (X.image (· - c)) (Y.image (· - c)) k = height X Y (k + c) := by
  have key : ∀ S : Finset ℤ, ((S.image (· - c)).filter (· ≤ k)).card =
      (S.filter (· ≤ k + c)).card := by
    intro S
    rw [Finset.filter_image, Finset.card_image_of_injective _ (sub_left_injective)]
    congr 1
    ext x
    simp only [Finset.mem_filter, Function.comp]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
  unfold height
  rw [key X, key Y]

/-- Deleting all common betas leaves every height unchanged. -/
theorem height_sdiff (X Y : Finset ℤ) (k : ℤ) :
    height (X \ Y) (Y \ X) k = height X Y k := by
  have key : ∀ S T : Finset ℤ, (((S \ T).filter (· ≤ k)).card : ℤ) =
      (S.filter (· ≤ k)).card - ((S ∩ T).filter (· ≤ k)).card := by
    intro S T
    have h := Finset.card_sdiff_add_card_inter (S.filter (· ≤ k)) (T.filter (· ≤ k))
    have e1 : (S.filter (· ≤ k)) \ (T.filter (· ≤ k)) = (S \ T).filter (· ≤ k) := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_filter]; tauto
    have e2 : (S.filter (· ≤ k)) ∩ (T.filter (· ≤ k)) = (S ∩ T).filter (· ≤ k) := by
      ext x; simp only [Finset.mem_inter, Finset.mem_filter]; tauto
    rw [e1, e2] at h
    omega
  unfold height
  rw [key X Y, key Y X, Finset.inter_comm Y X]
  ring

/-- `eq:height-beta` for an actual diagram: the height of the cell diagram of the profile of a
connected full beta list is the height of its beta sets. -/
theorem height_cells_toProfile {n : ℕ} (D : BetaDiagram (n + 1)) (hD : D.Connected) {m : ℤ}
    (h0 : D.col (Fin.last n) ≤ m) (h1 : m < D.row 0) :
    SkewGluing.height (SkewClassInflation.profileCells (D.toProfile hD))
        (m - D.col (Fin.last n)) =
      height D.rowSet D.colSet m := by
  unfold SkewClassInflation.profileCells
  have hx0 : (SkewClassInflation.gluingProfile (D.toProfile hD)).xi 0 =
      D.row 0 - D.col (Fin.last n) := by
    rw [SkewClassInflation.gluingProfile_xi, D.toProfile_xi hD]
  rw [height_cells _ (by omega) (by rw [hx0]; omega)]
  simp only [SkewClassInflation.gluingProfile_xi, SkewClassInflation.gluingProfile_zeta]
  have hx : Finset.univ.image (D.toProfile hD).xi = D.rowSet.image (· - D.col (Fin.last n)) := by
    rw [D.toProfile_xi hD, BetaDiagram.rowSet, Finset.image_image]; rfl
  have hz : Finset.univ.image (D.toProfile hD).zeta = D.colSet.image (· - D.col (Fin.last n)) := by
    rw [D.toProfile_zeta hD, BetaDiagram.colSet, Finset.image_image]; rfl
  rw [hx, hz, height_image_sub]
  congr 1
  ring

/-- The cell diagram of a connected full beta list and that of its zero-free core have the same
diagonal height at every common absolute content in both ranges. -/
theorem height_cells_core {n : ℕ} (D : BetaDiagram (n + 1)) (hD : D.Connected) {m : ℤ}
    (h0 : D.col (Fin.last n) ≤ m) (h1 : m < D.row 0)
    (c0 : (D.residualCore hD).col (Fin.last _) ≤ m) (c1 : m < (D.residualCore hD).row 0) :
    SkewGluing.height (SkewClassInflation.profileCells (D.toProfile hD))
        (m - D.col (Fin.last n)) =
      SkewGluing.height (SkewClassInflation.profileCells
          ((D.residualCore hD).toProfile (D.residualCore_connected hD)))
        (m - (D.residualCore hD).col (Fin.last _)) := by
  rw [height_cells_toProfile D hD h0 h1,
    height_cells_toProfile _ (D.residualCore_connected hD) c0 c1,
    D.residualCore_rowSet hD, D.residualCore_colSet hD, height_sdiff]

end SkewRibbonPeriod
