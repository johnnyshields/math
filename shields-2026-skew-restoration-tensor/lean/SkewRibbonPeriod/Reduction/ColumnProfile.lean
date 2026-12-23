-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/ColumnProfile.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/ColumnProfile.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/ColumnProfile.lean (dependency closure of the cell admission)
import SkewGluing.MainTheorems

/-!
# The profile of a column

Formalizes the row-layer reading used in `shields-2026-skew-ribbon-period.tex`, section
"Reduction of the original comparison" (`sec:reduction`, `prop:line-entry`,
`prop:coprime-exit`): a column of `M` cells is the diagram with `M` rows of length one and overlaps
minus one equal to zero.

`column_profile`: a connected column diagram has profile `(1, …, 1; 0, …, 0)` with `|D|` rows, so
`cellProfile D = ⟨|D| - 1, P⟩` with `P.r i = 1` and `P.g j = 0`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

theorem column_profile {D : Diagram} (hD : IsConnectedSkew D) (hcol : IsColumnDiagram D) :
    ∃ (n : ℕ) (P : Profile n), cellProfile D = ⟨n, P⟩ ∧ (∀ i, P.r i = 1) ∧ (∀ j, P.g j = 0) ∧
      D.card = n + 1 := by
  obtain ⟨n, P, v, hv⟩ := hD.exists_profile
  have hPc : cellProfile D = ⟨n, P⟩ := cellProfile_of_eq_translate hv
  obtain ⟨c, hc⟩ := hcol
  have hr : ∀ i, P.r i = 1 := by
    intro i
    have h1 : (P.cells.filter fun x => x.1 = ((i : ℕ) : ℤ)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro x hx y hy
      simp only [Finset.mem_filter] at hx hy
      have hxv : x + v ∈ D := by rw [hv]; exact mem_translate.mpr (by simpa using hx.1)
      have hyv : y + v ∈ D := by rw [hv]; exact mem_translate.mpr (by simpa using hy.1)
      have a := hc _ hxv
      have b := hc _ hyv
      simp only [Prod.snd_add] at a b
      exact Prod.ext (by rw [hx.2, hy.2]) (by omega)
    rw [Profile.card_cells_row] at h1
    have := P.r_pos i
    omega
  have hg : ∀ j, P.g j = 0 := by
    intro j
    have := P.g_lt_castSucc j
    rw [hr] at this
    omega
  refine ⟨n, P, hPc, hr, hg, ?_⟩
  have : D.card = P.cells.card := by
    rw [hv, SkewGluing.translate, Finset.card_image_of_injective _ (add_left_injective _)]
  rw [this, Profile.card_cells]
  simp [hr]

end SkewRibbonPeriod
