/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.StraightHeadCellGeometry
import SkewRestorationBash.Exit.StraightHeadBudgetKappa

/-!
# The determinant factorization of the head budget

For a pure-cell source `D` (connected skew, every interior component a single cell, `r` cells,
span `M`), write `u` for the number of grids with both coarse bits one and `z` for the number
with both bits zero.  Then `2r + u + z = M - 1`, and the proper determinant
`κ(s_F) = cellSchur (interior F)` of `F = ω.compose D` is
`Θ · A^u · B^z · C^(M-r) · ∏_cells s_{ω.compose cell}`
(`a27geometry:head-budget`, `κ(s_F) = f^rΘ(det 𝒞_E)^{M-r}A^uB^{e-u}` with `z = e - u`).
-/

open Finset

namespace SkewRestorationBash

open CornerGluing CornerGluing.MarkedInner

/-- The four kinds of grid partition `[1, M-1]`: `2r + u + z = M - 1`. -/
theorem grid_kinds_partition {D : Finset (ℤ × ℤ)} (hD : IsConnectedSkew D)
    (hcells : ∀ C ∈ edgeComponents (diagramInterior D), C.card = 1) :
    2 * ((Icc 1 (CornerGluing.span D - 1)).filter
        fun j => coarseX D j = 0 ∧ coarseY D j = 1).card +
      ((Icc 1 (CornerGluing.span D - 1)).filter fun j => coarseX D j = 1 ∧ coarseY D j = 1).card +
      ((Icc 1 (CornerGluing.span D - 1)).filter fun j => coarseX D j = 0 ∧ coarseY D j = 0).card
      = CornerGluing.span D - 1 := by
  have hpat := cellBitPattern_of_single_cells hD hcells
  have hpair := cell_pair_card hpat
  have hn : ∑ j ∈ Icc 1 (CornerGluing.span D - 1),
      ((if coarseX D j = 0 ∧ coarseY D j = 1 then 1 else 0) +
        (if coarseX D j = 1 ∧ coarseY D j = 0 then 1 else 0) +
        (if coarseX D j = 1 ∧ coarseY D j = 1 then 1 else 0) +
        (if coarseX D j = 0 ∧ coarseY D j = 0 then 1 else 0)) = CornerGluing.span D - 1 := by
    rw [Finset.sum_congr rfl (g := fun _ => 1)]
    · simp
    · intro j hj
      obtain ⟨hx, hy⟩ := hpat.1 j (mem_Icc.mp hj).1 (mem_Icc.mp hj).2
      split_ifs <;> omega
  simp only [Finset.sum_add_distrib, ← Finset.card_filter] at hn
  omega

/-- The proper determinant of a pure-cell composite factors into the transport scalar with
exponents `u`, `z`, `M - r` and the child product.

**Differs from the paper's route.**  The exponents are obtained from exact corner transport together with the counts
`R + K = M + 1` (`rows_add_cols_eq_span_add_one`) and the row, column and span counts of the
interior.  The paper reads `A ^ u B ^ (e - u)` off the head table and does not use this identity. -/
theorem head_budget_factorization {ω : MarkedInner} (h : ω.IsLegal) {D : Finset (ℤ × ℤ)}
    (hD : IsConnectedSkew D) (hcard : 2 ≤ D.card)
    (hcells : ∀ C ∈ edgeComponents (diagramInterior D), C.card = 1) :
    cellSchur (diagramInterior (ω.compose D)) (h.connected_compose hD).1.interior =
      ω.normalTheta h *
        ω.normalA h ^ ((Icc 1 (CornerGluing.span D - 1)).filter
          fun j => coarseX D j = 1 ∧ coarseY D j = 1).card *
        ω.normalB h ^ ((Icc 1 (CornerGluing.span D - 1)).filter
          fun j => coarseX D j = 0 ∧ coarseY D j = 0).card *
        ω.normalC h ^ (CornerGluing.span D - (edgeComponents (diagramInterior D)).card) *
        ω.childProduct h D hD.1 := by
  rw [corner_transport_of_cell_interior h hD hcard hcells]
  have hR := rows_eq_components_add_units hD hcells
  have hRK := rows_add_cols_eq_span_add_one hD
  have hpart := grid_kinds_partition hD hcells
  have hr := card_interior_eq_cell_grids hD hcells
  have hcardI : (diagramInterior D).card = (edgeComponents (diagramInterior D)).card := by
    rw [card_eq_sum_edgeComponents (D := diagramInterior D)]
    rw [Finset.card_eq_sum_ones (edgeComponents (diagramInterior D))]
    exact Finset.sum_congr rfl hcells
  rw [hcardI] at hr
  have hspan : 1 ≤ CornerGluing.span D := by
    have := span_eq_of_isConnectedSkew hD
    have h1 : minContent D ≤ maxContent D := by
      have := hD.2.1
      exact minContent_le (maxContent_mem hD.2.1)
    omega
  have e1 : (D.image Prod.fst).card - 1 - (edgeComponents (diagramInterior D)).card =
      ((Icc 1 (CornerGluing.span D - 1)).filter
        fun j => coarseX D j = 1 ∧ coarseY D j = 1).card := by omega
  have e2 : (D.image Prod.snd).card - 1 - (edgeComponents (diagramInterior D)).card =
      ((Icc 1 (CornerGluing.span D - 1)).filter
        fun j => coarseX D j = 0 ∧ coarseY D j = 0).card := by omega
  rw [e1, e2]
