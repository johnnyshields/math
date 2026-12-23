/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import CornerGluing.CornerTransport

/-!
# The proper determinant of a composite whose source interior is cells

`κ(s_F) = s_{F^-}` is the cofactor `cellSchur (diagramInterior F)`.  When every component of
the interior of the source `D` is a single cell, the corner transport product formula
(`IsLegal.corner_transport`) has exponents counted by the rows and columns of `D` and by its
span, and one factor `cellSchur (ω.compose C)` for each of the `r` cells
(`a27geometry:head-budget`, the determinant `κ(s_F)` before the free-head accounting).
-/

namespace SkewRestorationBash

open CornerGluing CornerGluing.MarkedInner

/-- The corner transport formula for a source whose interior components are single cells:
`κ(s_F) = Θ A^(R-1-r) B^(K-1-r) C^(M-r) ∏_cells s_{ω.compose cell}`, where `R`, `K` are the
numbers of rows and columns of `D`, `M = span D` and `r` is the number of cells of the
interior. -/
theorem corner_transport_of_cell_interior {ω : MarkedInner} (h : ω.IsLegal) {D : Diagram}
    (hD : IsConnectedSkew D) (hcard : 2 ≤ D.card)
    (hcells : ∀ C ∈ edgeComponents (diagramInterior D), C.card = 1) :
    cellSchur (diagramInterior (ω.compose D)) (h.connected_compose hD).1.interior =
      ω.normalTheta h *
        ω.normalA h ^ ((D.image Prod.fst).card - 1 - (edgeComponents (diagramInterior D)).card) *
        ω.normalB h ^ ((D.image Prod.snd).card - 1 - (edgeComponents (diagramInterior D)).card) *
        ω.normalC h ^ (span D - (edgeComponents (diagramInterior D)).card) *
        ω.childProduct h D hD.1 := by
  have hI := hD.1.interior
  have hrows : ((diagramInterior D).image Prod.fst).card = (edgeComponents (diagramInterior D)).card := by
    rw [← sum_component_rows hI]
    rw [Finset.card_eq_sum_ones (edgeComponents (diagramInterior D))]
    apply Finset.sum_congr rfl
    intro C hC
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (hcells C hC)
    simp
  have hcols : ((diagramInterior D).image Prod.snd).card = (edgeComponents (diagramInterior D)).card := by
    rw [← sum_component_cols hI]
    rw [Finset.card_eq_sum_ones (edgeComponents (diagramInterior D))]
    apply Finset.sum_congr rfl
    intro C hC
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (hcells C hC)
    simp
  have hspan : span (diagramInterior D) = (edgeComponents (diagramInterior D)).card := by
    rw [← sum_component_spans hI]
    rw [Finset.card_eq_sum_ones (edgeComponents (diagramInterior D))]
    apply Finset.sum_congr rfl
    intro C hC
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (hcells C hC)
    simp [span, contents]
  rw [h.corner_transport hD hcard]
  unfold transportScalar
  rw [hrows, hcols, hspan]
