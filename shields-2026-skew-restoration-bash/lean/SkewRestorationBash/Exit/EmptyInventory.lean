/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleHighCount
import SkewRestorationBash.Exit.StraightHeadBudgetGeneral
import SkewRestorationBash.Exit.CellsPackedCount

/-!
# The inventory of the EMPTY coarse interior (`a22empty:inventory`)

If the interior of the source outer `D` is empty, every connected component of the interior of the
mate `H` has span below the period, and the proper determinant of the composite is
`Θ A^{r(D)-1} B^{c(D)-1} C^{N_D}`, where `r(D)`, `c(D)` count the rows and columns of `D` and
`N_D` is its span.  The mate has the same determinant, because `s_H = s_F`.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod

open scoped Classical in
/-- **The EMPTY inventory** (`a22empty:inventory`). -/
theorem empty_interior_inventory {η : MarkedInner} (hη : η.IsLegal) {D H : Diagram}
    (hD : IsConnectedSkew D) (hD2 : 2 ≤ D.card) (hH : IsConnectedSkew H)
    (hwhole : cellSchur H = cellSchur (η.compose D)) (hDe : interior D = ∅) :
    (∀ Y ∈ edgeComponents (interior H), span Y < η.period.toNat) ∧
    cellSchur (interior H) = cellSchur (interior (η.compose D)) ∧
    cellSchur (interior (η.compose D)) =
      (toCornerMark η).normalTheta (toCornerMark_isLegal hη) *
        (toCornerMark η).normalA (toCornerMark_isLegal hη) ^ ((D.image Prod.fst).card - 1) *
        (toCornerMark η).normalB (toCornerMark_isLegal hη) ^ ((D.image Prod.snd).card - 1) *
        (toCornerMark η).normalC (toCornerMark_isLegal hη) ^ span D := by
  have hcF := hη.isConnectedSkew_compose hD
  have hcomp : edgeComponents (interior D) = ∅ := by rw [hDe]; exact edgeComponents_empty
  refine ⟨?_, (cells_interior_schur_eq hcF hH hwhole.symm).symm, ?_⟩
  · intro Y hY
    have h := mate_high_count hη hD hD2 hH hwhole
    rw [hcomp, Finset.card_empty, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h
    have := h hY
    omega
  · have hl := toCornerMark_isLegal hη
    have h := corner_transport_components hl hD hD2
    have hc' : CornerGluing.edgeComponents (CornerGluing.diagramInterior D) = ∅ := hcomp
    have hFI : IsSkew (interior (η.compose D)) := CornerGluing.IsSkew.interior hcF.1
    have e : cellSchur (interior (η.compose D)) =
        CornerGluing.cellSchur (CornerGluing.diagramInterior
          ((toCornerMark η).compose D)) (hl.connected_compose hD).1.interior := by
      rw [cellSchur_eq_corner_skew hFI]
      exact corner_cellSchur_congr (by rw [toCornerMark_compose]; rfl) _ _
    have hprod : (toCornerMark η).childProduct hl D hD.1 = 1 := by
      unfold CornerGluing.MarkedInner.childProduct
      exact Finset.prod_eq_one fun C _ =>
        absurd C.2 (Finset.eq_empty_iff_forall_notMem.mp hc' C.1)
    rw [e, h, hprod, mul_one]
    simp only [hc', Finset.sum_empty, Nat.sub_zero]
    rfl

end SkewRestorationBash
