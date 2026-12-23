-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/CellOnlyProfile.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/CellOnlyProfile.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/CellOnlyProfile.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.CellOnlyClosing
import SkewRibbonPeriod.Aligned.FreshPrimitive
import SkewRibbonPeriod.CellCut.Saturation.Core.ProfileCut

/-!
# The profile of a cell-only outer

Supports `thm:cell-cut` in `shields-2026-skew-ribbon-period.tex`, section "Integral cuts with a
cell-only proper interior" (`app:cell-cut`), as applied to the fine outer `C` of the aligned
comparison: "Every positive component of `C^-` is a cell".

If every edge component of the proper interior `C^- = {x ∈ C : x + (1,1) ∈ C}` of a connected
skew diagram `C` is a single cell, then for the profile `P` of `C`:

* `kappa_cellOnly`: the complementary beta determinant `κ(C)` is `h_1^c`, `c` the number of
  interior components;
* `hint_cellOnly`: the interior row inequalities `g_a + g_{a+1} < r_{a+1}` hold.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing MvPolynomial

/-- Every edge component of the proper interior is a single cell. -/
def CellOnlyInterior (C : Diagram) : Prop :=
  ∀ Z ∈ edgeComponents (C.filter fun x => x + eCell ∈ C), Z.card < 2

/-- Two adjacent cells of a diagram lie in one component, which then has two cells. -/
theorem not_adj_of_cellOnly {D : Diagram} (h : ∀ Z ∈ edgeComponents D, Z.card < 2)
    {x y : ℤ × ℤ} (hx : x ∈ D) (hy : y ∈ D) (hxy : CellAdj x y) : False := by
  classical
  have hZ : (D.filter fun z => DiagReach D x z) ∈ edgeComponents D :=
    mem_edgeComponents.2 ⟨x, hx, rfl⟩
  have hne : x ≠ y := by
    rintro rfl
    unfold CellAdj at hxy
    simp at hxy
  have hxm : x ∈ D.filter fun z => DiagReach D x z :=
    Finset.mem_filter.2 ⟨hx, Relation.ReflTransGen.refl⟩
  have hym : y ∈ D.filter fun z => DiagReach D x z :=
    Finset.mem_filter.2 ⟨hy, Relation.ReflTransGen.single ⟨hx, hy, hxy⟩⟩
  have := h _ hZ
  have h2 : 2 ≤ (D.filter fun z => DiagReach D x z).card := by
    rw [← Finset.card_pair hne]
    exact Finset.card_le_card (by
      intro z hz
      rcases Finset.mem_insert.1 hz with rfl | hz
      · exact hxm
      · rw [Finset.mem_singleton.1 hz]; exact hym)
  omega

/-- The proper interior of the cells of a profile. -/
theorem mem_interior_profileCells {n : ℕ} (P : Profile n) (a b : ℤ) :
    (a, b) ∈ (P.cells.filter fun x => x + eCell ∈ P.cells) ↔ ∃ i : Fin n, (i : ℤ) = a ∧
      P.zeta i.castSucc + i ≤ b ∧ b < P.xi i.succ + i :=
  CornerGluing.Profile.mem_interior_cells (toCornerProfile P) a b

theorem filter_interior_translate (D : Diagram) (v : ℤ × ℤ) :
    ((translate v D).filter fun x => x + eCell ∈ translate v D) =
      translate v (D.filter fun x => x + eCell ∈ D) :=
  CornerGluing.interior_translate D v

/-- Adjacency is translation-invariant. -/
theorem cellAdj_add (v x y : ℤ × ℤ) : CellAdj (x + v) (y + v) ↔ CellAdj x y := by
  unfold CellAdj
  simp only [Prod.fst_add, Prod.snd_add, add_sub_add_right_eq_sub]

theorem mem_translate_add {D : Diagram} {v x : ℤ × ℤ} (h : x ∈ D) :
    x + v ∈ SkewGluing.translate v D :=
  Finset.mem_image_of_mem _ h

/-- **No two adjacent interior cells, in profile coordinates.** -/
theorem profile_interior_no_adj {n : ℕ} (P : Profile n) {C : Diagram} {v : ℤ × ℤ}
    (hv : C = translate v P.cells) (h : CellOnlyInterior C) {x y : ℤ × ℤ}
    (hx : x ∈ (P.cells.filter fun z => z + eCell ∈ P.cells))
    (hy : y ∈ (P.cells.filter fun z => z + eCell ∈ P.cells)) (hxy : CellAdj x y) : False := by
  refine not_adj_of_cellOnly h (x := x + v) (y := y + v) ?_ ?_ ((cellAdj_add v x y).2 hxy)
  · rw [hv, filter_interior_translate]
    exact mem_translate_add hx
  · rw [hv, filter_interior_translate]
    exact mem_translate_add hy

/-- **The gaps of a cell-only profile are at most one.** -/
theorem g_le_one_cellOnly {n : ℕ} (P : Profile n) {C : Diagram} {v : ℤ × ℤ}
    (hv : C = translate v P.cells) (h : CellOnlyInterior C) (a : Fin n) : P.g a ≤ 1 := by
  by_contra hg
  push Not at hg
  have hga := P.xi_succ_sub_zeta_castSucc a
  set b0 := P.zeta a.castSucc + a with hb0
  have hx : ((a : ℤ), b0) ∈ (P.cells.filter fun z => z + eCell ∈ P.cells) :=
    (mem_interior_profileCells P _ _).2 ⟨a, rfl, le_rfl, by omega⟩
  have hy : ((a : ℤ), b0 + 1) ∈ (P.cells.filter fun z => z + eCell ∈ P.cells) :=
    (mem_interior_profileCells P _ _).2 ⟨a, rfl, by omega, by omega⟩
  exact profile_interior_no_adj P hv h hx hy (by unfold CellAdj; simp)

/-- **The interior row inequalities of a cell-only profile.** -/
theorem hint_cellOnly {n : ℕ} (P : Profile n) {C : Diagram} {v : ℤ × ℤ}
    (hv : C = translate v P.cells) (h : CellOnlyInterior C) :
    ∀ (a b : Fin n) (_ : (b : ℕ) = a + 1), P.g a + P.g b < P.r b.castSucc := by
  intro a b hab
  have ha := g_le_one_cellOnly P hv h a
  have hb := g_le_one_cellOnly P hv h b
  have hga := P.g_lt_succ a
  have hgb := P.g_lt_castSucc b
  have hsc : a.succ = b.castSucc := Fin.ext (by simp [hab])
  rw [hsc] at hga
  by_contra hcon
  push Not at hcon
  -- `g_a = g_b = 1` and `r_b = 2`: the two interior cells are vertically adjacent
  have h1 : P.g a = 1 := by omega
  have h2 : P.g b = 1 := by omega
  have hr : P.r b.castSucc = 2 := by omega
  have e1 := P.xi_succ_sub_zeta_castSucc a
  have e2 := P.xi_succ_sub_zeta_castSucc b
  have e3 := P.xi_sub_zeta b.castSucc
  rw [hsc] at e1
  have hbv : ((b : ℕ) : ℤ) = (a : ℤ) + 1 := by rw [hab]; push_cast; ring
  have hx : ((a : ℤ), P.zeta a.castSucc + a) ∈ (P.cells.filter fun z => z + eCell ∈ P.cells) :=
    (mem_interior_profileCells P _ _).2 ⟨a, rfl, le_rfl, by rw [hsc]; omega⟩
  have hy : ((b : ℤ), P.zeta b.castSucc + b) ∈ (P.cells.filter fun z => z + eCell ∈ P.cells) :=
    (mem_interior_profileCells P _ _).2 ⟨b, rfl, le_rfl, by omega⟩
  refine profile_interior_no_adj P hv h hx hy ?_
  unfold CellAdj
  simp only
  rw [hbv]
  have : P.zeta b.castSucc + ((a : ℤ) + 1) - (P.zeta a.castSucc + a) = 0 := by
    omega
  rw [show (a : ℤ) - ((a : ℤ) + 1) = -1 by ring, show P.zeta a.castSucc + (a : ℤ) -
    (P.zeta b.castSucc + ((a : ℤ) + 1)) = 0 by omega]
  simp

/-- **`κ(C) = h_1^c`** for a cell-only interior, `c` the number of interior components. -/
theorem kappa_cellOnly {C : Diagram} (hC : IsSkew C) (h : CellOnlyInterior C) :
    cellSchur (C.filter fun x => x + eCell ∈ C) =
      (X 1 : Lambda) ^ (edgeComponents (C.filter fun x => x + eCell ∈ C)).card := by
  set I := C.filter fun x => x + eCell ∈ C
  have hI : IsSkew I := CornerGluing.IsSkew.interior hC
  rw [cellSchur_eq_prod hI, ← Finset.prod_const]
  refine Finset.prod_congr rfl fun Z hZ => ?_
  obtain ⟨x, hx⟩ := component_nonempty hZ
  have hZ1 : Z = {x} := by
    have hc := h Z hZ
    have h1 : Z.card = 1 := by
      have := Finset.card_pos.2 ⟨x, hx⟩; omega
    obtain ⟨y, hy⟩ := Finset.card_eq_one.1 h1
    rw [hy] at hx ⊢
    rw [Finset.mem_singleton.1 hx]
  rw [hZ1, ← connectedSchur_of_isConnectedSkew (isConnectedSkew_singleton x),
    connectedSchur_singleton]

/-- **`κ` of the profile of a cell-only diagram**, as the complementary beta determinant. -/
theorem betaDet_cellOnly {n : ℕ} (P : Profile n) {C : Diagram} {v : ℤ × ℤ}
    (hv : C = translate v P.cells) (hC : IsSkew C) (h : CellOnlyInterior C) :
    CornerGluing.betaDet (fun i : Fin n => P.xi i.succ) (fun i : Fin n => P.zeta i.castSucc) =
      (X 1 : Lambda) ^ (edgeComponents (C.filter fun x => x + eCell ∈ C)).card := by
  have h1 := CornerGluing.Profile.minorDet_eq_interiorSchur (toCornerProfile P)
  rw [← kappa_cellOnly hC h]
  refine h1.trans ?_
  have hPs : IsSkew (P.cells.filter fun x => x + eCell ∈ P.cells) :=
    CornerGluing.IsSkew.interior P.isSkew_cells
  have e : (C.filter fun x => x + eCell ∈ C) =
      translate v (P.cells.filter fun x => x + eCell ∈ P.cells) := by
    rw [hv, filter_interior_translate]
  rw [e, cellSchur_translate, skewCellSchur_eq_corner hPs]
  rfl

end SkewRibbonPeriod
