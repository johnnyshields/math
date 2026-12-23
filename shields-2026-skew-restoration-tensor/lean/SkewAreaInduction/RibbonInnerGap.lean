-- TODO-COPIED: skew-area-induction/lean/SkewAreaInduction/RibbonInnerGap.lean (closure of the rooted-key invariance theorem the paper consumes)
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewAreaInduction/RibbonInnerGap.lean (dependency closure of the cell admission)
import SkewAreaInduction.ChildKeys

/-!
# Uniform interior inventory with a ribbon source inner

Formalizes `lem:ribbon-inner-uniform` and the O1 exclusion in `prop:discrete-strict`.
Corner transport identifies the candidate interior components and their multiplicities.
A positive-width candidate mark would divide the common corner at any zero row gap of
the supplied outer, but neither prime base on the source side can have the mark’s span.
-/

namespace SkewAreaInduction

open SkewGluing
open SkewRibbonPeriod (toCornerMark toCornerMark_isLegal cornerCellSchur_eq)
open SkewCornerDescent.Matrix (polynomialSpan polynomialSpan_le_of_dvd)

private theorem numRows_interior_translate_cells {n : ℕ} (P : Profile n) (v : ℤ × ℤ) :
    numRows (CornerGluing.diagramInterior (translate v P.cells)) =
      (Finset.univ.filter fun j : Fin n => 0 < P.g j).card := by
  classical
  let row : Fin n → ℤ := fun j => (j : ℤ) + v.1
  have hrows : (CornerGluing.diagramInterior (translate v P.cells)).image Prod.fst =
      (Finset.univ.filter fun j : Fin n => 0 < P.g j).image row := by
    change (CornerGluing.diagramInterior (CornerGluing.translate v P.cells)).image Prod.fst = _
    rw [CornerGluing.interior_translate]
    simp only [CornerGluing.translate, Finset.image_image]
    ext a
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.comp_apply, Prod.fst_add]
    constructor
    · rintro ⟨⟨r, b⟩, hmem, ha⟩
      obtain ⟨j, hj, hlo, hhi⟩ := (mem_southeastInterior_cells_iff P r b).mp hmem
      have hj' : (j : ℤ) = r := hj
      exact ⟨j, by omega, by change (j : ℤ) + v.1 = a; rw [hj']; exact ha⟩
    · rintro ⟨j, hg, rfl⟩
      refine ⟨((j : ℤ), P.zeta j.castSucc + (j : ℕ)), ?_, rfl⟩
      exact (mem_southeastInterior_cells_castSucc P j _).mpr ⟨le_rfl, by omega⟩
  have hinj : Function.Injective row := by
    intro i j h
    apply Fin.ext
    change (i : ℤ) + v.1 = (j : ℤ) + v.1 at h
    omega
  change ((CornerGluing.diagramInterior (translate v P.cells)).image Prod.fst).card = _
  rw [hrows, Finset.card_image_of_injective _ hinj]

/-- The exponent of the mark in actual corner transport counts the zero gaps of the outer's
profile. By `cellProfile_spec`, each profile gap is the actual overlap minus one. -/
theorem row_transport_exponent_eq_card_zero_gaps {C : Diagram} (hC : IsConnectedSkew C) :
    (C.image Prod.fst).card - 1 - ((CornerGluing.diagramInterior C).image Prod.fst).card =
      (Finset.univ.filter fun j : Fin (cellProfile C).1 => (cellProfile C).2.g j = 0).card := by
  classical
  obtain ⟨v, hv⟩ := hC.exists_translate_cells
  change numRows C - 1 - numRows (CornerGluing.diagramInterior C) = _
  conv_lhs => rw [hv]
  rw [numRows_translate_cells, numRows_interior_translate_cells]
  have hcount := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (cellProfile C).1))) (fun j => 0 < (cellProfile C).2.g j)
  simp only [not_lt, Nat.le_zero, Finset.card_univ, Fintype.card_fin] at hcount
  omega

private theorem normalA_eq_cellSchur_mark {ω : MarkedInner} (hω : ω.IsLegal) :
    (toCornerMark ω).normalA (toCornerMark_isLegal hω) = cellSchur ω.W := by
  by_cases hw : ω.W.Nonempty
  · have hw' : (toCornerMark ω).W.Nonempty := hw
    simp only [CornerGluing.MarkedInner.normalA, dite_eq_left hw', CornerGluing.MarkedInner.markA,
      cornerCellSchur_eq]
    rfl
  · have hw' : ¬ (toCornerMark ω).W.Nonempty := hw
    have he := Finset.not_nonempty_iff_eq_empty.mp hw
    simp only [CornerGluing.MarkedInner.normalA, dite_eq_right hw', he, cellSchur_empty]

private theorem ribbon_normalizers_eq_one {ω : CornerGluing.MarkedInner} (h : ω.IsLegal)
    (hI : CornerGluing.diagramInterior ω.E = ∅) :
    ω.normalTheta h = 1 ∧ ω.normalB h = 1 ∧ ω.normalC h = 1 := by
  by_cases hw : ω.W.Nonempty
  · have hl : ω.lowerCap = ∅ := by simp [CornerGluing.MarkedInner.lowerCap, hI]
    have hu : ω.upperCap = ∅ := by simp [CornerGluing.MarkedInner.upperCap, hI]
    have hm : CornerGluing.diagramInterior ω.middle = ∅ := by
      have he := h.interior_eq_caps hw
      rw [hI, hl, hu, Finset.empty_union, Finset.union_empty] at he
      exact he.symm
    have hh : ω.hatMarkWindow = ∅ := by
      simp [h.hatMarkWindow_eq_caps hw, hl, hu, CornerGluing.translate]
    simp only [CornerGluing.MarkedInner.normalTheta, CornerGluing.MarkedInner.normalB,
      CornerGluing.MarkedInner.normalC, dite_eq_left hw, CornerGluing.MarkedInner.capTheta,
      CornerGluing.MarkedInner.hatMarkB, CornerGluing.MarkedInner.middleCofactor,
      cornerCellSchur_eq, hl, hu, hh, hm, cellSchur_empty, mul_one, and_self]
  · simp only [CornerGluing.MarkedInner.normalTheta, CornerGluing.MarkedInner.normalB,
      CornerGluing.MarkedInner.normalC, dite_eq_right hw, cornerCellSchur_eq, hI, cellSchur_empty,
      and_self]

private theorem ribbon_source_corner {χ : Chart} (hχ : χ.IsProperLegal)
    (hdisc : HasDiscreteInterior χ.D) (hI : SkewRibbonPeriod.interior χ.ω.E = ∅) :
    cellSchur (SkewRibbonPeriod.interior χ.parent) =
      cellSchur χ.ω.W ^ ((χ.D.image Prod.fst).card - 1 -
        ((CornerGluing.diagramInterior χ.D).image Prod.fst).card) *
      cellSchur χ.ω.E ^ (edgeComponents (SkewRibbonPeriod.interior χ.D)).card := by
  have hω := hχ.2.2.2
  obtain ⟨ht, hb, hc⟩ := ribbon_normalizers_eq_one (toCornerMark_isLegal hω) hI
  have hprod : (∏ T ∈ edgeComponents (SkewRibbonPeriod.interior χ.D), cellSchur (χ.ω.compose T)) =
      cellSchur χ.ω.E ^ (edgeComponents (SkewRibbonPeriod.interior χ.D)).card := by
    calc
      _ = ∏ _T ∈ edgeComponents (SkewRibbonPeriod.interior χ.D), cellSchur χ.ω.E := by
        apply Finset.prod_congr rfl
        intro T hT
        obtain ⟨x, hx⟩ := component_nonempty hT
        have hxI := component_subset hT hx
        have hs := singleton_mem_edgeComponents_of_discrete hdisc hxI
        have he := (component_eq_of_mem hT hx).trans
          (component_eq_of_mem hs (Finset.mem_singleton_self x)).symm
        rw [he, MarkedInner.compose_singleton_outer, cellSchur_translate]
      _ = _ := by rw [Finset.prod_const]
  change cellSchur (SkewRibbonPeriod.interior (χ.ω.compose χ.D)) = _
  rw [SkewRibbonPeriod.corner_transport_skew hω hχ.1 hχ.2.1, SkewRibbonPeriod.childProduct_eq]
  simp only [CornerGluing.MarkedInner.transportScalar, ht, hb, hc, normalA_eq_cellSchur_mark hω,
    hprod, one_mul, one_pow, mul_one]

private theorem span_eq_of_connected_cellSchur_dvd {A B : Diagram} (hA : IsConnectedSkew A)
    (hB : IsConnectedSkew B) (hd : cellSchur A ∣ cellSchur B) : span A = span B := by
  have ha := SkewRibbonPeriod.irreducible_cellSchur_connected hA
  have hb := SkewRibbonPeriod.irreducible_cellSchur_connected hB
  have hab := ha.associated_of_dvd hb hd
  have hsp {D : Diagram} (hD : IsConnectedSkew D) : polynomialSpan (cellSchur D) = span D := by
    rw [SkewRibbonPeriod.cellSchur_eq_corner hD, CornerGluing.polynomialSpan_cellSchur hD]
    rfl
  simpa only [hsp hA, hsp hB] using le_antisymm (polynomialSpan_le_of_dvd hb.ne_zero hd)
    (polynomialSpan_le_of_dvd ha.ne_zero hab.symm.dvd)

private theorem mark_nonempty_of_width_pos {ω : MarkedInner} (hw : 0 < ω.width) : ω.W.Nonempty := by
  by_contra h
  have he := Finset.not_nonempty_iff_eq_empty.mp h
  simp [MarkedInner.width, span, contents, he] at hw

/-- The supplied candidate outer has no zero row gap (`lem:ribbon-inner-uniform`). In particular,
no change to the candidate chart is made for a vertical attachment. The proof does not need to
assume either mark is ordinary. -/
theorem ribbon_inner_no_zero_row_gap {F H : Diagram} {χ ψ : Chart}
    (hχ : χ.IsProperLegal) (hψ : ψ.IsProperLegal) (hF : χ.IsChartOf F) (hH : ψ.IsChartOf H)
    (hs : cellSchur F = cellSchur H) (hdisc : HasDiscreteInterior χ.D)
    (hne : (SkewRibbonPeriod.interior χ.D).Nonempty)
    (hribbon : SkewRibbonPeriod.interior χ.ω.E = ∅)
    (hpq : ψ.period < χ.period) (hnd : ¬ ψ.period ∣ χ.period) (hu : 0 < ψ.ω.width) :
    ∀ j : Fin (cellProfile ψ.D).1, 0 < (cellProfile ψ.D).2.g j := by
  have hω := hχ.2.2.2
  have hη := hψ.2.2.2
  have hE := hω.1.1
  have hparent : cellSchur (χ.ω.compose χ.D) = cellSchur (ψ.ω.compose ψ.D) := by
    rw [cellSchur_parent_eq hF, cellSchur_parent_eq hH, hs]
  obtain ⟨V, hV, hVs⟩ := exists_inner_child hχ hψ hparent hdisc hne hpq.le
  have hVc : IsConnectedSkew V :=
    isConnectedSkew_component (CornerGluing.IsSkew.interior hψ.1.1) hV
  have hspan := span_eq_of_cellSchur_eq hE (hη.isConnectedSkew_compose hVc) hVs
  have hwidthEq : χ.ω.period + (χ.ω.width : ℤ) = (span V : ℤ) * ψ.ω.period + ψ.ω.width := by
    rw [← hω.1.span_eq, ← MarkedInner.span_compose hVc hη, hspan]
  have hwidthNe : χ.ω.width ≠ ψ.ω.width := by
    intro he
    rw [he] at hwidthEq
    exact hnd ⟨(span V : ℤ), (add_right_cancel hwidthEq).trans (mul_comm _ _)⟩
  have hEt : χ.period ≤ (span χ.ω.E : ℤ) := by
    change χ.ω.period ≤ _
    rw [hω.1.span_eq]
    exact le_add_of_nonneg_right (Int.natCast_nonneg _)
  have hu_lt : ψ.ω.width < span χ.ω.E := by
    have huq : (ψ.ω.width : ℤ) < ψ.period := hη.2.2.1.2
    exact_mod_cast huq.trans (hpq.trans_le hEt)
  have hUw := mark_nonempty_of_width_pos hu
  have hU := (hη.isNonemptyMark hUw).2.1
  have hprime := (SkewRibbonPeriod.irreducible_cellSchur_connected hU).prime
  intro j
  by_contra hj
  have hj0 : (cellProfile ψ.D).2.g j = 0 := by omega
  have hexp : (ψ.D.image Prod.fst).card - 1 -
      ((CornerGluing.diagramInterior ψ.D).image Prod.fst).card ≠ 0 := by
    rw [row_transport_exponent_eq_card_zero_gaps hψ.1]
    exact (Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0⟩⟩).ne'
  have hd : cellSchur ψ.ω.W ∣ cellSchur (SkewRibbonPeriod.interior ψ.parent) := by
    change _ ∣ cellSchur (SkewRibbonPeriod.interior (ψ.ω.compose ψ.D))
    rw [SkewRibbonPeriod.corner_transport_skew hη hψ.1 hψ.2.1,
      CornerGluing.MarkedInner.transportScalar, normalA_eq_cellSchur_mark hη]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_pow_self _ hexp) _) _) _) _
  have hcorn := SkewRibbonPeriod.interiorSchur_eq_of_cellSchur_eq
    (hω.isConnectedSkew_compose hχ.1) (hη.isConnectedSkew_compose hψ.1) hparent
  simp only [cornerCellSchur_eq] at hcorn
  change cellSchur (SkewRibbonPeriod.interior χ.parent) =
    cellSchur (SkewRibbonPeriod.interior ψ.parent) at hcorn
  rw [← hcorn, ribbon_source_corner hχ hdisc hribbon] at hd
  rcases hprime.dvd_mul.mp hd with hA | hchild
  · have hA' := hprime.dvd_of_dvd_pow hA
    by_cases hW : χ.ω.W.Nonempty
    · have hWc := (hω.isNonemptyMark hW).2.1
      exact hwidthNe (span_eq_of_connected_cellSchur_dvd hU hWc hA').symm
    · rw [Finset.not_nonempty_iff_eq_empty.mp hW, cellSchur_empty] at hA'
      exact hprime.not_dvd_one hA'
  · exact hu_lt.ne (span_eq_of_connected_cellSchur_dvd hU hE (hprime.dvd_of_dvd_pow hchild))

private theorem mem_interior_antitranspose_iff {D : Diagram} {x : ℤ × ℤ} :
    x ∈ SkewRibbonPeriod.interior (antitranspose D) ↔
      atVec x - eCell ∈ SkewRibbonPeriod.interior D := by
  simp only [SkewRibbonPeriod.interior, Finset.mem_filter, mem_antitranspose', atVec_add,
    atVec_eCell, ← sub_eq_add_neg, sub_add_cancel]
  exact and_comm

/-- The same conclusion in the readout API, which additionally admits the vertical empty source.
That source has an equal-parent horizontal presentation; the positive-width candidate is still
used in its original chart. -/
theorem ribbon_inner_no_zero_row_gap_readout {F H : Diagram} {χ ψ : Chart}
    (hχ : χ.IsProperReadoutLegal) (hψ : ψ.IsProperReadoutLegal)
    (hF : χ.IsChartOf F) (hH : ψ.IsChartOf H) (hs : cellSchur F = cellSchur H)
    (hdisc : HasDiscreteInterior χ.D) (hne : (SkewRibbonPeriod.interior χ.D).Nonempty)
    (hribbon : SkewRibbonPeriod.interior χ.ω.E = ∅)
    (hpq : ψ.period < χ.period) (hnd : ¬ ψ.period ∣ χ.period) (hu : 0 < ψ.ω.width) :
    ∀ j : Fin (cellProfile ψ.D).1, 0 < (cellProfile ψ.D).2.g j := by
  have hψ' : ψ.IsProperLegal := ⟨hψ.1, hψ.2.1, hψ.2.2.1,
    (MarkedInner.readoutLegal_iff_of_nonempty (mark_nonempty_of_width_pos hu)).mp hψ.2.2.2⟩
  rcases hχ.2.2.2 with hω | ⟨hE, he⟩
  · exact ribbon_inner_no_zero_row_gap ⟨hχ.1, hχ.2.1, hχ.2.2.1, hω⟩ hψ' hF hH hs hdisc
      hne hribbon hpq hnd hu
  · let κ : Chart := ⟨antitranspose χ.D, emptyMarkH χ.ω.E⟩
    have hκcard : 2 ≤ (antitranspose χ.D).card := by
      rw [card_antitranspose]
      exact hχ.2.1
    have hκ : κ.IsProperLegal :=
      ⟨isConnectedSkew_antitranspose hχ.1, hκcard, hχ.2.2.1, emptyMarkH_isLegal hE⟩
    have hper : χ.period = κ.period :=
      (congrArg MarkedInner.period he).trans (SkewMarkedFactor.MarkAtlas.empty_period_eq _)
    have hpar : κ.parent = χ.parent := by
      have h := SkewMarkedFactor.ordinary_mark_gauge (MarkedInner.emptyMarkH_readoutLegal hE)
        (MarkedInner.emptyMarkV_readoutLegal hE) rfl (SkewMarkedFactor.MarkAtlas.empty_period_eq _)
        rfl rfl (antitranspose_nonempty_iff.mpr hχ.1.2.1)
      have hgauge : κ.parent = (emptyMarkV χ.ω.E).compose χ.D := by
        change (emptyMarkH χ.ω.E).compose (antitranspose χ.D) =
          (emptyMarkV χ.ω.E).compose χ.D
        simpa only [antitranspose_antitranspose] using h
      exact hgauge.trans
        (congrArg (fun η : MarkedInner => η.compose χ.D) he).symm
    have hκF : κ.IsChartOf F := by
      obtain ⟨v, hv⟩ := hF
      exact ⟨v, by rw [hpar, hv]⟩
    have hκdisc : HasDiscreteInterior κ.D := by
      intro x hx y hy hadj
      exact hdisc _ (mem_interior_antitranspose_iff.mp hx) _ (mem_interior_antitranspose_iff.mp hy)
        (by simpa only [sub_eq_add_neg] using
          (cellAdj_add_iff (-eCell) (atVec x) (atVec y)).mpr (cellAdj_atVec_iff.mpr hadj))
    have hκne : (SkewRibbonPeriod.interior κ.D).Nonempty := by
      obtain ⟨x, hx⟩ := hne
      refine ⟨atVec (x + eCell), mem_interior_antitranspose_iff.mpr ?_⟩
      simpa only [atVec_atVec, add_sub_cancel_right] using hx
    rw [hper] at hpq hnd
    exact ribbon_inner_no_zero_row_gap hκ hψ' hκF hH hs hκdisc hκne hribbon hpq hnd hu

/-- O1 in `prop:discrete-strict`: an actual zero row gap of the supplied candidate contradicts
Schur equality in the strict nondividing ribbon-inner comparison. -/
theorem o1_excluded {F H : Diagram} {χ ψ : Chart}
    (hχ : χ.IsProperReadoutLegal) (hψ : ψ.IsProperReadoutLegal)
    (hF : χ.IsChartOf F) (hH : ψ.IsChartOf H) (hs : cellSchur F = cellSchur H)
    (hdisc : HasDiscreteInterior χ.D) (hne : (SkewRibbonPeriod.interior χ.D).Nonempty)
    (hribbon : SkewRibbonPeriod.interior χ.ω.E = ∅)
    (hpq : ψ.period < χ.period) (hnd : ¬ ψ.period ∣ χ.period) (hu : 0 < ψ.ω.width)
    (hzero : ∃ j : Fin (cellProfile ψ.D).1, (cellProfile ψ.D).2.g j = 0) : False := by
  obtain ⟨j, hj⟩ := hzero
  exact (ribbon_inner_no_zero_row_gap_readout hχ hψ hF hH hs hdisc hne hribbon hpq hnd hu j).ne' hj

/-- The supplied candidate interior has exactly as many components as the source interior.
Every candidate component is a ribbon with transported child of Schur function `s_E`, and
the candidate corner is the corresponding power of one of the common component functions. -/
def RibbonInnerInventory (χ ψ : Chart) : Prop :=
  (edgeComponents (SkewRibbonPeriod.interior ψ.D)).card =
      (edgeComponents (SkewRibbonPeriod.interior χ.D)).card ∧
  (∀ T ∈ edgeComponents (SkewRibbonPeriod.interior ψ.D),
      cellSchur (ψ.ω.compose T) = cellSchur χ.ω.E ∧ SkewRibbonPeriod.interior T = ∅) ∧
  ∃ V ∈ edgeComponents (SkewRibbonPeriod.interior ψ.D),
    (∀ T ∈ edgeComponents (SkewRibbonPeriod.interior ψ.D), cellSchur T = cellSchur V) ∧
    cellSchur (SkewRibbonPeriod.interior ψ.D) =
      cellSchur V ^ (edgeComponents (SkewRibbonPeriod.interior χ.D)).card

private theorem ribbon_inventory_eq_exponent {R : Type*} [CommSemiring R] [IsDomain R]
    {f a b : R} (hf : Prime f) (ha : ¬ f ∣ a) (hb : ¬ f ∣ b) {m n : ℕ}
    (heq : a * f ^ m = b * f ^ n) : m = n := by
  have not_lt {a b : R} {m n : ℕ} (ha : ¬ f ∣ a)
      (he : a * f ^ m = b * f ^ n) : ¬ m < n := by
    intro hlt
    obtain ⟨k, hk⟩ : ∃ k : ℕ, n = m + (k + 1) := ⟨n - m - 1, by omega⟩
    rw [hk, pow_add] at he
    have hc : a * f ^ m = (b * f ^ (k + 1)) * f ^ m := he.trans (by ac_rfl)
    have hab := mul_right_cancel₀ (pow_ne_zero _ hf.ne_zero) hc
    apply ha
    rw [hab, pow_succ]
    exact ⟨b * f ^ k, by ac_rfl⟩
  exact le_antisymm (Nat.le_of_not_gt (not_lt hb heq.symm)) (Nat.le_of_not_gt (not_lt ha heq))

private theorem ribbon_inventory_corner_power {D V : Diagram} (hD : IsSkew D)
    (hV : ∀ T ∈ edgeComponents (SkewRibbonPeriod.interior D), cellSchur T = cellSchur V) :
    cellSchur (SkewRibbonPeriod.interior D) =
      cellSchur V ^ (edgeComponents (SkewRibbonPeriod.interior D)).card := by
  have hI : IsSkew (SkewRibbonPeriod.interior D) := CornerGluing.IsSkew.interior hD
  rw [cellSchur_eq_prod hI,
    ← Finset.prod_const (s := edgeComponents (SkewRibbonPeriod.interior D))]
  refine Finset.prod_congr rfl fun T hT => ?_
  have hTc := isConnectedSkew_component (CornerGluing.IsSkew.interior hD) hT
  exact (cellSchur_of_isConnectedSkew hTc).symm.trans (hV T hT)

/-- Uniform ribbon inventory in the gluing domain (`lem:ribbon-inner-uniform`). The span
restriction on the witnessing component is unnecessary: a singleton has empty interior. -/
theorem ribbon_inner_inventory {χ ψ : Chart} (hχ : χ.IsProperLegal) (hψ : ψ.IsProperLegal)
    (hs : cellSchur χ.parent = cellSchur ψ.parent)
    (hdisc : HasDiscreteInterior χ.D) (hne : (SkewRibbonPeriod.interior χ.D).Nonempty)
    (hribbon : SkewRibbonPeriod.interior χ.ω.E = ∅)
    (hpq : ψ.period < χ.period) (hnd : ¬ ψ.period ∣ χ.period) :
    RibbonInnerInventory χ ψ := by
  have hω := hχ.2.2.2
  have hη := hψ.2.2.2
  have hE := hω.1.1
  let f := cellSchur χ.ω.E
  let m := (edgeComponents (SkewRibbonPeriod.interior χ.D)).card
  let n := (edgeComponents (SkewRibbonPeriod.interior ψ.D)).card
  let A := cellSchur χ.ω.W ^ ((χ.D.image Prod.fst).card - 1 -
    ((CornerGluing.diagramInterior χ.D).image Prod.fst).card)
  let B := (toCornerMark ψ.ω).transportScalar (toCornerMark_isLegal hη) ψ.D
  have hf : Irreducible f := SkewRibbonPeriod.irreducible_cellSchur_connected hE
  have hsource : cellSchur (SkewRibbonPeriod.interior χ.parent) = A * f ^ m :=
    ribbon_source_corner hχ hdisc hribbon
  have hcorner : cellSchur (SkewRibbonPeriod.interior χ.parent) =
      cellSchur (SkewRibbonPeriod.interior ψ.parent) := by
    have hF := hω.isConnectedSkew_compose hχ.1
    have hH := hη.isConnectedSkew_compose hψ.1
    rw [SkewRibbonPeriod.cellSchur_eq_corner_skew (D := SkewRibbonPeriod.interior χ.parent)
        (CornerGluing.IsSkew.interior hF.1),
      SkewRibbonPeriod.cellSchur_eq_corner_skew (D := SkewRibbonPeriod.interior ψ.parent)
        (CornerGluing.IsSkew.interior hH.1)]
    exact SkewRibbonPeriod.interiorSchur_eq_of_cellSchur_eq hF hH hs
  obtain ⟨V, hV, hVs⟩ := exists_inner_child hχ hψ hs hdisc hne hpq.le
  have hcomp (T : Diagram) (hT : T ∈ edgeComponents (SkewRibbonPeriod.interior ψ.D)) :
      IsConnectedSkew T := isConnectedSkew_component (CornerGluing.IsSkew.interior hψ.1.1) hT
  have hVc := hcomp V hV
  have hVcomp := hη.isConnectedSkew_compose hVc
  have hVspan : (span V : ℤ) * ψ.ω.period + ψ.ω.width = χ.ω.period + χ.ω.width := by
    rw [← MarkedInner.span_compose hVc hη, ← hω.1.span_eq]
    exact_mod_cast (span_eq_of_cellSchur_eq hE hVcomp hVs).symm
  have hcandidate : cellSchur (SkewRibbonPeriod.interior ψ.parent) =
      B * ∏ T ∈ edgeComponents (SkewRibbonPeriod.interior ψ.D), cellSchur (ψ.ω.compose T) := by
    change cellSchur (SkewRibbonPeriod.interior (ψ.ω.compose ψ.D)) = _
    rw [SkewRibbonPeriod.corner_transport_skew hη hψ.1 hψ.2.1, SkewRibbonPeriod.childProduct_eq]
  have hchild (T : Diagram) (hT : T ∈ edgeComponents (SkewRibbonPeriod.interior ψ.D)) :
      cellSchur (ψ.ω.compose T) = f := by
    have hTc := hcomp T hT
    have hX := hη.isConnectedSkew_compose hTc
    have hXirr := SkewRibbonPeriod.irreducible_cellSchur_connected hX
    have hd : cellSchur (ψ.ω.compose T) ∣ cellSchur (SkewRibbonPeriod.interior ψ.parent) := by
      rw [hcandidate]
      exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hT) _
    rw [← hcorner, hsource] at hd
    have hnot : ¬ cellSchur (ψ.ω.compose T) ∣ A := by
      intro hA
      have hmark := hXirr.prime.dvd_of_dvd_pow hA
      by_cases hW : χ.ω.W.Nonempty
      · have hWc := (hω.isNonemptyMark hW).2.1
        have hTspan : (span T : ℤ) * ψ.ω.period + ψ.ω.width = χ.ω.width := by
          rw [← MarkedInner.span_compose hTc hη]
          change (span (ψ.ω.compose T) : ℤ) = (span χ.ω.W : ℤ)
          exact_mod_cast span_eq_of_connected_cellSchur_dvd hX hWc hmark
        apply hnd
        refine ⟨(span V : ℤ) - span T, ?_⟩
        change χ.ω.period = ψ.ω.period * ((span V : ℤ) - span T)
        calc
          χ.ω.period = ((span V : ℤ) * ψ.ω.period + ψ.ω.width) -
              ((span T : ℤ) * ψ.ω.period + ψ.ω.width) := by
            rw [hVspan, hTspan, add_sub_cancel_right]
          _ = _ := by ring
      · rw [Finset.not_nonempty_iff_eq_empty.mp hW, cellSchur_empty] at hmark
        exact hXirr.prime.not_dvd_one hmark
    have hass : Associated (cellSchur (ψ.ω.compose T)) (cellSchur χ.ω.E) :=
      hXirr.associated_of_dvd hf
        (hXirr.prime.dvd_of_dvd_pow ((hXirr.prime.dvd_mul.mp hd).resolve_left hnot))
    change cellSchur (ψ.ω.compose T) = cellSchur χ.ω.E
    rw [SkewRibbonPeriod.cellSchur_eq_corner hX, SkewRibbonPeriod.cellSchur_eq_corner hE] at hass ⊢
    exact CornerGluing.cellSchur_eq_of_associated _ _ hass
  have hprod : (∏ T ∈ edgeComponents (SkewRibbonPeriod.interior ψ.D),
      cellSchur (ψ.ω.compose T)) = f ^ n := by
    calc
      _ = ∏ _T ∈ edgeComponents (SkewRibbonPeriod.interior ψ.D), f :=
        Finset.prod_congr rfl hchild
      _ = _ := Finset.prod_const f
  have hpowers : A * f ^ m = B * f ^ n :=
    hsource.symm.trans (hcorner.trans (hcandidate.trans (congrArg (fun x => B * x) hprod)))
  have hA : ¬ f ∣ A := by
    intro hd
    have hmark := hf.prime.dvd_of_dvd_pow hd
    change cellSchur χ.ω.E ∣ cellSchur χ.ω.W at hmark
    by_cases hW : χ.ω.W.Nonempty
    · have hWc := (hω.isNonemptyMark hW).2.1
      have hsp : (span χ.ω.E : ℤ) = χ.ω.width := by
        change (span χ.ω.E : ℤ) = (span χ.ω.W : ℤ)
        exact_mod_cast span_eq_of_connected_cellSchur_dvd hE hWc hmark
      rw [hω.1.span_eq] at hsp
      have := hω.period_pos
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hW, cellSchur_empty] at hmark
      exact hf.prime.not_dvd_one hmark
  have hB : ¬ f ∣ B := by
    refine CornerGluing.MarkedInner.IsLegal.not_dvd_transportScalar _ ψ.D ?_
    change ψ.ω.period ≤ (polynomialSpan (cellSchur χ.ω.E) : ℤ)
    rw [SkewRibbonPeriod.cellSchur_eq_corner hE, CornerGluing.polynomialSpan_cellSchur hE]
    change ψ.ω.period ≤ (span χ.ω.E : ℤ)
    rw [hω.1.span_eq]
    exact hpq.le.trans (le_add_of_nonneg_right (Int.natCast_nonneg _))
  have hcount : n = m := (ribbon_inventory_eq_exponent hf.prime hA hB hpowers).symm
  have houter (T : Diagram) (hT : T ∈ edgeComponents (SkewRibbonPeriod.interior ψ.D)) :
      cellSchur T = cellSchur V :=
    SkewRibbonPeriod.faithful hη (hcomp T hT) hVc ((hchild T hT).trans hVs)
  have hrib (T : Diagram) (hT : T ∈ edgeComponents (SkewRibbonPeriod.interior ψ.D)) :
      SkewRibbonPeriod.interior T = ∅ := by
    by_contra hneT
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hneT
    obtain ⟨hx₁, hx₂⟩ := Finset.mem_filter.mp hx
    have hxy : x ≠ x + eCell := by
      intro he
      have he' := congrArg Prod.fst he
      simp only [Prod.fst_add, eCell] at he'
      omega
    have hT2 : 2 ≤ T.card := Finset.one_lt_card.mpr ⟨x, hx₁, x + eCell, hx₂, hxy⟩
    have hlow : SkewRibbonPeriod.LowCorner χ.ω.E 0 := by
      intro T' hT'
      rw [hribbon, edgeComponents_empty] at hT'
      simp at hT'
    have hTc := hcomp T hT
    exact hneT (SkewRibbonPeriod.outer_ribbon_of_lowCorner hη hTc hT2 (g := 0)
      (by simpa only [Nat.cast_zero] using hη.period_pos.le)
      (SkewRibbonPeriod.lowCorner_of_cellSchur_eq hE (hη.isConnectedSkew_compose hTc)
        (hchild T hT).symm hlow))
  refine ⟨hcount, fun T hT => ⟨hchild T hT, hrib T hT⟩, V, hV, houter, ?_⟩
  exact (ribbon_inventory_corner_power hψ.1.1 houter).trans
    (congrArg (fun k => cellSchur V ^ k) hcount)

private theorem ribbon_inventory_interior_antitranspose (D : Diagram) :
    SkewRibbonPeriod.interior (antitranspose D) =
      translate (-eCell) (antitranspose (SkewRibbonPeriod.interior D)) := by
  ext x
  rw [mem_translate, mem_antitranspose']
  simp only [SkewRibbonPeriod.interior, Finset.mem_filter, mem_antitranspose', atVec_add,
    atVec_eCell, sub_neg_eq_add, ← sub_eq_add_neg, sub_add_cancel]
  exact and_comm

private theorem ribbon_inventory_components_antitranspose (D : Diagram) :
    edgeComponents (SkewRibbonPeriod.interior (antitranspose D)) =
      (edgeComponents (SkewRibbonPeriod.interior D)).image
        (fun T => translate (-eCell) (antitranspose T)) := by
  rw [ribbon_inventory_interior_antitranspose, antitranspose_eq_rotate_transpose,
    edgeComponents_translate, edgeComponents_rotate, edgeComponents_transpose,
    Finset.image_image, Finset.image_image]
  apply congrArg (fun f => (edgeComponents (SkewRibbonPeriod.interior D)).image f)
  funext T
  rw [antitranspose_eq_rotate_transpose]
  rfl

private theorem ribbon_inventory_count_antitranspose (D : Diagram) :
    (edgeComponents (SkewRibbonPeriod.interior (antitranspose D))).card =
      (edgeComponents (SkewRibbonPeriod.interior D)).card := by
  rw [ribbon_inventory_components_antitranspose]
  apply Finset.card_image_of_injective
  exact (translate_injective' (-eCell)).comp antitranspose_injective

private theorem ribbon_inventory_ribbon_antitranspose (T : Diagram)
    (h : SkewRibbonPeriod.interior (translate (-eCell) (antitranspose T)) = ∅) :
    SkewRibbonPeriod.interior T = ∅ := by
  have h' : SkewRibbonPeriod.interior (antitranspose T) = ∅ :=
    (SkewRibbonPeriod.interior_translate_eq_empty (-eCell)).mp h
  have he := ribbon_inventory_interior_antitranspose T
  rw [h'] at he
  by_contra hn
  have hne := Finset.nonempty_iff_ne_empty.mpr hn
  have hne' : (translate (-eCell) (antitranspose (SkewRibbonPeriod.interior T))).Nonempty :=
    (hne.image _).image _
  exact hne'.ne_empty he.symm

private def horizontalEmptyChart (χ : Chart) : Chart := ⟨antitranspose χ.D, emptyMarkH χ.ω.E⟩

private theorem horizontal_empty_chart_legal {χ : Chart} (hχ : χ.IsProperReadoutLegal)
    (hE : IsConnectedSkew χ.ω.E) : (horizontalEmptyChart χ).IsProperLegal :=
  ⟨isConnectedSkew_antitranspose hχ.1, by rw [show (horizontalEmptyChart χ).D.card =
      χ.D.card from card_antitranspose χ.D]; exact hχ.2.1,
    hχ.2.2.1, emptyMarkH_isLegal hE⟩

private theorem horizontal_empty_chart_period {χ : Chart} (he : χ.ω = emptyMarkV χ.ω.E) :
    χ.period = (horizontalEmptyChart χ).period :=
  (congrArg MarkedInner.period he).trans (SkewMarkedFactor.MarkAtlas.empty_period_eq _)

private theorem horizontal_empty_chart_parent {χ : Chart} (hχ : IsConnectedSkew χ.D)
    (he : χ.ω = emptyMarkV χ.ω.E) : (horizontalEmptyChart χ).parent = χ.parent := by
  change (emptyMarkH χ.ω.E).compose (antitranspose χ.D) = χ.ω.compose χ.D
  rw [compose_emptyMarks_antitranspose (antitranspose_nonempty_iff.mpr hχ.2.1),
    antitranspose_antitranspose]
  exact (congrArg (fun η : MarkedInner => η.compose χ.D) he).symm

private theorem ribbon_inventory_readout_source {χ ψ : Chart} (hχ : χ.IsProperReadoutLegal)
    (hψ : ψ.IsProperLegal) (hs : cellSchur χ.parent = cellSchur ψ.parent)
    (hdisc : HasDiscreteInterior χ.D) (hne : (SkewRibbonPeriod.interior χ.D).Nonempty)
    (hribbon : SkewRibbonPeriod.interior χ.ω.E = ∅)
    (hpq : ψ.period < χ.period) (hnd : ¬ ψ.period ∣ χ.period) :
    RibbonInnerInventory χ ψ := by
  rcases hχ.2.2.2 with hω | ⟨hE, he⟩
  · exact ribbon_inner_inventory ⟨hχ.1, hχ.2.1, hχ.2.2.1, hω⟩ hψ hs hdisc hne hribbon hpq hnd
  · obtain ⟨p, hp⟩ := hne
    have hκne : (SkewRibbonPeriod.interior (horizontalEmptyChart χ).D).Nonempty := by
      refine ⟨atVec (p + eCell), mem_interior_antitranspose_iff.mpr ?_⟩
      simpa only [atVec_atVec, add_sub_cancel_right] using hp
    have hκdisc : HasDiscreteInterior (horizontalEmptyChart χ).D := by
      intro x hx y hy hadj
      exact hdisc _ (mem_interior_antitranspose_iff.mp hx) _ (mem_interior_antitranspose_iff.mp hy)
        (by simpa only [sub_eq_add_neg] using
          (cellAdj_add_iff (-eCell) (atVec x) (atVec y)).mpr (cellAdj_atVec_iff.mpr hadj))
    have hp' := horizontal_empty_chart_period he
    rw [hp'] at hpq hnd
    have hpar := horizontal_empty_chart_parent hχ.1 he
    have h := ribbon_inner_inventory (horizontal_empty_chart_legal hχ hE) hψ
      ((congrArg cellSchur hpar).trans hs) hκdisc hκne hribbon hpq hnd
    obtain ⟨hc, hchild, V, hV, hout, hpow⟩ := h
    have hcount := ribbon_inventory_count_antitranspose χ.D
    exact ⟨hc.trans hcount, hchild, V, hV, hout,
      hpow.trans (congrArg (fun k => cellSchur V ^ k) hcount)⟩

/-- Uniform ribbon inventory on the actual supplied outers, including either empty reading.
In the vertical empty case the component bijection, not just the equal-parent chart, is used. -/
theorem ribbon_inner_inventory_readout {χ ψ : Chart}
    (hχ : χ.IsProperReadoutLegal) (hψ : ψ.IsProperReadoutLegal)
    (hs : cellSchur χ.parent = cellSchur ψ.parent)
    (hdisc : HasDiscreteInterior χ.D) (hne : (SkewRibbonPeriod.interior χ.D).Nonempty)
    (hribbon : SkewRibbonPeriod.interior χ.ω.E = ∅)
    (hpq : ψ.period < χ.period) (hnd : ¬ ψ.period ∣ χ.period) :
    RibbonInnerInventory χ ψ := by
  rcases hψ.2.2.2 with hη | ⟨hU, he⟩
  · exact ribbon_inventory_readout_source hχ ⟨hψ.1, hψ.2.1, hψ.2.2.1, hη⟩
      hs hdisc hne hribbon hpq hnd
  · let κ := horizontalEmptyChart ψ
    let gauge : Diagram → Diagram := fun T => translate (-eCell) (antitranspose T)
    have himage : edgeComponents (SkewRibbonPeriod.interior κ.D) =
        (edgeComponents (SkewRibbonPeriod.interior ψ.D)).image gauge :=
      ribbon_inventory_components_antitranspose ψ.D
    have hmem (T : Diagram) (hT : T ∈ edgeComponents (SkewRibbonPeriod.interior ψ.D)) :
        gauge T ∈ edgeComponents (SkewRibbonPeriod.interior κ.D) := by
      rw [himage]
      exact Finset.mem_image_of_mem gauge hT
    have hmatch (T : Diagram) (hT : T ∈ edgeComponents (SkewRibbonPeriod.interior ψ.D)) :
        cellSchur (κ.ω.compose (gauge T)) = cellSchur (ψ.ω.compose T) := by
      have hT' := antitranspose_nonempty_iff.mpr (component_nonempty hT)
      change cellSchur ((emptyMarkH ψ.ω.E).compose (translate (-eCell) (antitranspose T))) = _
      rw [MarkedInner.compose_translate_outer (-eCell) hT', cellSchur_translate,
        compose_emptyMarks_antitranspose hT', antitranspose_antitranspose]
      exact congrArg (fun η : MarkedInner => cellSchur (η.compose T)) he.symm
    have hp' : ψ.period = κ.period := horizontal_empty_chart_period he
    rw [hp'] at hpq hnd
    have hpar := horizontal_empty_chart_parent hψ.1 he
    obtain ⟨hc, hchild, W, hW, hout, -⟩ := ribbon_inventory_readout_source
      hχ (horizontal_empty_chart_legal hψ hU) (hs.trans (congrArg cellSchur hpar.symm))
      hdisc hne hribbon hpq hnd
    rw [himage] at hW
    obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp hW
    have hcount : (edgeComponents (SkewRibbonPeriod.interior ψ.D)).card =
        (edgeComponents (SkewRibbonPeriod.interior χ.D)).card :=
      (ribbon_inventory_count_antitranspose ψ.D).symm.trans hc
    have hout' (T : Diagram) (hT : T ∈ edgeComponents (SkewRibbonPeriod.interior ψ.D)) :
        cellSchur T = cellSchur V := by
      have h := hout (gauge T) (hmem T hT)
      change cellSchur (translate (-eCell) (antitranspose T)) =
        cellSchur (translate (-eCell) (antitranspose V)) at h
      simp only [cellSchur_translate, cellSchur_antitranspose] at h
      exact schurInvolution_involutive.injective h
    refine ⟨hcount, ?_, V, hV, hout', ?_⟩
    · intro T hT
      obtain ⟨hsT, hrT⟩ := hchild (gauge T) (hmem T hT)
      exact ⟨(hmatch T hT).symm.trans hsT, ribbon_inventory_ribbon_antitranspose T hrT⟩
    · exact (ribbon_inventory_corner_power hψ.1.1 hout').trans
        (congrArg (fun k => cellSchur V ^ k) hcount)

/-- `lem:ribbon-inner-uniform`: the inventory and the positive row gaps of the supplied
positive-width candidate. Both ordinary readings are admitted. -/
theorem ribbon_inner_uniform_readout {F H : Diagram} {χ ψ : Chart}
    (hχ : χ.IsProperReadoutLegal) (hψ : ψ.IsProperReadoutLegal)
    (hF : χ.IsChartOf F) (hH : ψ.IsChartOf H) (hs : cellSchur F = cellSchur H)
    (hdisc : HasDiscreteInterior χ.D) (hne : (SkewRibbonPeriod.interior χ.D).Nonempty)
    (hribbon : SkewRibbonPeriod.interior χ.ω.E = ∅)
    (hpq : ψ.period < χ.period) (hnd : ¬ ψ.period ∣ χ.period) :
    RibbonInnerInventory χ ψ ∧ (0 < ψ.ω.width →
      ∀ j : Fin (cellProfile ψ.D).1, 0 < (cellProfile ψ.D).2.g j) := by
  have hparent : cellSchur χ.parent = cellSchur ψ.parent := by
    exact (cellSchur_parent_eq hF).trans (hs.trans (cellSchur_parent_eq hH).symm)
  exact ⟨ribbon_inner_inventory_readout hχ hψ hparent hdisc hne hribbon hpq hnd,
    ribbon_inner_no_zero_row_gap_readout hχ hψ hF hH hs hdisc hne hribbon hpq hnd⟩

end SkewAreaInduction
