-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/FilterColumn/ColumnFirstResponse.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/FilterColumn/ColumnFirstResponse.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/FilterColumn/ColumnFirstResponse.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.Filter.ResponseFromConstant

/-!
# The first response and the coefficient equation for a template with no core anchor

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Endpoint poles and outward boundary
defects" (`sec:poles`, `lem:first-response`) and section "The complete scalar and its second
channel" (`sec:response`, `lem:boolean`, `prop:clocks`).

`upper_phi_small` and the coefficient equations of `ResponseFromConstant` are stated for a row-kind
template.  Their proofs use the kind only to place every core column among the cap columns, which
holds for any kind as soon as the active index `σ` is not a core column: for the column and mixed
kinds the cap columns are the reference columns without `σ`.

* `NoCoreAnchor T`: the kind is `ordinaryRow` or `σ ∉ C₀`.
* `upper_phi_small_of_anchor`: `lem:first-response` on the upper cap of such a template.
* `phi_coeff_zero_of_const_anchor`, `responseEqUpper_of_const_anchor`,
  `responseEqLower_of_const_anchor`, `responseEq_of_const_anchor`: the coefficient equations with
  remainder `0` from the constant coefficient of the exact response.

**Differs from the paper's route.**  The paper treats the core-column anchor `σ ∈ C₀` as a second
reference-core case; here that case is excluded by the Boolean state (see `ColumnReduction`) and
the first-response lemma is used unchanged on the remaining templates.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open CapTemplate

/-- The active index is not a core column, or the template has row kind: every core column is then
a cap column. -/
def NoCoreAnchor (T : CapTemplate) : Prop := T.kind = .ordinaryRow ∨ T.σ ∉ T.C₀

theorem NoCoreAnchor.row {T : CapTemplate} (h : T.kind = .ordinaryRow) : NoCoreAnchor T :=
  Or.inl h

theorem NoCoreAnchor.mem_capCols {T : CapTemplate} (h : NoCoreAnchor T) {x : ℤ} (hx : x ∈ T.C₀) :
    x ∈ T.capCols := by
  refine CapTemplate.mem_capCols.mpr ⟨Or.inl hx, ?_⟩
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr fun e => h (e ▸ hx)

/-- **`lem:first-response` on the upper cap of a template with no core anchor.** -/
theorem upper_phi_small_of_anchor (T : CapTemplate) (hA : T.ActiveUp) (hno : NoCoreAnchor T)
    (hU : ∀ u, 0 ≤ u → u < T.c → 1 ≤ T.upperHeight u) (hc : T.c ∈ T.I₀)
    (ZR : Finset ℤ) (hIZ : Disjoint T.I₀ ZR) (hCZ : Disjoint T.C₀ ZR)
    (hZR : ∀ z ∈ ZR, z ∈ T.capCols ∨ z ∉ T.capRows) :
    ∃ y yR : ℤ → HahnSeries ℤ LamK,
      (capSetup T hA hc).IsProj (ProjSetup.capRhs T.c) y ∧
      (coreSetup T ZR hIZ hCZ).IsProj ((capSetup T hA hc).capResidual T.c y) yR ∧
      ∀ TT : PowerSeries (HahnSeries ℤ LamK),
        TT * (capSetup T hA hc).capL T.c y = (coreSetup T ZR hIZ hCZ).numer T.c yR →
        SmallPS 2 (TT - PowerSeries.C tinv * PowerSeries.map cK
          ((coreSetup T ZR hIZ hCZ).phiSum T.c
            (fun z => capCut (capSetup T hA hc) T.c (z : ℤ)) *
            ((capSetup T hA hc).capLInf T.c)⁻¹)) := by
  have hdet := capSetup_det_ne_zero T hA hc hU
  have hRdet : (coreSetup T ZR hIZ hCZ).A.det ≠ 0 :=
    projA_det_ne_zero _ (coreSetup_e_mono T ZR hIZ hCZ)
      (coreSetup_e_le T (T.feas_core hA hU) ZR hIZ hCZ)
  have hcore : ∀ k : (coreSetup T ZR hIZ hCZ).I₀,
      ((coreSetup T ZR hIZ hCZ).e k : ℤ) ∈ (capSetup T hA hc).C₀ ∪ (capSetup T hA hc).Z := by
    intro k
    have h1 : ((coreSetup T ZR hIZ hCZ).e k : ℤ) ∈ T.capCols :=
      hno.mem_capCols ((coreSetup T ZR hIZ hCZ).e k).2
    rw [capCols_eq] at h1
    exact h1
  have hvac : ∀ z : (coreSetup T ZR hIZ hCZ).Z, (z : ℤ) ∉ (capSetup T hA hc).C₀ ∪
      (capSetup T hA hc).Z → (z : ℤ) ∉ (capSetup T hA hc).I₀ ∪ (capSetup T hA hc).Z := by
    intro z hz hz'
    have hz1 : (z : ℤ) ∉ T.capCols := by rw [capCols_eq]; exact hz
    have hz2 : (z : ℤ) ∈ T.capRows := by
      rcases Finset.mem_union.mp hz' with h | h
      · exact (mem_capCoreRows.mp h).2.1
      · exact unitSet_subset_rows h
    rcases hZR z z.2 with h | h
    · exact hz1 h
    · exact h hz2
  obtain ⟨y, hp, yR, hpR, hT⟩ := (capSetup T hA hc).upper_first_response_gen hdet T.c
    (capSetup_rows_lt T hA hc) _ hRdet hcore hvac
  exact ⟨y, yR, hp, hpR, hT⟩

/-- **`[z⁰] φ = 0` from the constant coefficient of the exact response**, upper cap. -/
theorem phi_coeff_zero_of_const_anchor (T : CapTemplate) (hA : T.ActiveUp) (hno : NoCoreAnchor T)
    (hU : ∀ u, 0 ≤ u → u < T.c → 1 ≤ T.upperHeight u)
    (hc : T.c ∈ T.I₀) (ZR : Finset ℤ) (hIZ : Disjoint T.I₀ ZR) (hCZ : Disjoint T.C₀ ZR)
    (hZR : ∀ z ∈ ZR, z ∈ T.capCols ∨ z ∉ T.capRows) (h : ConstResponse T hA hc ZR hIZ hCZ) :
    PowerSeries.coeff 0 ((coreSetup T ZR hIZ hCZ).phiSum T.c
        (fun z => capCut (capSetup T hA hc) T.c (z : ℤ))) = 0 := by
  obtain ⟨y, yR, hy, hyR, hsmall⟩ := upper_phi_small_of_anchor T hA hno hU hc ZR hIZ hCZ hZR
  obtain ⟨TT, hTT, h0⟩ := h y yR hy hyR
  have hS := hsmall TT hTT
  have hl : PowerSeries.constantCoeff (1 : PowerSeries LamK) = 1 := by simp
  have hzero : SmallPS 2 ((0 : PowerSeries (HahnSeries ℤ LamK)) - PowerSeries.C tinv *
      PowerSeries.map cK ((0 : PowerSeries LamK) * (1 : PowerSeries LamK)⁻¹)) := by
    intro k; simp [Small.zero]
  have := phi_coeff_zero_add (TR := TT) (TL := 0) (φR := (coreSetup T ZR hIZ hCZ).phiSum T.c
        (fun z => capCut (capSetup T hA hc) T.c (z : ℤ))) (φL := 0)
    (lR := (capSetup T hA hc).capLInf T.c) (lL := 1)
    ((capSetup T hA hc).capLInf_const (capSetup_rows_lt T hA hc)) hl hS hzero (by simp [h0])
  simpa using this

/-- **`ResponseEqUpper` from the constant coefficient of the exact response** (remainder `0`). -/
theorem responseEqUpper_of_const_anchor (T : CapTemplate) (hA : T.Active) (hno : NoCoreAnchor T)
    (hU : ∀ u, 0 ≤ u → u < T.c → 1 ≤ T.upperHeight u)
    (hc : T.c ∈ T.I₀) (ZR : Finset ℤ) (hIZ : Disjoint T.I₀ ZR) (hCZ : Disjoint T.C₀ ZR)
    (hZR : ∀ z ∈ ZR, z ∈ T.capCols ∨ z ∉ T.capRows) (h : ConstResponse T hA.up hc ZR hIZ hCZ) :
    ResponseEqUpper T hA hc ZR hIZ hCZ :=
  ⟨0, by rw [phi_coeff_zero_of_const_anchor T hA.up hno hU hc ZR hIZ hCZ hZR h]; simp,
    fun s _ => by simp [lowerField]⟩

/-- **`ResponseEq` from the constant coefficient of the exact complementary response**
(remainder `0`), with both ends. -/
theorem responseEq_of_const_anchor (T : CapTemplate) (hA : T.Active) (hno : NoCoreAnchor T)
    (hno' : NoCoreAnchor T.reflectT)
    (hU : ∀ u, 0 ≤ u → u < T.c → 1 ≤ T.upperHeight u)
    (hU' : ∀ u, 0 ≤ u → u < T.reflectT.c → 1 ≤ T.reflectT.upperHeight u)
    (hc : T.c ∈ T.I₀) (hc' : T.reflectT.c ∈ T.reflectT.I₀) (ZR ZL : Finset ℤ)
    (hIZ : Disjoint T.I₀ ZR) (hCZ : Disjoint T.C₀ ZR) (hIZ' : Disjoint T.I₀ ZL)
    (hCZ' : Disjoint T.C₀ ZL) (hZR : ∀ z ∈ ZR, z ∈ T.capCols ∨ z ∉ T.capRows)
    (hZL : ∀ z ∈ ZL.map (ProjSetup.refl T.c),
      z ∈ T.reflectT.capCols ∨ z ∉ T.reflectT.capRows)
    (h : ConstResponseBoth T hA hc hc' ZR ZL hIZ hCZ hIZ' hCZ') :
    ResponseEq T hA hc hc' ZR ZL hIZ hCZ hIZ' hCZ' := by
  obtain ⟨y, yR, hy, hyR, hsR⟩ := upper_phi_small_of_anchor T hA.up hno hU hc ZR hIZ hCZ hZR
  obtain ⟨yL, yLR, hyL, hyLR, hsL⟩ := upper_phi_small_of_anchor T.reflectT
    (T.reflectT_activeUp hA) hno' hU' hc' _ (Finset.disjoint_map _ |>.mpr hCZ')
    (Finset.disjoint_map _ |>.mpr hIZ') hZL
  obtain ⟨TR, TL, h1, h2, h0⟩ := h y yR yL yLR hy hyR hyL hyLR
  have := phi_coeff_zero_add
    ((capSetup T hA.up hc).capLInf_const (capSetup_rows_lt T hA.up hc))
    ((capSetup T.reflectT (T.reflectT_activeUp hA) hc').capLInf_const
      (capSetup_rows_lt T.reflectT (T.reflectT_activeUp hA) hc'))
    (hsR TR h1) (hsL TL h2) h0
  exact ⟨0, by rw [add_zero]; exact this, fun s s' _ _ => by simp [lowerField]⟩

/-- **`ResponseEqLower` from the constant coefficient of the reflected template.** -/
theorem responseEqLower_of_const_anchor (T : CapTemplate) (hA : T.Active)
    (hno' : NoCoreAnchor T.reflectT)
    (hU' : ∀ u, 0 ≤ u → u < T.reflectT.c → 1 ≤ T.reflectT.upperHeight u)
    (hc' : T.reflectT.c ∈ T.reflectT.I₀) (ZL : Finset ℤ) (hIZ' : Disjoint T.I₀ ZL)
    (hCZ' : Disjoint T.C₀ ZL)
    (hZL : ∀ z ∈ ZL.map (ProjSetup.refl T.c),
      z ∈ T.reflectT.capCols ∨ z ∉ T.reflectT.capRows)
    (h : ConstResponse T.reflectT (T.reflectT_activeUp hA) hc' (ZL.map (ProjSetup.refl T.c))
      (Finset.disjoint_map _ |>.mpr hCZ') (Finset.disjoint_map _ |>.mpr hIZ')) :
    ResponseEqLower T hA hc' ZL hIZ' hCZ' :=
  ⟨0, by
    rw [phi_coeff_zero_of_const_anchor T.reflectT (T.reflectT_activeUp hA) hno' hU' hc' _
      (Finset.disjoint_map _ |>.mpr hCZ') (Finset.disjoint_map _ |>.mpr hIZ') hZL h]
    simp, fun s _ => by simp [lowerField]⟩

end SkewRibbonPeriod.Response
