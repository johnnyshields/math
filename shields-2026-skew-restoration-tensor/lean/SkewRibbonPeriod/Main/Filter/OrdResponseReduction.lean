-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/Filter/OrdResponseReduction.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/Filter/OrdResponseReduction.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/Filter/OrdResponseReduction.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.Filter.ResponseFromConstant
import SkewRibbonPeriod.Main.FilterWindows.OrdinaryBranch

/-!
# The response equations of an ordinary actual template from the constant coefficient

Formalizes `shields-2026-skew-ribbon-period.tex`, section "The complete scalar and its second
channel" (`sec:response`, `prop:clocks`, `eq:complementary`, `eq:cap-high`) and section "Endpoint
poles and outward boundary defects" (`sec:poles`, `thm:end-filter`, input).

`OrdResponse` is reduced to the constant `z`-coefficient of the exact complementary response,
`[z⁰] T_R + [z⁰] T_L = 0` (`D = ε r l`, `ε = 1`).

* `responseEqLower_of_const`: the lower-end coefficient equation from the constant coefficient of
  the reflected template.
* `qReturn_unit_cap`, `qReturn_unit_cap_lower`: the units of the `q`-returns of a row-kind
  template lie in the cap columns or outside the cap rows, upper and (reflected) lower, given the
  Boolean state at `σ` and `τ`.
* `OrdConstResponse`: the constant-coefficient statements for every ordinary row-kind actual
  template; `ColumnOrdResponse`: the response equations of an ordinary column-kind template.
* `ordResponse_of_const`: `OrdResponse` from the Boolean state and these two statements.

**Differs from the paper's route.**  The constant coefficient of the response is the input; its
derivation from the ordinary clocked zero (the `ν`-level high coefficients of `eq:cap-high` and the
sum-horizon relation) is `OrdConstResponse`, and the column-kind templates, whose active column
lies in the core, are `ColumnOrdResponse`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor Response CapTemplate

/-- **`ResponseEqLower` from the constant coefficient of the reflected template.** -/
theorem responseEqLower_of_const (T : CapTemplate) (hA : T.Active)
    (hrow' : T.reflectT.kind = .ordinaryRow)
    (hU' : ∀ u, 0 ≤ u → u < T.reflectT.c → 1 ≤ T.reflectT.upperHeight u)
    (hc' : T.reflectT.c ∈ T.reflectT.I₀) (ZL : Finset ℤ) (hIZ' : Disjoint T.I₀ ZL)
    (hCZ' : Disjoint T.C₀ ZL)
    (hZL : ∀ z ∈ ZL.map (ProjSetup.refl T.c),
      z ∈ T.reflectT.capCols ∨ z ∉ T.reflectT.capRows)
    (h : ConstResponse T.reflectT (T.reflectT_activeUp hA) hc' (ZL.map (ProjSetup.refl T.c))
      (Finset.disjoint_map _ |>.mpr hCZ') (Finset.disjoint_map _ |>.mpr hIZ')) :
    ResponseEqLower T hA hc' ZL hIZ' hCZ' :=
  ⟨0, by
    rw [phi_coeff_zero_of_const T.reflectT (T.reflectT_activeUp hA) hrow' hU' hc' _
      (Finset.disjoint_map _ |>.mpr hCZ') (Finset.disjoint_map _ |>.mpr hIZ') hZL h]
    simp, fun s _ => by simp [lowerField]⟩

section Units

variable {S : Diagram} {r A B g : ℕ} {σ τ : ℤ} {T : CapTemplate}

/-- The `q`-return units of a row-kind actual template lie in the cap columns or outside the cap
rows, given the Boolean state at `σ`. -/
theorem qReturn_unit_cap (d : ActualBase S r A g σ τ T) (hrow : T.kind = .ordinaryRow)
    (a1 : refRowsOf S ((B * g : ℕ) : ℤ) r \ refColsOf S ((B * g : ℕ) : ℤ) r = T.I₀)
    (hσs : σ ∈ refColsOf S ((B * g : ℕ) : ℤ) r → σ ∈ Cplus S r) :
    ∀ z ∈ refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r,
      z ∈ T.capCols ∨ z ∉ T.capRows := by
  intro z hz
  obtain ⟨hzR, hzC⟩ := Finset.mem_inter.mp hz
  by_cases hzs : z = σ
  · left
    rw [d.h2]; subst hzs; exact hσs hzC
  · by_cases hzp : z ∈ T.capRows
    · left
      rw [capRows_of_row hrow] at hzp
      rcases Finset.mem_insert.mp hzp with h | h
      · exact absurd (h.trans d.hσ) hzs
      · rw [capCols_of_row hrow]
        have h' : z ∈ T.I₀ ∪ T.Zref := h
        rcases Finset.mem_union.mp h' with h | h
        · exfalso
          have : z ∈ refRowsOf S ((B * g : ℕ) : ℤ) r \ refColsOf S ((B * g : ℕ) : ℤ) r := by
            rw [a1]; exact h
          exact (Finset.mem_sdiff.mp this).2 hzC
        · exact (Finset.mem_union_right _ h : z ∈ T.C₀ ∪ T.Zref)
    · right; exact hzp

/-- The reflected statement for the lower `q`-return units, given the Boolean state at `τ`. -/
theorem qReturn_unit_cap_lower (d : ActualBase S r A g σ τ T) (hrow : T.kind = .ordinaryRow)
    (a4 : lowColsOf S ((B * g : ℕ) : ℤ) r \ lowRowsOf S ((B * g : ℕ) : ℤ) r = T.C₀)
    (hτs : τ ∈ lowRowsOf S ((B * g : ℕ) : ℤ) r → τ ∈ Iminus S r) :
    ∀ z ∈ (lowRowsOf S ((B * g : ℕ) : ℤ) r ∩ lowColsOf S ((B * g : ℕ) : ℤ) r).map
        (ProjSetup.refl T.c),
      z ∈ T.reflectT.capCols ∨ z ∉ T.reflectT.capRows := by
  intro x hx
  have hk : T.kind ≠ .ordinaryColumn := by rw [hrow]; decide
  have hz := ProjSetup.mem_map_refl.mp hx
  obtain ⟨hzR, hzC⟩ := Finset.mem_inter.mp hz
  rw [reflectT_capCols, reflectT_capRows, ProjSetup.mem_map_refl, ProjSetup.mem_map_refl,
    lowCapRows_of_ne hk, lowCapCols_of_ne hk]
  by_cases hzs : T.c - x = τ
  · left
    have h1 : τ ∈ T.lowRefRows := by
      have := hτs (hzs ▸ hzR)
      rw [← d.h3, lowCapRows_of_ne hk] at this
      exact this
    rw [hzs]; exact h1
  · by_cases hzp : T.c - x ∈ T.lowRefCols
    · left
      have hzp' : T.c - x ∈ T.C₀ ∪ T.ZrefL := hzp
      rcases Finset.mem_union.mp hzp' with h | h
      · exfalso
        have : T.c - x ∈ lowColsOf S ((B * g : ℕ) : ℤ) r \ lowRowsOf S ((B * g : ℕ) : ℤ) r := by
          rw [a4]; exact h
        exact (Finset.mem_sdiff.mp this).2 hzR
      · exact (Finset.mem_union_right _ h : T.c - x ∈ T.I₀ ∪ T.ZrefL)
    · right
      intro hm
      rcases Finset.mem_insert.mp hm with h | h
      · exact hzs (h.trans d.hτ)
      · exact hzp h

end Units

/-- The constant-coefficient statements of an ordinary actual template, at the three end
configurations of `OrdRespEq` (`[z⁰] T_R + [z⁰] T_L = 0`, `[z⁰] T_R = 0`, `[z⁰] T_L = 0`). -/
def OrdConstEq {S : Diagram} {r A B g : ℕ} {σ τ : ℤ} {T : CapTemplate}
    (d : ActualBase S r A g σ τ T) (hτT : T.τ ≤ T.c) : Prop :=
  (∀ (h1' : T.σ < T.c) (h2' : 0 < T.τ)
      (hIZ : Disjoint T.I₀ (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r))
      (hCZ : Disjoint T.C₀ (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r))
      (hIZ' : Disjoint T.I₀ (lowRowsOf S ((B * g : ℕ) : ℤ) r ∩ lowColsOf S ((B * g : ℕ) : ℤ) r))
      (hCZ' : Disjoint T.C₀ (lowRowsOf S ((B * g : ℕ) : ℤ) r ∩ lowColsOf S ((B * g : ℕ) : ℤ) r)),
      ConstResponseBoth T d.hA (T.top_mem_core d.hcap d.hcols h1')
        (reflectT_top_mem_core T d.hA d.hL h2' hτT)
        (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r)
        (lowRowsOf S ((B * g : ℕ) : ℤ) r ∩ lowColsOf S ((B * g : ℕ) : ℤ) r)
        hIZ hCZ hIZ' hCZ') ∧
  (∀ (h1' : T.σ < T.c), T.τ = 0 →
      ∀ (hIZ : Disjoint T.I₀ (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r))
        (hCZ : Disjoint T.C₀ (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r)),
      ConstResponse T d.hA.up (T.top_mem_core d.hcap d.hcols h1')
        (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r) hIZ hCZ) ∧
  (T.σ = T.c → ∀ (h2' : 0 < T.τ)
      (hIZ' : Disjoint T.I₀ (lowRowsOf S ((B * g : ℕ) : ℤ) r ∩ lowColsOf S ((B * g : ℕ) : ℤ) r))
      (hCZ' : Disjoint T.C₀ (lowRowsOf S ((B * g : ℕ) : ℤ) r ∩ lowColsOf S ((B * g : ℕ) : ℤ) r)),
      ConstResponse T.reflectT (T.reflectT_activeUp d.hA)
        (reflectT_top_mem_core T d.hA d.hL h2' hτT)
        ((lowRowsOf S ((B * g : ℕ) : ℤ) r ∩ lowColsOf S ((B * g : ℕ) : ℤ) r).map
          (ProjSetup.refl T.c))
        (Finset.disjoint_map _ |>.mpr hCZ') (Finset.disjoint_map _ |>.mpr hIZ'))

/-- **The constant coefficient of the complementary response of a row-kind template**
(`prop:clocks`, `eq:cap-high`: `D = ε r l`, `ε = 1`), at the zero of `S` at the clock
`a + σ - τ`. -/
def RowConstResponse : Prop :=
  ∀ {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ') {A B g L r : ℕ}
    {σ τ : ℤ}, CapCtx c A B g L r σ τ → ¬ χ'.ω.case.IsMixed → ∀ S : Diagram,
    (S = F ∨ S = antitranspose F) → ClockZero S B g L σ τ → ∀ T : CapTemplate,
    ∀ d : ActualBase S r A g σ τ T, T.kind = .ordinaryRow → ∀ hτT : T.τ ≤ T.c,
    OrdConstEq (B := B) d hτT

/-- **The response equations of a column-kind template** (`thm:end-filter`, input), the part of
`OrdResponse` whose active column lies in the core. -/
def ColumnOrdResponse : Prop :=
  ∀ {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ') {A B g L r : ℕ}
    {σ τ : ℤ}, CapCtx c A B g L r σ τ → ¬ χ'.ω.case.IsMixed → ∀ S : Diagram,
    (S = F ∨ S = antitranspose F) → ClockZero S B g L σ τ → ∀ T : CapTemplate,
    ∀ d : ActualBase S r A g σ τ T, T.kind = .ordinaryColumn → ∀ hτT : T.τ ≤ T.c,
    OrdRespEq (B := B) d hτT

/-- **`OrdResponse` from the Boolean state, the constant coefficient for row-kind templates, and
the column-kind response equations.** -/
theorem ordResponse_of_const (hB : BooleanQState) (hRow : RowConstResponse)
    (hCol : ColumnOrdResponse) : OrdResponse := by
  intro n F H χ χ' c A B g L r σ τ x hord S hS hz T d hk hτT
  by_cases hcol : T.kind = .ordinaryColumn
  · exact hCol c x hord S hS hz T d hcol hτT
  have hrow : T.kind = .ordinaryRow := by
    cases hk' : T.kind <;> simp_all
  have hFc := connected_source x
  have hPF := hasPHeights_source x
  have hAL := hAL_source x
  have hB1 : 1 ≤ B := by have := x.hB2; omega
  have hSc : IsConnectedSkew S ∧ HasPHeights S g r ∧ span S = L * g + r := by
    rcases hS with rfl | rfl
    · exact ⟨hFc, hPF, x.hspan⟩
    · exact ⟨isConnectedSkew_antitranspose hFc, hPF.antitranspose_of, by
        rw [span_antitranspose]; exact x.hspan⟩
  obtain ⟨hSc, hPS, hspS⟩ := hSc
  obtain ⟨hσs, hτs⟩ := hB c x hord S hS hz
  obtain ⟨a1, a2, a3, a4⟩ := qReturn_strict hSc hPS hspS x.hr0 x.hrg x.hBA hAL hB1 d.hc d.e1 d.e2
    d.e3 d.e4
  obtain ⟨k1, k2, k3⟩ := hRow c x hord S hS hz T d hrow hτT
  have hrow' : T.reflectT.kind = .ordinaryRow := reflectT_kind_row (by rw [hrow]; decide)
  have hU' : ∀ u, 0 ≤ u → u < T.reflectT.c → 1 ≤ T.reflectT.upperHeight u := fun u h1 h2 => by
    rw [T.reflectT_upperHeight]
    exact d.hL _ (by change u < T.c at h2; omega) (by change 0 ≤ u at h1; omega)
  have hZR := qReturn_unit_cap d hrow a1 hσs
  have hZL := qReturn_unit_cap_lower d hrow a4 hτs
  refine ⟨fun h1' h2' hIZ hCZ hIZ' hCZ' => ?_, fun h1' h0 hIZ hCZ => ?_,
    fun hσc h2' hIZ' hCZ' => ?_⟩
  · exact responseEq_of_const T d.hA hrow d.hU hU' _ _ _ _ hIZ hCZ hIZ' hCZ' hZR hZL hrow'
      (k1 h1' h2' hIZ hCZ hIZ' hCZ')
  · exact responseEqUpper_of_const T d.hA hrow d.hU _ _ hIZ hCZ hZR (k2 h1' h0 hIZ hCZ)
  · exact responseEqLower_of_const T d.hA hrow' hU' _ _ hIZ' hCZ' hZL (k3 hσc h2' hIZ' hCZ')

end SkewRibbonPeriod
