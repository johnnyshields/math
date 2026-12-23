-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/FilterColumn/ColumnReduction.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/FilterColumn/ColumnReduction.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/FilterColumn/ColumnReduction.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.FilterColumn.ColumnFirstResponse
import SkewRibbonPeriod.Main.Filter.OrdResponseReduction
import SkewRibbonPeriod.Main.Filter.CapHighScalar

/-!
# The response equations of a column-kind template

Formalizes `shields-2026-skew-ribbon-period.tex`, section "The complete scalar and its second
channel" (`sec:response`, `lem:boolean`, `prop:clocks`, `eq:cap-high`) and section "Endpoint poles
and outward boundary defects" (`sec:poles`, `lem:first-response`, `thm:end-filter`, input).

For a column-kind actual template the active index `σ` is a reference column absent from the cap
columns.  Given the Boolean state (`σ` is not an added upper column of the `q`-returns, `τ` not an
added lower row), `σ` is not a column of the `q`-return at all, so `σ ∉ C₀`: the paper's second
reference-core case `C₀ = K₀ ∪ {σ}` does not occur for an ordinary high zero, and the cap columns
contain every core column (`column_noCoreAnchor`).  The units of the `q`-returns then lie in the cap
columns or outside the cap rows (`qReturn_unit_cap_col`, `qReturn_unit_cap_col_lower`), the first
response applies as for a row-kind template, and the coefficient equations follow from the constant
coefficient of the exact response.

* `ColumnConstResponse`: the constant-coefficient statements for every ordinary column-kind
  actual template; `ColumnCapHighEqs`: the scalar high equations (`ScalarHigh`) for the same
  templates, to be instantiated from the cap-high equations.
* `columnOrdResponse_of_const`, `columnOrdResponse_of_high`: `ColumnOrdResponse` from the Boolean
  state and these statements.

**Differs from the paper's route.**  The paper treats `σ ∈ C₀` through the weighted core limit; the
Boolean state excludes that case before any limit is taken, so no forcing at a core column is
needed.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor Response CapTemplate

section Units

variable {S : Diagram} {r A B g : ℕ} {σ τ : ℤ} {T : CapTemplate}

/-- For a column-kind template the Boolean state puts `σ` outside the columns of the
`q`-return. -/
theorem column_sigma_notin_ref (d : ActualBase S r A g σ τ T) (hcol : T.kind = .ordinaryColumn)
    (hσs : σ ∈ refColsOf S ((B * g : ℕ) : ℤ) r → σ ∈ Cplus S r) :
    σ ∉ refColsOf S ((B * g : ℕ) : ℤ) r := by
  intro h
  have h1 := hσs h
  rw [← d.h2, capCols_of_ne (by rw [hcol]; decide), Finset.mem_erase] at h1
  exact h1.1 d.hσ.symm

/-- For a column-kind template the Boolean state puts `τ` outside the rows of the lower
`q`-return. -/
theorem column_tau_notin_low (d : ActualBase S r A g σ τ T) (hcol : T.kind = .ordinaryColumn)
    (hτs : τ ∈ lowRowsOf S ((B * g : ℕ) : ℤ) r → τ ∈ Iminus S r) :
    τ ∉ lowRowsOf S ((B * g : ℕ) : ℤ) r := by
  intro h
  have h1 := hτs h
  rw [← d.h3, lowCapRows_of_col hcol, Finset.mem_erase] at h1
  exact h1.1 d.hτ.symm

/-- **No core anchor.**  Under the Boolean state a column-kind template has `σ ∉ C₀` and its
reflection has `σ' ∉ C₀'`. -/
theorem column_noCoreAnchor (d : ActualBase S r A g σ τ T) (hcol : T.kind = .ordinaryColumn)
    (a2 : refColsOf S ((B * g : ℕ) : ℤ) r \ refRowsOf S ((B * g : ℕ) : ℤ) r = T.C₀)
    (a3 : lowRowsOf S ((B * g : ℕ) : ℤ) r \ lowColsOf S ((B * g : ℕ) : ℤ) r = T.I₀)
    (hσs : σ ∈ refColsOf S ((B * g : ℕ) : ℤ) r → σ ∈ Cplus S r)
    (hτs : τ ∈ lowRowsOf S ((B * g : ℕ) : ℤ) r → τ ∈ Iminus S r) :
    NoCoreAnchor T ∧ NoCoreAnchor T.reflectT := by
  constructor
  · refine Or.inr fun h => ?_
    have : T.σ ∈ refColsOf S ((B * g : ℕ) : ℤ) r := by
      rw [← a2] at h; exact (Finset.mem_sdiff.mp h).1
    rw [d.hσ] at this
    exact column_sigma_notin_ref d hcol hσs this
  · refine Or.inr fun h => ?_
    change T.c - T.τ ∈ T.I₀.map (ProjSetup.refl T.c) at h
    rw [ProjSetup.mem_map_refl, show T.c - (T.c - T.τ) = T.τ by ring] at h
    rw [← a3] at h
    have := (Finset.mem_sdiff.mp h).1
    rw [d.hτ] at this
    exact column_tau_notin_low d hcol hτs this

/-- The `q`-return units of a column-kind template lie in the cap columns or outside the cap
rows. -/
theorem qReturn_unit_cap_col (d : ActualBase S r A g σ τ T) (hcol : T.kind = .ordinaryColumn)
    (a1 : refRowsOf S ((B * g : ℕ) : ℤ) r \ refColsOf S ((B * g : ℕ) : ℤ) r = T.I₀)
    (hσ : σ ∉ refColsOf S ((B * g : ℕ) : ℤ) r) :
    ∀ z ∈ refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r,
      z ∈ T.capCols ∨ z ∉ T.capRows := by
  intro z hz
  obtain ⟨hzR, hzC⟩ := Finset.mem_inter.mp hz
  have hk : T.kind ≠ .ordinaryRow := by rw [hcol]; decide
  by_cases hzp : z ∈ T.capRows
  · left
    rw [capRows_of_ne hk] at hzp
    have h' : z ∈ T.I₀ ∪ T.Zref := hzp
    rcases Finset.mem_union.mp h' with h | h
    · exfalso
      have : z ∈ refRowsOf S ((B * g : ℕ) : ℤ) r \ refColsOf S ((B * g : ℕ) : ℤ) r := by
        rw [a1]; exact h
      exact (Finset.mem_sdiff.mp this).2 hzC
    · rw [capCols_of_ne hk, Finset.mem_erase]
      refine ⟨fun e => hσ (d.hσ ▸ e ▸ hzC), ?_⟩
      exact Finset.mem_union_right _ h
  · right; exact hzp

/-- The reflected statement for the lower `q`-return units of a column-kind template. -/
theorem qReturn_unit_cap_col_lower (d : ActualBase S r A g σ τ T)
    (hcol : T.kind = .ordinaryColumn)
    (a4 : lowColsOf S ((B * g : ℕ) : ℤ) r \ lowRowsOf S ((B * g : ℕ) : ℤ) r = T.C₀)
    (hτ : τ ∉ lowRowsOf S ((B * g : ℕ) : ℤ) r) :
    ∀ z ∈ (lowRowsOf S ((B * g : ℕ) : ℤ) r ∩ lowColsOf S ((B * g : ℕ) : ℤ) r).map
        (ProjSetup.refl T.c),
      z ∈ T.reflectT.capCols ∨ z ∉ T.reflectT.capRows := by
  intro x hx
  have hz := ProjSetup.mem_map_refl.mp hx
  obtain ⟨hzR, hzC⟩ := Finset.mem_inter.mp hz
  rw [reflectT_capCols, reflectT_capRows, ProjSetup.mem_map_refl, ProjSetup.mem_map_refl,
    lowCapRows_of_col hcol, lowCapCols_of_col hcol]
  by_cases hzp : T.c - x ∈ T.lowRefCols
  · left
    have hzp' : T.c - x ∈ T.C₀ ∪ T.ZrefL := hzp
    rcases Finset.mem_union.mp hzp' with h | h
    · exfalso
      have : T.c - x ∈ lowColsOf S ((B * g : ℕ) : ℤ) r \ lowRowsOf S ((B * g : ℕ) : ℤ) r := by
        rw [a4]; exact h
      exact (Finset.mem_sdiff.mp this).2 hzR
    · rw [Finset.mem_erase]
      refine ⟨fun e => hτ (d.hτ ▸ e ▸ hzR), ?_⟩
      exact Finset.mem_union_right _ h
  · right; exact hzp

end Units

/-- The constant-coefficient statements for every ordinary column-kind actual template, at the zero
of `S` at the clock `a + σ - τ`. -/
def ColumnConstResponse : Prop :=
  ∀ {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ') {A B g L r : ℕ}
    {σ τ : ℤ}, CapCtx c A B g L r σ τ → ¬ χ'.ω.case.IsMixed → ∀ S : Diagram,
    (S = F ∨ S = antitranspose F) → ClockZero S B g L σ τ → ∀ T : CapTemplate,
    ∀ d : ActualBase S r A g σ τ T, T.kind = .ordinaryColumn → ∀ hτT : T.τ ≤ T.c,
    OrdConstEq (B := B) d hτT

/-- **The scalar high equations of a column-kind template** (`prop:clocks`, `eq:cap-high`:
`D = ε r l`, `ε = 1`), at the zero of `S` at the clock `a + σ - τ`. -/
def ColumnCapHighEqs : Prop :=
  ∀ {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ') {A B g L r : ℕ}
    {σ τ : ℤ}, CapCtx c A B g L r σ τ → ¬ χ'.ω.case.IsMixed → ∀ S : Diagram,
    (S = F ∨ S = antitranspose F) → ClockZero S B g L σ τ → ∀ T : CapTemplate,
    ∀ d : ActualBase S r A g σ τ T, T.kind = .ordinaryColumn → ∀ hτT : T.τ ≤ T.c,
    OrdHighEq (B := B) d hτT

/-- **`ColumnConstResponse` from the scalar high equations.** -/
theorem columnConstResponse_of_high (h : ColumnCapHighEqs) : ColumnConstResponse := by
  intro n F H χ χ' c A B g L r σ τ x hord S hS hz T d hcol hτT
  obtain ⟨k1, k2, k3⟩ := h c x hord S hS hz T d hcol hτT
  exact ⟨fun h1' h2' hIZ hCZ hIZ' hCZ' => constResponseBoth_of_high (k1 h1' h2' hIZ hCZ hIZ' hCZ'),
    fun h1' h0 hIZ hCZ => constResponse_of_high (k2 h1' h0 hIZ hCZ),
    fun hσc h2' hIZ' hCZ' => constResponse_of_high_lower (k3 hσc h2' hIZ' hCZ')⟩

/-- **`ColumnOrdResponse` from the Boolean state and the constant coefficient of the exact
response of a column-kind template.** -/
theorem columnOrdResponse_of_const (hB : BooleanQState) (hCol : ColumnConstResponse) :
    ColumnOrdResponse := by
  intro n F H χ χ' c A B g L r σ τ x hord S hS hz T d hcol hτT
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
  obtain ⟨hno, hno'⟩ := column_noCoreAnchor d hcol a2 a3 hσs hτs
  obtain ⟨k1, k2, k3⟩ := hCol c x hord S hS hz T d hcol hτT
  have hU' : ∀ u, 0 ≤ u → u < T.reflectT.c → 1 ≤ T.reflectT.upperHeight u := fun u h1 h2 => by
    rw [T.reflectT_upperHeight]
    exact d.hL _ (by change u < T.c at h2; omega) (by change 0 ≤ u at h1; omega)
  have hZR := qReturn_unit_cap_col d hcol a1 (column_sigma_notin_ref d hcol hσs)
  have hZL := qReturn_unit_cap_col_lower d hcol a4 (column_tau_notin_low d hcol hτs)
  refine ⟨fun h1' h2' hIZ hCZ hIZ' hCZ' => ?_, fun h1' h0 hIZ hCZ => ?_,
    fun hσc h2' hIZ' hCZ' => ?_⟩
  · exact responseEq_of_const_anchor T d.hA hno hno' d.hU hU' _ _ _ _ hIZ hCZ hIZ' hCZ' hZR hZL
      (k1 h1' h2' hIZ hCZ hIZ' hCZ')
  · exact responseEqUpper_of_const_anchor T d.hA hno d.hU _ _ hIZ hCZ hZR (k2 h1' h0 hIZ hCZ)
  · exact responseEqLower_of_const_anchor T d.hA hno' hU' _ _ hIZ' hCZ' hZL
      (k3 hσc h2' hIZ' hCZ')

/-- **`ColumnOrdResponse` from the Boolean state and the scalar high equations of a column-kind
template.** -/
theorem columnOrdResponse_of_high (hB : BooleanQState) (h : ColumnCapHighEqs) :
    ColumnOrdResponse :=
  columnOrdResponse_of_const hB (columnConstResponse_of_high h)

end SkewRibbonPeriod
