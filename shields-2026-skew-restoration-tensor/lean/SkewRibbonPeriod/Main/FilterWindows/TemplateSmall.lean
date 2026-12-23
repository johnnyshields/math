-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/FilterWindows/TemplateSmall.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/FilterWindows/TemplateSmall.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/FilterWindows/TemplateSmall.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.FilterWindows.HighFromSmall
import SkewRibbonPeriod.Response.Boolean

/-!
# The constant coefficient of an end response is `O(ν⁻¹)` at the Boolean state `e = 0`

Formalizes `shields-2026-skew-ribbon-period.tex`, section "The complete scalar and its second
channel" (`sec:response`, `lem:boolean`, `lem:first-response`, `lem:sum-horizon`).

Let `S`, `R` be projection setups with the cap rows of `S` below `c`, the core columns of `R` among
the columns of `S`, and every unit of `R` outside the columns of `S` outside the rows of `S`.  Then
the constant coefficient of the numerator of the return projection of the cap residual is `O(ν⁻¹)`
(`upper_end_small`; this is `T_R → 0` of `lem:boolean`, proved from the first-response expansion
alone, which already carries the cap residual rather than the full residual).

For an actual template, the cap setup is `capSetup T` and the return setup is `coreSetup T Z_R`.
The two hypotheses are discharged from the Boolean state: the top `c` is a core row, hence not a
unit of the return; and `σ` is not a return column outside the cap columns
(`template_upper_small`).  The lower end is the same statement for the reflected template
(`template_lower_small`), and `template_small` is the small-sum statement `hsm` of
`constHighBoth_of_small`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor Response CapTemplate

section Generic

/-- **`T_R → 0`, constant coefficient.**  The constant coefficient of the numerator of the return
projection of the cap residual is `O(ν⁻¹)` when the core columns of the return are cap columns and
the return units outside the cap columns are not cap rows. -/
theorem upper_end_small (S R : ProjSetup) (hdet : S.A.det ≠ 0) (hRdet : R.A.det ≠ 0) (c : ℤ)
    (hlt : ∀ i ∈ S.I₀ ∪ S.Z, i < c)
    (hcore : ∀ k : R.I₀, (R.e k : ℤ) ∈ S.C₀ ∪ S.Z)
    (hvac : ∀ z : R.Z, (z : ℤ) ∉ S.C₀ ∪ S.Z → (z : ℤ) ∉ S.I₀ ∪ S.Z)
    (y yR : ℤ → HahnSeries ℤ LamK) (hy : S.IsProj (ProjSetup.capRhs c) y)
    (hyR : R.IsProj (S.capResidual c y) yR) :
    Small 1 (PowerSeries.coeff 0 (R.numer c yR)) := by
  obtain ⟨y0, hp, yR0, hpR, hT⟩ := S.upper_first_response_gen hdet c hlt R hRdet hcore hvac
  obtain ⟨y1, -, hu1, -⟩ := S.capVector_limit hdet c
  have hy0 : y = y0 := (hu1 y hy).trans (hu1 y0 hp).symm
  subst hy0
  obtain ⟨_, _, _, hu2, _⟩ := R.proj_exists hRdet (S.capResidual c y)
  have hyR0 : yR = yR0 := (hu2 yR hyR).trans (hu2 yR0 hpR).symm
  subst hyR0
  have hl := S.capL_const y hlt
  obtain ⟨Tq, hTq, hTq0⟩ := exists_quotient (R.numer c yR) (S.capL c y) hl
  have h2 := hT Tq hTq
  have hC : SmallPS 1 (PowerSeries.C (tinv : HahnSeries ℤ LamK)) := fun k => by
    rw [PowerSeries.coeff_C]
    split_ifs
    · exact small_tinv
    · exact Small.zero 1
  have hN : SmallPS 1 (PowerSeries.C tinv * PowerSeries.map cK
      (R.phiSum c (fun u : R.Z => if (u : ℤ) ∈ S.C₀ ∪ S.Z then 0 else S.capG c u)
        * (S.capLInf c)⁻¹)) := by
    have := hC.mul (smallPS_map 0 (R.phiSum c (fun u : R.Z =>
      if (u : ℤ) ∈ S.C₀ ∪ S.Z then 0 else S.capG c u) * (S.capLInf c)⁻¹))
    rwa [add_zero] at this
  have h1 := (h2.mono (by norm_num : (1 : ℤ) ≤ 2)).add hN
  rw [sub_add_cancel] at h1
  rw [← hTq0]
  exact h1 0

end Generic

section Template

variable (T : CapTemplate)

theorem capSetup_cols_union (hA : T.ActiveUp) (hc : T.c ∈ T.I₀) {x : ℤ} :
    x ∈ (capSetup T hA hc).C₀ ∪ (capSetup T hA hc).Z ↔ x ∈ T.capCols := by
  change x ∈ T.capCoreCols ∪ T.unitSet ↔ _
  rw [Finset.mem_union, CapTemplate.mem_capCoreCols]
  constructor
  · rintro (h | h)
    · exact h.1
    · exact CapTemplate.unitSet_subset_cols h
  · intro h
    by_cases hu : x ∈ T.unitSet
    · exact Or.inr hu
    · exact Or.inl ⟨h, hu⟩

theorem capSetup_rows_subset (hA : T.ActiveUp) (hc : T.c ∈ T.I₀) {x : ℤ}
    (h : x ∈ (capSetup T hA hc).I₀ ∪ (capSetup T hA hc).Z) : x ∈ T.capRows := by
  change x ∈ T.capCoreRows ∪ T.unitSet at h
  rcases Finset.mem_union.mp h with h | h
  · exact (CapTemplate.mem_capCoreRows.mp h).2.1
  · exact CapTemplate.unitSet_subset_rows h

variable {T}

/-- **The upper end of an actual template, `T_R → 0` at the Boolean state.**  If the active column
`σ`, when it is a core column or a unit of the return, is a cap column, then the constant
coefficient of the numerator of the return projection of the cap residual is `O(ν⁻¹)`. -/
theorem template_upper_small (hA : T.ActiveUp) (hc : T.c ∈ T.I₀)
    (hU : ∀ u, 0 ≤ u → u < T.c → 1 ≤ T.upperHeight u) (ZR : Finset ℤ) (hIZ : Disjoint T.I₀ ZR)
    (hCZ : Disjoint T.C₀ ZR) (hQ : T.σ ∈ T.C₀ ∪ ZR → T.σ ∈ T.capCols)
    (y yR : ℤ → HahnSeries ℤ LamK) (hy : (capSetup T hA hc).IsProj (ProjSetup.capRhs T.c) y)
    (hyR : (coreSetup T ZR hIZ hCZ).IsProj ((capSetup T hA hc).capResidual T.c y) yR) :
    Small 1 (PowerSeries.coeff 0 ((coreSetup T ZR hIZ hCZ).numer T.c yR)) := by
  refine upper_end_small (capSetup T hA hc) (coreSetup T ZR hIZ hCZ) (capSetup_det_ne_zero T hA hc hU)
    (coreSetup_det_ne_zero T hA hU ZR hIZ hCZ) T.c (capSetup_rows_lt T hA hc) ?_ ?_ y yR hy hyR
  · intro k
    rw [capSetup_cols_union]
    have hk : ((coreSetup T ZR hIZ hCZ).e k : ℤ) ∈ T.C₀ := ((coreSetup T ZR hIZ hCZ).e k).2
    rw [CapTemplate.mem_capCols]
    refine ⟨Or.inl hk, ?_⟩
    by_cases hr : T.kind = .ordinaryRow
    · exact Or.inl hr
    · refine Or.inr fun e => hr ?_
      exfalso
      have := hQ (Finset.mem_union_left _ (e ▸ hk))
      rw [CapTemplate.mem_capCols] at this
      exact this.2.elim hr (fun h => h rfl)
  · intro z hz hrow
    rw [capSetup_cols_union] at hz
    have hzR : (z : ℤ) ∈ ZR := z.2
    have hrow' := capSetup_rows_subset T hA hc hrow
    rcases CapTemplate.mem_capRows.mp hrow' with h | h | ⟨hk, h⟩
    · exact Finset.disjoint_left.mp hIZ h hzR
    · by_cases hσ : (z : ℤ) = T.σ
      · refine hz (hσ ▸ hQ (Finset.mem_union_right _ (hσ ▸ hzR)))
      · exact hz (CapTemplate.mem_capCols.mpr ⟨Or.inr h, Or.inr hσ⟩)
    · exact hz (h ▸ hQ (Finset.mem_union_right _ (h ▸ hzR)))

end Template

section Both

variable {n : ℕ} {F H : Diagram} {χ χ' : Chart} {c : Comparison n F H χ χ'} {A B g L r : ℕ}
  {σ τ : ℤ}

/-- **`ConstHighBoth` from the Boolean state.**  For an actual two-ended template whose active
column `σ` is not a return column outside the cap columns and whose active row `τ` is not a lower
return row outside the cap rows (`BooleanQState`), the scalar high equations hold. -/
theorem constHighBoth_of_boolean (x : CapCtx c A B g L r σ τ) (hχ : ¬ χ.ω.case.IsMixed)
    (S : Diagram) (hS : S = F ∨ S = antitranspose F) (hz : ClockZero S B g L σ τ)
    (hbs : (σ ∈ refColsOf S ((B * g : ℕ) : ℤ) r → σ ∈ Cplus S r) ∧
      (τ ∈ lowRowsOf S ((B * g : ℕ) : ℤ) r → τ ∈ Iminus S r))
    (T : CapTemplate) (d : ActualBase S r A g σ τ T) {hc : T.c ∈ T.I₀}
    {hc' : T.reflectT.c ∈ T.reflectT.I₀}
    (hIZ : Disjoint T.I₀ (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r))
    (hCZ : Disjoint T.C₀ (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r))
    (hIZ' : Disjoint T.I₀ (lowRowsOf S ((B * g : ℕ) : ℤ) r ∩ lowColsOf S ((B * g : ℕ) : ℤ) r))
    (hCZ' : Disjoint T.C₀ (lowRowsOf S ((B * g : ℕ) : ℤ) r ∩ lowColsOf S ((B * g : ℕ) : ℤ) r)) :
    ConstHighBoth T d.hA hc hc'
      (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r)
      (lowRowsOf S ((B * g : ℕ) : ℤ) r ∩ lowColsOf S ((B * g : ℕ) : ℤ) r) hIZ hCZ hIZ' hCZ' := by
  obtain ⟨hSc, hPS, hspS⟩ := source_data x S hS
  have hB1 : 1 ≤ B := by have := x.hB2; omega
  have hAL := hAL_source x
  obtain ⟨a1, a2, a3, a4⟩ := qReturn_strict hSc hPS hspS x.hr0 x.hrg x.hBA hAL hB1 d.hc d.e1 d.e2
    d.e3 d.e4
  have e2 := (return_eq_core_union ⟨a1, a2⟩).2
  have e3 := (return_eq_core_union ⟨a3, a4⟩).1
  refine constHighBoth_of_small x hχ S hS hz T d hIZ hCZ hIZ' hCZ' ?_
  intro y yR yL yLR h1 h2 h3 h4
  have hU' := reflectT_upperHeight_pos T d.hL
  have u1 := template_upper_small d.hA.up hc d.hU _ hIZ hCZ (fun hm => by
    have : T.σ ∈ refColsOf S ((B * g : ℕ) : ℤ) r := by rw [e2]; exact hm
    rw [d.hσ] at this
    rw [d.h2, d.hσ]; exact hbs.1 this) y yR h1 h2
  have u2 := template_upper_small (T.reflectT_activeUp d.hA) hc' hU' _
    (Finset.disjoint_map _ |>.mpr hCZ') (Finset.disjoint_map _ |>.mpr hIZ') (fun hm => by
    have hm' : T.c - T.reflectT.σ ∈ T.I₀ ∪ (lowRowsOf S ((B * g : ℕ) : ℤ) r ∩
        lowColsOf S ((B * g : ℕ) : ℤ) r) := by
      have := hm
      change T.reflectT.σ ∈ T.I₀.map (ProjSetup.refl T.c) ∪ _ at this
      rw [← Finset.map_union, ProjSetup.mem_map_refl] at this
      exact this
    have hτ' : T.τ ∈ lowRowsOf S ((B * g : ℕ) : ℤ) r := by
      rw [e3]
      have e : T.c - T.reflectT.σ = T.τ := by change T.c - (T.c - T.τ) = T.τ; ring
      rwa [e] at hm'
    rw [d.hτ] at hτ'
    have := hbs.2 hτ'
    rw [CapTemplate.reflectT_capCols, ProjSetup.mem_map_refl]
    have e : T.c - T.reflectT.σ = T.τ := by change T.c - (T.c - T.τ) = T.τ; ring
    rw [e, d.h3, d.hτ]
    exact this) yL yLR h3 h4
  exact u1.add u2

end Both

end SkewRibbonPeriod
