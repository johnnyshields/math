-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/FilterWindows/BooleanLimitTemplate.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/FilterWindows/BooleanLimitTemplate.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/FilterWindows/BooleanLimitTemplate.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.FilterWindows.BooleanLimitUpper
import SkewRibbonPeriod.Main.FilterWindows.TemplateSum
import SkewRibbonPeriod.Main.FilterWindows.TemplateSmall

/-!
# The upper limits of an actual template

Formalizes `shields-2026-skew-ribbon-period.tex`, section "The complete scalar and its second
channel" (`sec:response`, `lem:boolean`, `eq:vacancy-template`).

For an actual upper cap `capSetup T` and the return setup `coreSetup T Z_R` with core `(I₀, C₀)`
and units `Z_R`, the constant coefficient of the return numerator tends to `e_R` and the projection
of the weighted residual tends to `c - σ` at the top row:

* `template_upper_coeff`: `[z⁰] x_R → 1` if `σ` is a core column or a unit of the return that is
  not a cap column, and `[z⁰] x_R → 0` otherwise.
* `template_upper_weighted`: `x_R⁰(c) → c - σ`, with no hypothesis on `σ` beyond `T.ActiveUp`.

Both follow from the shape of the anchored cap alone (`unitSet`, `capCoreRows`, `capCoreCols`):
the cap rows outside the return rows are units of the cap or the anchor, which carries the weight
`i - σ = 0`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor Response CapTemplate

section Template

variable {T : CapTemplate}

/-- The constant coefficient of a numerator whose rows lie at or below the top core row. -/
theorem coeff_zero_numer_top (R : ProjSetup) (c : ℤ) (hc : c ∈ R.I₀)
    (hI : ∀ i ∈ R.I₀, i ≤ c) (hZ : ∀ z ∈ R.Z, z < c) (y : ℤ → HahnSeries ℤ LamK) :
    PowerSeries.coeff 0 (R.numer c y) = y c := by
  unfold ProjSetup.numer
  simp only [map_add, map_sum, PowerSeries.coeff_monomial]
  have h1 : ∑ z : R.Z, (if 0 = (c - (z : ℤ)).toNat then y z else 0) = 0 :=
    Finset.sum_eq_zero fun z _ => by
      rw [if_neg]
      have := hZ z z.2
      omega
  have h2 : ∑ i : R.I₀, (if 0 = (c - (i : ℤ)).toNat then y i else 0) = y c := by
    rw [Finset.sum_eq_single ⟨c, hc⟩]
    · simp
    · intro i _ hi
      rw [if_neg]
      have := hI i i.2
      have hne : (i : ℤ) ≠ c := fun h => hi (Subtype.ext h)
      omega
    · simp
  rw [h1, h2, add_zero]

theorem capSetup_rows_mem (hA : T.ActiveUp) (hc : T.c ∈ T.I₀) {x : ℤ} :
    x ∈ (capSetup T hA hc).I₀ ∪ (capSetup T hA hc).Z ↔ x ∈ T.capCoreRows ∪ T.unitSet := Iff.rfl

/-- **`x_R⁰ → c - σ`** (`lem:boolean`): the projection of the weighted residual of the anchored
cap onto the return setup of the template tends to `c - σ` at the top row. -/
theorem template_upper_weighted (hA : T.ActiveUp) (hc : T.c ∈ T.I₀)
    (hU : ∀ u, 0 ≤ u → u < T.c → 1 ≤ T.upperHeight u) (ZR : Finset ℤ) (hIZ : Disjoint T.I₀ ZR)
    (hCZ : Disjoint T.C₀ ZR) (hrange : ∀ j ∈ T.C₀ ∪ ZR, 0 ≤ j ∧ j < T.c)
    {y yw : ℤ → HahnSeries ℤ LamK} (hy : (capSetup T hA hc).IsProj (ProjSetup.capRhs T.c) y)
    (hyw : (coreSetup T ZR hIZ hCZ).IsProj ((capSetup T hA hc).weightedResidual T.c y) yw) :
    Small 1 (yw T.c - cK (((T.c - T.σ : ℤ) : LamK))) := by
  refine ProjSetup.upper_weighted_top (S := capSetup T hA hc) (R := coreSetup T ZR hIZ hCZ)
    (capSetup_det_ne_zero T hA hc hU) T.c (capSetup_rows_lt T hA hc) T.σ
    (coreSetup_det_ne_zero T hA hU ZR hIZ hCZ) (Finset.mem_union_left _ hc)
    (fun h => absurd (hrange _ h).2 (lt_irrefl _)) ?_ ?_ ?_ ?_ hy hyw
  · intro i hi hnR
    change i ∈ T.capCoreRows at hi
    change i ∉ T.I₀ ∪ ZR at hnR
    obtain ⟨-, hr, hnu⟩ := mem_capCoreRows.mp hi
    by_contra hne
    rcases mem_capRows.mp hr with h | h | ⟨-, h⟩
    · exact hnR (Finset.mem_union_left _ h)
    · exact hnu (mem_unitSet.mpr (Or.inl ⟨h, hne⟩))
    · exact hne h
  · intro i hi hnR hiC
    change i ∈ T.unitSet at hi
    rcases mem_unitSet.mp hi with ⟨h, -⟩ | ⟨h, -, -⟩
    · exact absurd h (Finset.disjoint_left.mp (zref_disjoint_C₀ (T := T)) hiC)
    · exact h
  · intro j hj
    change j ∈ T.C₀ at hj
    by_cases hjσ : j = T.σ
    · exact Or.inr hjσ
    · refine Or.inl ?_
      change j ∈ T.capCoreCols ∪ T.unitSet
      rw [← capCols_eq]
      exact mem_capCols.mpr ⟨Or.inl hj, Or.inr hjσ⟩
  · intro z hz
    change z ∈ ZR at hz
    by_cases hzσ : z = T.σ
    · exact Or.inr hzσ
    · refine Or.inl fun h => ?_
      change z ∈ T.capCoreRows at h
      obtain ⟨-, hr, hnu⟩ := mem_capCoreRows.mp h
      rcases mem_capRows.mp hr with h' | h' | ⟨-, h'⟩
      · exact Finset.disjoint_left.mp hIZ h' hz
      · exact hnu (mem_unitSet.mpr (Or.inl ⟨h', hzσ⟩))
      · exact hzσ h'

/-- **`[z⁰] x_R → 1`** (`lem:boolean`, the Boolean limit `e_R = 1`): the anchor `σ` is a core column
or a unit of the return that is not a cap column. -/
theorem template_upper_one (hA : T.ActiveUp) (hc : T.c ∈ T.I₀)
    (hU : ∀ u, 0 ≤ u → u < T.c → 1 ≤ T.upperHeight u) (ZR : Finset ℤ) (hIZ : Disjoint T.I₀ ZR)
    (hCZ : Disjoint T.C₀ ZR) (hrange : ∀ j ∈ T.C₀ ∪ ZR, 0 ≤ j ∧ j < T.c)
    (hE : T.σ ∈ T.C₀ ∪ ZR ∧ T.σ ∉ T.capCols)
    {y yR : ℤ → HahnSeries ℤ LamK} (hy : (capSetup T hA hc).IsProj (ProjSetup.capRhs T.c) y)
    (hyR : (coreSetup T ZR hIZ hCZ).IsProj ((capSetup T hA hc).capResidual T.c y) yR) :
    Small 1 (PowerSeries.coeff 0 ((coreSetup T ZR hIZ hCZ).numer T.c yR) - 1) := by
  rw [coeff_zero_numer_top (coreSetup T ZR hIZ hCZ) T.c hc
    (fun i hi => (T.core_range i (Finset.mem_union_left _ hi)).2)
    (fun z hz => (hrange z (Finset.mem_union_right _ hz)).2)]
  refine ProjSetup.upper_one_limit (S := capSetup T hA hc) (R := coreSetup T ZR hIZ hCZ)
    (capSetup_det_ne_zero T hA hc hU) T.c (capSetup_rows_lt T hA hc)
    (coreSetup_det_ne_zero T hA hU ZR hIZ hCZ) (Finset.mem_union_left _ hc) ?_ ?_ hy
    ⟨hyR.1, fun j hj => (hyR.2 j hj).trans (by
      have hne : j ≠ T.c := fun h => absurd (hrange _ (h ▸ hj)).2 (lt_irrefl _)
      exact ((capSetup T hA hc).fullResidual_of_ne y hne).symm)⟩
  · intro i hi
    change i ∈ T.capCoreRows at hi
    change i ∈ T.I₀ ∪ ZR
    obtain ⟨-, hr, hnu⟩ := mem_capCoreRows.mp hi
    rcases mem_capRows.mp hr with h | h | ⟨hk, h⟩
    · exact Finset.mem_union_left _ h
    · have hiσ : i = T.σ := by
        by_contra hne
        exact hnu (mem_unitSet.mpr (Or.inl ⟨h, hne⟩))
      subst hiσ
      rcases Finset.mem_union.mp hE.1 with h' | h'
      · exact absurd h (Finset.disjoint_left.mp (zref_disjoint_C₀ (T := T)) h')
      · exact Finset.mem_union_right _ h'
    · subst h
      rcases Finset.mem_union.mp hE.1 with h' | h'
      · exact absurd (mem_capCols.mpr ⟨Or.inl h', Or.inl hk⟩) hE.2
      · exact Finset.mem_union_right _ h'
  · intro i hi hnR hiC
    change i ∈ T.unitSet at hi
    change i ∈ T.C₀ at hiC
    rcases mem_unitSet.mp hi with ⟨h, -⟩ | ⟨h, hk, -⟩
    · exact absurd h (Finset.disjoint_left.mp (zref_disjoint_C₀ (T := T)) hiC)
    · subst h
      exact hE.2 (mem_capCols.mpr ⟨Or.inl hiC, Or.inl hk⟩)

/-- **`[z⁰] x_R → 0`** (`lem:boolean`, the Boolean limit `e_R = 0`): the anchor `σ`, when it is a
core column or a unit of the return, is a cap column. -/
theorem template_upper_zero (hA : T.ActiveUp) (hc : T.c ∈ T.I₀)
    (hU : ∀ u, 0 ≤ u → u < T.c → 1 ≤ T.upperHeight u) (ZR : Finset ℤ) (hIZ : Disjoint T.I₀ ZR)
    (hCZ : Disjoint T.C₀ ZR)
    (hE : ¬ (T.σ ∈ T.C₀ ∪ ZR ∧ T.σ ∉ T.capCols))
    {y yR : ℤ → HahnSeries ℤ LamK} (hy : (capSetup T hA hc).IsProj (ProjSetup.capRhs T.c) y)
    (hyR : (coreSetup T ZR hIZ hCZ).IsProj ((capSetup T hA hc).capResidual T.c y) yR) :
    Small 1 (PowerSeries.coeff 0 ((coreSetup T ZR hIZ hCZ).numer T.c yR)) :=
  template_upper_small hA hc hU ZR hIZ hCZ (fun hm => by
    by_contra h
    exact hE ⟨hm, h⟩) y yR hy hyR

end Template

end SkewRibbonPeriod
