-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/FilterWindows/BooleanLimitEnd.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/FilterWindows/BooleanLimitEnd.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/FilterWindows/BooleanLimitEnd.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.FilterWindows.BooleanLimitReading
import SkewRibbonPeriod.Main.FilterWindows.TemplateEnds

/-!
# The limits at one end of an actual template

Formalizes `shields-2026-skew-ribbon-period.tex`, section "The complete scalar and its second
channel" (`sec:response`, `lem:boolean`).

For an upper-type template `T` (an actual template, or the reflected lower end of one) with return
units `Z_R`, and projections of the two readings `rd` (unweighted) and `rw` (weighted at `λ = 0`)
over the return setup `coreSetup T Z_R`, `end_limits` gives the two limits of `lem:boolean`:

* the weighted projection tends to `c - σ` at the top row;
* the constant coefficient of the unweighted return numerator tends to `e = 1` when `σ` is a core
  column or a unit of the return that is not a cap column, and to `e = 0` otherwise.

At `σ = c` the top row is not a core row, no cap vector exists and both limits hold exactly: no row
of the return setup reaches the top.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor Response CapTemplate

theorem top_not_mem_I₀_up {T : CapTemplate} (hA : T.ActiveUp) (h : T.σ = T.c) : T.c ∉ T.I₀ := by
  intro hc
  by_cases hk : T.kind = .ordinaryRow
  · have := (hA.sigma_row hk).1
    rw [h] at this
    exact this (Finset.mem_union_left _ hc)
  · have := hA.sigma_col hk
    rw [h] at this
    rcases Finset.mem_union.mp this with h1 | h1
    · exact Finset.disjoint_left.mp T.core_disjoint hc h1
    · exact (T.zref_vacant _ h1).2.2.1 hc

/-- The constant coefficient of a numerator whose top index is a unit of the return. -/
theorem coeff_zero_numer_unit (R : ProjSetup) (c : ℤ) (hc : c ∈ R.Z)
    (hI : ∀ i ∈ R.I₀, i < c) (hZ : ∀ z ∈ R.Z, z ≤ c) (y : ℤ → HahnSeries ℤ LamK) :
    PowerSeries.coeff 0 (R.numer c y) = y c := by
  unfold ProjSetup.numer
  simp only [map_add, map_sum, PowerSeries.coeff_monomial]
  have h1 : ∑ i : R.I₀, (if 0 = (c - (i : ℤ)).toNat then y i else 0) = 0 :=
    Finset.sum_eq_zero fun i _ => by
      rw [if_neg]
      have := hI i i.2
      omega
  have h2 : ∑ z : R.Z, (if 0 = (c - (z : ℤ)).toNat then y z else 0) = y c := by
    rw [Finset.sum_eq_single ⟨c, hc⟩]
    · simp
    · intro z _ hz
      rw [if_neg]
      have := hZ z z.2
      have hne : (z : ℤ) ≠ c := fun h => hz (Subtype.ext h)
      omega
    · simp
  rw [h1, h2, zero_add]

open Classical in
/-- **The limits at one end** (`lem:boolean`).  The readings `rd`, `rw` are those of the cap
residuals, and the top column included in the support of the return setup. -/
theorem end_limits (T : CapTemplate) (hA : T.ActiveUp)
    (hU : ∀ u, 0 ≤ u → u < T.c → 1 ≤ T.upperHeight u) (hc0 : 0 < T.c) (hσc : T.σ ≤ T.c)
    (ZR : Finset ℤ) (hIZ : Disjoint T.I₀ ZR) (hCZ : Disjoint T.C₀ ZR)
    (hrange : ∀ j ∈ T.C₀ ∪ ZR, 0 ≤ j ∧ j ≤ T.c) (rd rw : ℤ → HahnSeries ℤ LamK)
    (hrd : ∀ (hc : T.c ∈ T.I₀) (y : ℤ → HahnSeries ℤ LamK),
      (capSetup T hA hc).IsProj (ProjSetup.capRhs T.c) y →
      ∀ j ∈ T.C₀ ∪ ZR, (capSetup T hA hc).capResidual T.c y j = rd j)
    (hrw : ∀ (hc : T.c ∈ T.I₀) (y : ℤ → HahnSeries ℤ LamK),
      (capSetup T hA hc).IsProj (ProjSetup.capRhs T.c) y →
      ∀ j ∈ T.C₀ ∪ ZR, (capSetup T hA hc).weightedResidual T.c y j = rw j)
    (hrd0 : ∀ P : ProjSetup, P.A.det ≠ 0 → P.I₀ ∪ P.Z = T.capRows.erase T.c →
      P.C₀ ∪ P.Z = T.capCols → ∀ y : ℤ → HahnSeries ℤ LamK, P.IsProj (ProjSetup.capRhs T.c) y →
      ∀ j ∈ T.C₀ ∪ ZR, P.fullResidual T.c y j = rd j)
    (hrw0 : ∀ P : ProjSetup, P.A.det ≠ 0 → P.I₀ ∪ P.Z = T.capRows.erase T.c →
      P.C₀ ∪ P.Z = T.capCols → ∀ y : ℤ → HahnSeries ℤ LamK, P.IsProj (ProjSetup.capRhs T.c) y →
      ∀ j ∈ T.C₀ ∪ ZR, P.weightedResidual T.c y j = rw j) :
    ∃ yR : ℤ → HahnSeries ℤ LamK, (coreSetup T ZR hIZ hCZ).IsProj rd yR ∧
      ∀ xr0 : ℤ → HahnSeries ℤ LamK, (coreSetup T ZR hIZ hCZ).IsProj rw xr0 →
        Small 1 (xr0 T.c - cK (((T.c - T.σ : ℤ) : LamK))) ∧
        Small 1 (PowerSeries.coeff 0 ((coreSetup T ZR hIZ hCZ).numer T.c yR) -
          cK (if T.σ ∈ T.C₀ ∪ ZR ∧ T.σ ∉ T.capCols then (1 : LamK) else 0)) := by
  have hdet := coreSetup_det_ne_zero T hA hU ZR hIZ hCZ
  obtain ⟨hcap, hcols⟩ := T.top_of_heights hA hc0 hU
  by_cases hlt : T.σ < T.c
  · have hc := T.top_mem_core hcap hcols hlt
    have hrange' : ∀ j ∈ T.C₀ ∪ ZR, 0 ≤ j ∧ j < T.c :=
      core_cols_range T ZR (fun z hz => hrange z (Finset.mem_union_right _ hz)) hc hIZ
    obtain ⟨y, hp, -, -⟩ := (capSetup T hA hc).capVector_limit (capSetup_det_ne_zero T hA hc hU) T.c
    obtain ⟨yR, -, hyR, -⟩ := (coreSetup T ZR hIZ hCZ).proj_exists hdet
      ((capSetup T hA hc).capResidual T.c y)
    refine ⟨yR, ⟨hyR.1, fun j hj => (hyR.2 j hj).trans (hrd hc y hp j hj)⟩, fun xr0 hx => ?_⟩
    have hx' : (coreSetup T ZR hIZ hCZ).IsProj ((capSetup T hA hc).weightedResidual T.c y) xr0 :=
      ⟨hx.1, fun j hj => (hx.2 j hj).trans (hrw hc y hp j hj).symm⟩
    refine ⟨template_upper_weighted hA hc hU ZR hIZ hCZ hrange' hp hx', ?_⟩
    by_cases hE : T.σ ∈ T.C₀ ∪ ZR ∧ T.σ ∉ T.capCols
    · rw [if_pos hE, map_one]
      exact template_upper_one hA hc hU ZR hIZ hCZ hrange' hE hp hyR
    · rw [if_neg hE, map_zero, sub_zero]
      exact template_upper_zero hA hc hU ZR hIZ hCZ hE hp hyR
  · have hσ : T.σ = T.c := le_antisymm hσc (not_lt.mp hlt)
    have hc : T.c ∉ T.I₀ := top_not_mem_I₀_up hA hσ
    have hI : ∀ i ∈ T.I₀, i < T.c := fun i hi => by
      have := (T.core_range i (Finset.mem_union_left _ hi)).2
      have hne : i ≠ T.c := fun e => hc (e ▸ hi)
      omega
    have hcC : T.c ∉ T.C₀ := by
      intro h
      have hf := (T.feas_core hA hU).2 T.c
      have hpos : 0 < (T.C₀.filter (fun y => T.c ≤ y)).card :=
        Finset.card_pos.mpr ⟨T.c, Finset.mem_filter.mpr ⟨h, le_refl _⟩⟩
      have hz : (T.I₀.filter (fun y => T.c ≤ y)).card = 0 :=
        Finset.card_eq_zero.mpr (Finset.filter_false_of_mem fun i hi => by
          have := hI i hi
          omega)
      omega
    by_cases hcZ : T.c ∈ ZR
    · -- the top index is a unit of the return: `e = 1`
      have h1 : Disjoint T.I₀ T.unitSet := by
        rw [Finset.disjoint_left]
        intro x hx hu
        rcases mem_unitSet.mp hu with ⟨h, -⟩ | ⟨h, -, -⟩
        · exact Finset.disjoint_left.mp (zref_disjoint_I₀ (T := T)) hx h
        · exact hc (hσ ▸ h ▸ hx)
      have h2 : Disjoint T.C₀ T.unitSet := by
        rw [Finset.disjoint_left]
        intro x hx hu
        rcases mem_unitSet.mp hu with ⟨h, -⟩ | ⟨h, -, -⟩
        · exact Finset.disjoint_left.mp (zref_disjoint_C₀ (T := T)) hx h
        · exact hcC (hσ ▸ h ▸ hx)
      have hE : (coreSetup T T.unitSet h1 h2).I₀ ∪ (coreSetup T T.unitSet h1 h2).Z =
          T.capRows.erase T.c := by
        ext x
        change x ∈ T.I₀ ∪ T.unitSet ↔ x ∈ T.capRows.erase T.c
        rw [Finset.mem_erase, Finset.mem_union]
        constructor
        · rintro (h | h)
          · exact ⟨fun e => hc (e ▸ h), mem_capRows.mpr (Or.inl h)⟩
          · refine ⟨?_, unitSet_subset_rows h⟩
            rcases mem_unitSet.mp h with ⟨-, h'⟩ | ⟨h', -, h''⟩
            · rw [hσ] at h'; exact h'
            · exact absurd (hσ ▸ h' ▸ h'') hcC
        · rintro ⟨hne, h⟩
          rcases mem_capRows.mp h with h | h | ⟨-, h⟩
          · exact Or.inl h
          · exact Or.inr (mem_unitSet.mpr (Or.inl ⟨h, by rw [hσ]; exact hne⟩))
          · exact absurd (h.trans hσ) hne
      have hF : (coreSetup T T.unitSet h1 h2).C₀ ∪ (coreSetup T T.unitSet h1 h2).Z = T.capCols := by
        ext x
        change x ∈ T.C₀ ∪ T.unitSet ↔ x ∈ T.capCols
        rw [Finset.mem_union]
        constructor
        · rintro (h | h)
          · exact mem_capCols.mpr ⟨Or.inl h, Or.inr (fun e => hcC (hσ ▸ e ▸ h))⟩
          · exact unitSet_subset_cols h
        · intro h
          obtain ⟨h1', h2'⟩ := mem_capCols.mp h
          rcases h1' with h1' | h1'
          · exact Or.inl h1'
          · by_cases hxσ : x = T.σ
            · exfalso
              have hk : T.kind = .ordinaryRow := h2'.resolve_right (fun h => h hxσ)
              have := (hA.sigma_row hk).1
              exact this (Finset.mem_union_right _ (hxσ ▸ h1'))
            · exact Or.inr (mem_unitSet.mpr (Or.inl ⟨h1', hxσ⟩))
      have hdet0 := coreSetup_det_ne_zero T hA hU T.unitSet h1 h2
      have hlt0 : ∀ i ∈ (coreSetup T T.unitSet h1 h2).I₀ ∪ (coreSetup T T.unitSet h1 h2).Z,
          i < T.c := fun i hi => by
        rw [hE] at hi
        obtain ⟨hne, hi'⟩ := Finset.mem_erase.mp hi
        have := (capRows_range hA hi').2
        omega
      obtain ⟨y, hp, -, -⟩ := (coreSetup T T.unitSet h1 h2).capVector_limit hdet0 T.c
      obtain ⟨yR, -, hyR, -⟩ := (coreSetup T ZR hIZ hCZ).proj_exists hdet
        ((coreSetup T T.unitSet h1 h2).fullResidual T.c y)
      refine ⟨yR, ⟨hyR.1, fun j hj => (hyR.2 j hj).trans (hrd0 _ hdet0 hE hF y hp j hj)⟩,
        fun xr0 hx => ?_⟩
      have hx' : (coreSetup T ZR hIZ hCZ).IsProj
          ((coreSetup T T.unitSet h1 h2).weightedResidual T.c y) xr0 :=
        ⟨hx.1, fun j hj => (hx.2 j hj).trans (hrw0 _ hdet0 hE hF y hp j hj).symm⟩
      refine ⟨?_, ?_⟩
      · exact ProjSetup.upper_weighted_top (S := coreSetup T T.unitSet h1 h2)
          (R := coreSetup T ZR hIZ hCZ) hdet0 T.c hlt0 T.σ hdet (Finset.mem_union_right _ hcZ)
          (fun _ => hσ)
          (fun i hi hn => absurd (Finset.mem_union_left _ hi) hn)
          (fun i hi hn hiC => (Finset.disjoint_left.mp h2 hiC hi).elim)
          (fun j hj => Or.inl (Finset.mem_union_left _ hj))
          (fun z hz => Or.inl (fun h => Finset.disjoint_left.mp hIZ h hz)) hp hx'
      · have hEt : T.σ ∈ T.C₀ ∪ ZR ∧ T.σ ∉ T.capCols :=
          ⟨hσ ▸ Finset.mem_union_right _ hcZ, fun h => lt_irrefl _ (hσ ▸ hcols _ h)⟩
        rw [if_pos hEt, map_one,
          coeff_zero_numer_unit (coreSetup T ZR hIZ hCZ) T.c hcZ
            (fun i hi => hI i hi) (fun z hz => (hrange z (Finset.mem_union_right _ hz)).2)]
        refine ProjSetup.upper_one_limit (S := coreSetup T T.unitSet h1 h2)
          (R := coreSetup T ZR hIZ hCZ) hdet0 T.c hlt0 hdet (Finset.mem_union_right _ hcZ)
          (fun i hi => Finset.mem_union_left _ hi)
          (fun i hi _ hC => Finset.disjoint_left.mp h2 hC hi) hp hyR
    · -- no row of the return setup reaches the top: both limits hold exactly
      have hZc : ∀ z ∈ ZR, z < T.c := fun z hz => by
        have := (hrange z (Finset.mem_union_right _ hz)).2
        have hne : z ≠ T.c := fun e => hcZ (e ▸ hz)
        omega
      obtain ⟨yR, -, hyR, -⟩ := (coreSetup T ZR hIZ hCZ).proj_exists hdet rd
      refine ⟨yR, hyR, fun xr0 hx => ?_⟩
      have hcR : T.c ∉ (coreSetup T ZR hIZ hCZ).I₀ ∪ (coreSetup T ZR hIZ hCZ).Z := by
        intro h
        change T.c ∈ T.I₀ ∪ ZR at h
        rcases Finset.mem_union.mp h with h | h
        · exact hc h
        · exact hcZ h
      have hx0 : xr0 T.c = 0 := hx.1 T.c hcR
      have hnE : ¬ (T.σ ∈ T.C₀ ∪ ZR ∧ T.σ ∉ T.capCols) := fun h => by
        rw [hσ] at h
        rcases Finset.mem_union.mp h.1 with h' | h'
        · exact hcC h'
        · exact hcZ h'
      refine ⟨?_, ?_⟩
      · rw [hx0, hσ]; simpa using Small.zero 1
      · rw [if_neg hnE, map_zero, sub_zero]
        rw [numer_coeff_zero_of_lt (coreSetup T ZR hIZ hCZ) T.c yR]
        · exact Small.zero 1
        · intro i hi
          change i ∈ T.I₀ ∪ ZR at hi
          rcases Finset.mem_union.mp hi with h | h
          · exact hI i h
          · exact hZc i h

end SkewRibbonPeriod
