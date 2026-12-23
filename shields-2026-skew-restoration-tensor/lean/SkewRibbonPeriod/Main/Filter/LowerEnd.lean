-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/Filter/LowerEnd.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/Filter/LowerEnd.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/Filter/LowerEnd.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.Filter.UpperEnd
import SkewRibbonPeriod.Main.Filter.AnchoredCap

/-!
# The lower end data of the actual cap, by reflection

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Endpoint poles and outward boundary
defects" (`sec:poles`, `lem:local-forcing`: "For the lower side", the column dual).

Under `x ↦ c - x`, rows and columns exchange, the bottom column `0` becomes the top row `c`, and the
lower cap (rows `I₋`, columns `V_cap`) of a template `T` becomes the upper cap of the reflected
template `T.reflectT`, with anchor `c - τ` (`reflectT_capRows`, `reflectT_capCols`).  The lower cap
heights are the reflected upper cap heights (`reflectT_upperHeight`), so the lower end data of `T`
is the upper end data of `T.reflectT` (`lower_end_data`).

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open Finset

namespace CapTemplate

variable (T : CapTemplate)

/-- The reflected template: rows and columns exchanged by `x ↦ c - x`, `σ` and `τ` exchanged. -/
noncomputable def reflectT : CapTemplate where
  c := T.c
  I₀ := T.C₀.map (ProjSetup.refl T.c)
  C₀ := T.I₀.map (ProjSetup.refl T.c)
  Zref := T.ZrefL.map (ProjSetup.refl T.c)
  ZrefL := T.Zref.map (ProjSetup.refl T.c)
  σ := T.c - T.τ
  τ := T.c - T.σ
  kind := if T.kind = .ordinaryColumn then .ordinaryColumn else .ordinaryRow
  core_range x hx := by
    rcases Finset.mem_union.mp hx with h | h
    · have := ProjSetup.mem_map_refl.mp h
      have := T.core_range _ (Finset.mem_union_right _ this)
      omega
    · have := ProjSetup.mem_map_refl.mp h
      have := T.core_range _ (Finset.mem_union_left _ this)
      omega
  core_disjoint := by
    rw [Finset.disjoint_map]; exact T.core_disjoint.symm
  core_card := by
    rw [Finset.card_map, Finset.card_map]; exact T.core_card.symm
  zref_vacant z hz := by
    have h := ProjSetup.mem_map_refl.mp hz
    obtain ⟨h1, h2, h3, h4⟩ := T.zrefL_vacant _ h
    refine ⟨by omega, by omega, ?_, ?_⟩
    · intro hm; have := ProjSetup.mem_map_refl.mp hm; exact h4 this
    · intro hm; have := ProjSetup.mem_map_refl.mp hm; exact h3 this
  zrefL_vacant z hz := by
    have h := ProjSetup.mem_map_refl.mp hz
    obtain ⟨h1, h2, h3, h4⟩ := T.zref_vacant _ h
    refine ⟨by omega, by omega, ?_, ?_⟩
    · intro hm; have := ProjSetup.mem_map_refl.mp hm; exact h4 this
    · intro hm; have := ProjSetup.mem_map_refl.mp hm; exact h3 this

variable {T}

theorem reflectT_kind_row (hk : T.kind ≠ .ordinaryColumn) : T.reflectT.kind = .ordinaryRow := by
  unfold reflectT; simp [hk]

theorem reflectT_kind_col (hk : T.kind = .ordinaryColumn) : T.reflectT.kind ≠ .ordinaryRow := by
  unfold reflectT; simp [hk]

theorem capRows_of_row (h : T.kind = .ordinaryRow) : T.capRows = insert T.σ T.refRows := by
  unfold capRows; rw [h]

theorem capRows_of_ne (h : T.kind ≠ .ordinaryRow) : T.capRows = T.refRows := by
  unfold capRows; cases hk : T.kind <;> simp_all

theorem capCols_of_row (h : T.kind = .ordinaryRow) : T.capCols = T.refCols := by
  unfold capCols; rw [h]

theorem capCols_of_ne (h : T.kind ≠ .ordinaryRow) : T.capCols = T.refCols.erase T.σ := by
  unfold capCols; cases hk : T.kind <;> simp_all

theorem lowCapCols_of_col (h : T.kind = .ordinaryColumn) : T.lowCapCols = T.lowRefCols := by
  unfold lowCapCols; rw [h]

theorem lowCapCols_of_ne (h : T.kind ≠ .ordinaryColumn) :
    T.lowCapCols = insert T.τ T.lowRefCols := by
  unfold lowCapCols; cases hk : T.kind <;> simp_all

theorem lowCapRows_of_col (h : T.kind = .ordinaryColumn) :
    T.lowCapRows = T.lowRefRows.erase T.τ := by
  unfold lowCapRows; rw [h]

theorem lowCapRows_of_ne (h : T.kind ≠ .ordinaryColumn) : T.lowCapRows = T.lowRefRows := by
  unfold lowCapRows; cases hk : T.kind <;> simp_all

theorem mem_reflectT_refRows {x : ℤ} :
    x ∈ T.reflectT.refRows ↔ T.c - x ∈ T.lowRefCols := by
  simp only [refRows, reflectT, lowRefCols, Finset.mem_union, ProjSetup.mem_map_refl]

theorem mem_reflectT_refCols {x : ℤ} :
    x ∈ T.reflectT.refCols ↔ T.c - x ∈ T.lowRefRows := by
  simp only [refCols, reflectT, lowRefRows, Finset.mem_union, ProjSetup.mem_map_refl]

theorem reflectT_capRows : T.reflectT.capRows = T.lowCapCols.map (ProjSetup.refl T.c) := by
  ext x
  rw [ProjSetup.mem_map_refl]
  by_cases hk : T.kind = .ordinaryColumn
  · rw [capRows_of_ne (reflectT_kind_col hk), lowCapCols_of_col hk, mem_reflectT_refRows]
  · rw [capRows_of_row (reflectT_kind_row hk), lowCapCols_of_ne hk, Finset.mem_insert,
      Finset.mem_insert, mem_reflectT_refRows]
    change x = T.c - T.τ ∨ _ ↔ _
    exact or_congr ⟨fun h => by omega, fun h => by omega⟩ Iff.rfl

theorem reflectT_capCols : T.reflectT.capCols = T.lowCapRows.map (ProjSetup.refl T.c) := by
  ext x
  rw [ProjSetup.mem_map_refl]
  by_cases hk : T.kind = .ordinaryColumn
  · rw [capCols_of_ne (reflectT_kind_col hk), lowCapRows_of_col hk, Finset.mem_erase,
      Finset.mem_erase, mem_reflectT_refCols]
    change x ≠ T.c - T.τ ∧ _ ↔ _
    exact and_congr ⟨fun h hh => h (by omega), fun h hh => h (by omega)⟩ Iff.rfl
  · rw [capCols_of_row (reflectT_kind_row hk), lowCapRows_of_ne hk, mem_reflectT_refCols]

theorem card_gt_map_refl (t : ℤ) (S : Finset ℤ) (u : ℤ) :
    (((S.map (ProjSetup.refl t)).filter (fun y => u < y)).card : ℤ) =
      (S.filter (fun y => y ≤ t - u - 1)).card := by
  have h := card_filter_map_refl t S (u + 1)
  have e : (S.map (ProjSetup.refl t)).filter (fun y => u < y) =
      (S.map (ProjSetup.refl t)).filter (fun y => u + 1 ≤ y) :=
    Finset.filter_congr fun y _ => by omega
  have e2 : S.filter (fun y => y ≤ t - u - 1) = S.filter (fun y => y ≤ t - (u + 1)) :=
    Finset.filter_congr fun y _ => by omega
  rw [e, e2, h]

/-- The reflected upper cap height is the lower cap height. -/
theorem reflectT_upperHeight (u : ℤ) :
    T.reflectT.upperHeight u = T.lowerHeight (T.c - u - 1) := by
  unfold upperHeight lowerHeight
  rw [reflectT_capRows, reflectT_capCols, card_gt_map_refl, card_gt_map_refl]

theorem reflectT_kind_eq_row : T.reflectT.kind = .ordinaryRow ↔ T.kind ≠ .ordinaryColumn := by
  unfold reflectT
  by_cases h : T.kind = .ordinaryColumn <;> simp [h]

/-- The hypotheses on `σ` of the reflected template are the hypotheses on `τ` of `T`. -/
theorem reflectT_activeUp (hA : T.Active) : T.reflectT.ActiveUp where
  sigma_row hk := by
    have hk' := reflectT_kind_eq_row.mp hk
    obtain ⟨h1, h2, h3⟩ := hA.tau_row hk'
    refine ⟨?_, by change 0 ≤ T.c - T.τ; omega, by change T.c - T.τ ≤ T.c; omega⟩
    rw [mem_reflectT_refRows]
    change T.c - (T.c - T.τ) ∉ _
    rw [show T.c - (T.c - T.τ) = T.τ by ring]; exact h1
  sigma_col hk := by
    have hk' : T.kind = .ordinaryColumn := by
      by_contra h; exact hk (reflectT_kind_row h)
    rw [mem_reflectT_refCols]
    change T.c - (T.c - T.τ) ∈ _
    rw [show T.c - (T.c - T.τ) = T.τ by ring]; exact hA.tau_col hk'

/-- The top row of the cap and the cap columns below it, from the positive heights. -/
theorem top_of_heights (hA : T.ActiveUp) (hc0 : 0 < T.c)
    (hU : ∀ u, 0 ≤ u → u < T.c → 1 ≤ T.upperHeight u) :
    T.c ∈ T.capRows ∧ ∀ y ∈ T.capCols, y < T.c := by
  have h := hU (T.c - 1) (by omega) (by omega)
  unfold upperHeight at h
  have hrow : ∀ x ∈ T.capRows.filter (fun i => T.c - 1 < i), x = T.c := fun x hx => by
    obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
    have := (capRows_range hA hx1).2; omega
  have hsub : T.capRows.filter (fun i => T.c - 1 < i) ⊆ {T.c} := fun x hx =>
    Finset.mem_singleton.mpr (hrow x hx)
  have hle : (T.capRows.filter (fun i => T.c - 1 < i)).card ≤ 1 := by
    simpa using Finset.card_le_card hsub
  constructor
  · by_contra hn
    have : T.capRows.filter (fun i => T.c - 1 < i) = ∅ :=
      Finset.filter_false_of_mem fun x hx hx' => hn (by
        have := (capRows_range hA hx).2; have : x = T.c := by omega
        exact this ▸ hx)
    rw [this] at h; simp at h
    have := Int.natCast_nonneg (T.capCols.filter (fun x => T.c ≤ x)).card
    omega
  · intro y hy
    by_contra hyc
    have hyc' : y = T.c := by have := (capCols_range hy).2; omega
    have hmem : T.c ∈ T.capCols.filter (fun j => T.c - 1 < j) :=
      Finset.mem_filter.mpr ⟨hyc' ▸ hy, by omega⟩
    have := Finset.card_pos.mpr ⟨_, hmem⟩
    omega

end CapTemplate

/-- **The lower end data of the actual cap**, as the upper end data of the reflected template:
for `0 < τ`, with the lower cap heights positive, the lowest component of the core, with the lower
anchored cap forcing, satisfies the hypotheses of `end_filter_all`. -/
theorem lower_end_data (T : CapTemplate) (hA : T.Active)
    (hL : ∀ u, 0 ≤ u → u < T.c → 1 ≤ T.lowerHeight u) (hτ : 0 < T.τ) (hτc : T.τ ≤ T.c)
    (Z : Finset ℤ)
    (hIZ : Disjoint T.I₀ Z) (hCZ : Disjoint T.C₀ Z) (hZpos : ∀ z ∈ Z, 0 < z) :
    ∃ (hU' : ∀ u, 0 ≤ u → u < T.reflectT.c → 1 ≤ T.reflectT.upperHeight u)
      (hcap' : T.reflectT.c ∈ T.reflectT.capRows)
      (hcols' : ∀ y ∈ T.reflectT.capCols, y < T.reflectT.c)
      (hσc' : T.reflectT.σ < T.reflectT.c)
      (hIZ' : Disjoint T.reflectT.I₀ (Z.map (ProjSetup.refl T.c)))
      (hCZ' : Disjoint T.reflectT.C₀ (Z.map (ProjSetup.refl T.c)))
      (hZc' : ∀ z ∈ Z.map (ProjSetup.refl T.c), z < T.reflectT.c),
      UpperEndData T.reflectT (T.reflectT_activeUp hA) hU' hcap' hcols' hσc'
        (Z.map (ProjSetup.refl T.c)) hIZ' hCZ' hZc' := by
  have hU' : ∀ u, 0 ≤ u → u < T.reflectT.c → 1 ≤ T.reflectT.upperHeight u := fun u h1 h2 => by
    rw [T.reflectT_upperHeight]
    exact hL _ (by change u < T.c at h2; omega) (by change 0 ≤ u at h1; omega)
  have hc0 : 0 < T.reflectT.c := by change 0 < T.c; omega
  obtain ⟨hcap', hcols'⟩ := T.reflectT.top_of_heights (T.reflectT_activeUp hA) hc0 hU'
  have hσc' : T.reflectT.σ < T.reflectT.c := by change T.c - T.τ < T.c; omega
  have hIZ' : Disjoint T.reflectT.I₀ (Z.map (ProjSetup.refl T.c)) :=
    Finset.disjoint_map _ |>.mpr hCZ
  have hCZ' : Disjoint T.reflectT.C₀ (Z.map (ProjSetup.refl T.c)) :=
    Finset.disjoint_map _ |>.mpr hIZ
  have hZc' : ∀ z ∈ Z.map (ProjSetup.refl T.c), z < T.reflectT.c := fun z hz => by
    have := hZpos _ (ProjSetup.mem_map_refl.mp hz)
    change z < T.c; omega
  exact ⟨hU', hcap', hcols', hσc', hIZ', hCZ', hZc', upper_end_data _ _ _ _ _ _ _ _ _ _⟩

end SkewRibbonPeriod.Response
