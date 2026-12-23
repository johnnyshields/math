-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/Filter/AnchoredCap.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/Filter/AnchoredCap.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/Filter/AnchoredCap.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.Filter.ActualInstance
import SkewRibbonPeriod.Response.CapInstance

/-!
# The anchored upper cap as the cap of a modified core

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Endpoint poles and outward boundary
defects" (`sec:poles`, `lem:first-response`, `lem:local-forcing`, `eq:cap-pole-regular`: the three
anchor cases of the upper cap).

The upper cap of a `CapTemplate` has rows `capRows` and columns `capCols`, which differ from the
reference lists by the anchor `σ`: a vacancy row (kind `ordinaryRow`), a vacancy column or a proper
core column, possibly the bottom column (the other kinds).  With the top row `c ∈ I₀` the cap
vector `ℓ` is normalized by `ℓ_c = 1` and annihilates the cap columns.  Remove the units
`Z = Zref ∖ {σ}` (those with both a row and a column in the cap), together with the anchor itself
when it is a cap row of kind `ordinaryRow` lying in `C₀` (a shared unit of the cap), and the top row
`c`: what remains is a square weak core `(capCoreRows, capCoreCols)`, namely `(I₀ - c + σ, C₀)` at a
vacancy anchor and `(I₀ - c, C₀ - σ)` at a core-column anchor, whatever the kind.  Its height is the cap height lowered by `1_{u < c}`, so
it is feasible exactly when the cap heights are positive on `[0, c)`.

So the anchored cap vector is the unanchored cap vector of the `ProjSetup` `capSetup`, over the
modified core, with the same units, and `capLim`, `capG`, `capVector_limit` and
`upper_first_response_gen` describe it.

* `capRows_eq`, `capCols_eq`: the cap lists are `{c} ∪ I₀' ∪ Z` and `C₀' ∪ Z`.
* `feas_capCore`: the modified core is feasible.
* `capSetup`, `capSetup_det_ne_zero`: the setup and the invertibility of its core block.
* `anchored_capVector_limit`: existence, uniqueness and the limit of the anchored cap vector.

**Differs from the paper's route.**  The paper reads the anchored vectors off the complete solve of
the bordered system; here the anchored vector is the unanchored cap of the modified core, so the
existing limit theory applies unchanged, and no bordering is needed.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open Finset HahnSeries SkewRibbonPeriod.Contacts

namespace CapTemplate

variable (T : CapTemplate)

/-- The units of the upper cap: the reference vacancies other than the anchor, together with the
anchor itself when it is a row of the cap and a core column, so that it is a row and a column of
the cap at once. -/
def unitSet : Finset ℤ :=
  T.Zref.erase T.σ ∪ (if T.kind = .ordinaryRow ∧ T.σ ∈ T.C₀ then {T.σ} else ∅)

/-- The core rows of the anchored cap: the cap rows other than the units and the top row. -/
def capCoreRows : Finset ℤ := (T.capRows \ T.unitSet).erase T.c

/-- The core columns of the anchored cap: the cap columns other than the units. -/
def capCoreCols : Finset ℤ := T.capCols \ T.unitSet

variable {T}

theorem mem_capRows {x : ℤ} :
    x ∈ T.capRows ↔ x ∈ T.I₀ ∨ x ∈ T.Zref ∨ (T.kind = .ordinaryRow ∧ x = T.σ) := by
  unfold capRows refRows
  cases hk : T.kind <;> simp [hk] <;> tauto

theorem mem_capCols {x : ℤ} :
    x ∈ T.capCols ↔ (x ∈ T.C₀ ∨ x ∈ T.Zref) ∧ (T.kind = .ordinaryRow ∨ x ≠ T.σ) := by
  unfold capCols refCols
  cases hk : T.kind <;> simp [Finset.mem_erase] <;> tauto

theorem mem_unitSet {x : ℤ} :
    x ∈ T.unitSet ↔ (x ∈ T.Zref ∧ x ≠ T.σ) ∨ (x = T.σ ∧ T.kind = .ordinaryRow ∧ T.σ ∈ T.C₀) := by
  unfold unitSet
  rw [Finset.mem_union, Finset.mem_erase]
  by_cases h : T.kind = .ordinaryRow ∧ T.σ ∈ T.C₀
  · simp [h, and_comm]
  · simp [h, and_comm]

theorem mem_capCoreRows {x : ℤ} :
    x ∈ T.capCoreRows ↔ x ≠ T.c ∧ x ∈ T.capRows ∧ x ∉ T.unitSet := by
  unfold capCoreRows
  rw [Finset.mem_erase, Finset.mem_sdiff]

theorem mem_capCoreCols {x : ℤ} :
    x ∈ T.capCoreCols ↔ x ∈ T.capCols ∧ x ∉ T.unitSet := by
  unfold capCoreCols
  rw [Finset.mem_sdiff]

theorem capRows_range (hA : T.ActiveUp) {x : ℤ} (hx : x ∈ T.capRows) : 0 ≤ x ∧ x ≤ T.c := by
  rcases mem_capRows.mp hx with h | h | ⟨hk, rfl⟩
  · exact T.core_range x (Finset.mem_union_left _ h)
  · exact ⟨(T.zref_vacant x h).1, (T.zref_vacant x h).2.1⟩
  · exact (hA.sigma_row hk).2

theorem capCols_range {x : ℤ} (hx : x ∈ T.capCols) : 0 ≤ x ∧ x ≤ T.c := by
  rcases (mem_capCols.mp hx).1 with h | h
  · exact T.core_range x (Finset.mem_union_right _ h)
  · exact ⟨(T.zref_vacant x h).1, (T.zref_vacant x h).2.1⟩

theorem unitSet_subset_rows {x : ℤ} (h : x ∈ T.unitSet) : x ∈ T.capRows := by
  rcases mem_unitSet.mp h with ⟨h, -⟩ | ⟨rfl, hk, -⟩
  · exact mem_capRows.mpr (Or.inr (Or.inl h))
  · exact mem_capRows.mpr (Or.inr (Or.inr ⟨hk, rfl⟩))

theorem unitSet_subset_cols {x : ℤ} (h : x ∈ T.unitSet) : x ∈ T.capCols := by
  rcases mem_unitSet.mp h with ⟨h, hx⟩ | ⟨rfl, hk, hC⟩
  · exact mem_capCols.mpr ⟨Or.inr h, Or.inr hx⟩
  · exact mem_capCols.mpr ⟨Or.inl hC, Or.inl hk⟩

theorem capRows_eq (hc : T.c ∈ T.I₀) :
    T.capRows = insert T.c (T.capCoreRows ∪ T.unitSet) := by
  ext x
  rw [Finset.mem_insert, Finset.mem_union, mem_capCoreRows]
  by_cases hxc : x = T.c
  · subst hxc; simp [mem_capRows, hc]
  · by_cases hu : x ∈ T.unitSet
    · simp [hxc, hu, unitSet_subset_rows hu]
    · simp [hxc, hu]

theorem capCols_eq : T.capCols = T.capCoreCols ∪ T.unitSet := by
  ext x
  rw [Finset.mem_union, mem_capCoreCols]
  by_cases hu : x ∈ T.unitSet
  · simp [hu, unitSet_subset_cols hu]
  · simp [hu]

theorem disjoint_rows_units : Disjoint T.capCoreRows T.unitSet := by
  rw [Finset.disjoint_left]; intro x hx hu
  exact (mem_capCoreRows.mp hx).2.2 hu

theorem disjoint_cols_units : Disjoint T.capCoreCols T.unitSet := by
  rw [Finset.disjoint_left]; intro x hx hu
  exact (mem_capCoreCols.mp hx).2 hu

theorem top_not_mem (hc : T.c ∈ T.I₀) : T.c ∉ T.capCoreRows ∪ T.unitSet := by
  intro h
  rcases Finset.mem_union.mp h with h | h
  · exact (mem_capCoreRows.mp h).1 rfl
  · rcases mem_unitSet.mp h with ⟨h, -⟩ | ⟨h, -, hC⟩
    · exact (T.zref_vacant T.c h).2.2.1 hc
    · exact Finset.disjoint_left.mp T.core_disjoint hc (h ▸ hC)

theorem disjoint_core (hA : T.ActiveUp) : Disjoint T.capCoreRows T.capCoreCols := by
  rw [Finset.disjoint_left]; intro x hx hy
  obtain ⟨-, hr, hnu⟩ := mem_capCoreRows.mp hx
  obtain ⟨hcol, -⟩ := mem_capCoreCols.mp hy
  obtain ⟨hcc, hk⟩ := mem_capCols.mp hcol
  rcases mem_capRows.mp hr with h | h | ⟨hrow, rfl⟩
  · rcases hcc with h' | h'
    · exact Finset.disjoint_left.mp T.core_disjoint h h'
    · exact (T.zref_vacant x h').2.2.1 h
  · have : x = T.σ := by
      by_contra hne; exact hnu (mem_unitSet.mpr (Or.inl ⟨h, hne⟩))
    subst this
    rcases hk with hk | hk
    · exact (hA.sigma_row hk).1 (Finset.mem_union_right _ h)
    · exact hk rfl
  · rcases hcc with h' | h'
    · exact hnu (mem_unitSet.mpr (Or.inr ⟨rfl, hrow, h'⟩))
    · exact (hA.sigma_row hrow).1 (Finset.mem_union_right _ h')

theorem card_filter_gt_union {A B : Finset ℤ} (h : Disjoint A B) (u : ℤ) :
    (((A ∪ B).filter fun x => u < x).card : ℤ) =
      (A.filter fun x => u < x).card + (B.filter fun x => u < x).card := by
  rw [card_filter_union_disjoint _ _ h]; push_cast; ring

/-- The height of the anchored core is the upper cap height lowered by the top row. -/
theorem capCoreHeight_eq (hA : T.ActiveUp) (hc : T.c ∈ T.I₀) (u : ℤ) :
    ((T.capCoreRows.filter fun x => u < x).card : ℤ) - (T.capCoreCols.filter fun x => u < x).card
      = T.upperHeight u - (if u < T.c then 1 else 0) := by
  unfold upperHeight
  rw [capRows_eq hc, capCols_eq]
  have hd : Disjoint T.capCoreRows T.unitSet := disjoint_rows_units
  have hd' : Disjoint T.capCoreCols T.unitSet := disjoint_cols_units
  rw [card_filter_gt_insert (top_not_mem hc), card_filter_gt_union hd, card_filter_gt_union hd']
  ring

theorem capCoreCard (hA : T.ActiveUp) (hc : T.c ∈ T.I₀) :
    T.capCoreCols.card = T.capCoreRows.card := by
  have h := capCoreHeight_eq hA hc (-1)
  have h1 : T.capCoreRows.filter (fun x => (-1 : ℤ) < x) = T.capCoreRows :=
    Finset.filter_true_of_mem fun x hx => by
      have := (capRows_range hA (mem_capCoreRows.mp hx).2.1).1; omega
  have h2 : T.capCoreCols.filter (fun x => (-1 : ℤ) < x) = T.capCoreCols :=
    Finset.filter_true_of_mem fun x hx => by
      have := (capCols_range (mem_capCoreCols.mp hx).1).1; omega
  rw [h1, h2] at h
  have h3 := T.upperHeight_eq_up hA (-1)
  have h4 := hD_zero_of_lt (T := T) (u := -1) (by omega)
  have h5 : (0 : ℤ) ≤ T.σ := T.sigma_nonneg hA
  have hcpos : (-1 : ℤ) < T.c := by
    have := (T.core_range T.c (Finset.mem_union_left _ hc)).1; omega
  rw [if_pos (by omega)] at h3
  rw [if_pos hcpos] at h
  omega

/-- The anchored core is feasible when the upper cap heights are positive. -/
theorem feas_capCore (hA : T.ActiveUp) (hc : T.c ∈ T.I₀)
    (hU : ∀ u, 0 ≤ u → u < T.c → 1 ≤ T.upperHeight u) :
    Feas T.capCoreRows T.capCoreCols := by
  refine ⟨capCoreCard hA hc, fun x => ?_⟩
  rw [card_ge_eq, card_ge_eq]
  have h := capCoreHeight_eq hA hc (x - 1)
  by_cases hx0 : x - 1 < 0
  · have h1 : T.capCoreRows.filter (fun y => x - 1 < y) = T.capCoreRows :=
      Finset.filter_true_of_mem fun y hy => by
        have := (capRows_range hA (mem_capCoreRows.mp hy).2.1).1; omega
    have h2 : T.capCoreCols.filter (fun y => x - 1 < y) = T.capCoreCols :=
      Finset.filter_true_of_mem fun y hy => by
        have := (capCols_range (mem_capCoreCols.mp hy).1).1; omega
    rw [h1, h2]
    have := capCoreCard hA hc
    omega
  · by_cases hxc : x - 1 < T.c
    · have := hU (x - 1) (by omega) hxc
      rw [if_pos hxc] at h
      omega
    · rw [if_neg hxc] at h
      have h0 : T.upperHeight (x - 1) = 0 := by
        unfold upperHeight
        have e1 : T.capRows.filter (fun y => x - 1 < y) = ∅ :=
          Finset.filter_false_of_mem fun y hy => by
            have := (capRows_range hA hy).2; omega
        have e2 : T.capCols.filter (fun y => x - 1 < y) = ∅ :=
          Finset.filter_false_of_mem fun y hy => by
            have := (capCols_range hy).2; omega
        rw [e1, e2]; simp
      omega

end CapTemplate

/-- The setup of the anchored upper cap: the modified core with the units `Zref ∖ {σ}`. -/
noncomputable def capSetup (T : CapTemplate) (hA : T.ActiveUp) (hc : T.c ∈ T.I₀) :
    ProjSetup where
  I₀ := T.capCoreRows
  C₀ := T.capCoreCols
  Z := T.unitSet
  hIZ := CapTemplate.disjoint_rows_units
  hCZ := CapTemplate.disjoint_cols_units
  hIC := CapTemplate.disjoint_core hA
  e := sortedEquiv T.capCoreRows T.capCoreCols (CapTemplate.capCoreCard hA hc).symm

/-- The core block of the anchored cap is invertible. -/
theorem capSetup_det_ne_zero (T : CapTemplate) (hA : T.ActiveUp) (hc : T.c ∈ T.I₀)
    (hU : ∀ u, 0 ≤ u → u < T.c → 1 ≤ T.upperHeight u) :
    (capSetup T hA hc).A.det ≠ 0 :=
  projA_det_ne_zero _
    (fun k k' h => sortedEquiv_mono T.capCoreRows T.capCoreCols (CapTemplate.capCoreCard hA hc).symm k k' h)
    (fun k => sortedEquiv_le T.capCoreRows T.capCoreCols (CapTemplate.capCoreCard hA hc).symm (T.feas_capCore hA hc hU) k)

/-- Every row of the anchored cap setup lies below the top row. -/
theorem capSetup_rows_lt (T : CapTemplate) (hA : T.ActiveUp) (hc : T.c ∈ T.I₀) :
    ∀ i ∈ (capSetup T hA hc).I₀ ∪ (capSetup T hA hc).Z, i < T.c := by
  intro i hi
  rcases Finset.mem_union.mp hi with h | h
  · have h := CapTemplate.mem_capCoreRows.mp h
    have := (CapTemplate.capRows_range hA h.2.1).2
    have := h.1; omega
  · have hr := CapTemplate.capRows_range hA (CapTemplate.unitSet_subset_rows h)
    have hne : i ≠ T.c := fun e =>
      CapTemplate.top_not_mem hc (Finset.mem_union_right _ (e ▸ h))
    omega

/-- **The anchored cap vector.**  The vector normalized by `ℓ_c = 1` and annihilating the cap
columns exists, is unique, and is `O(ν⁻¹)` on the units and `ℓ_∞ + O(ν⁻¹)` on the core rows, with
`ℓ_∞` the limit of the modified core. -/
theorem anchored_capVector_limit (T : CapTemplate) (hA : T.ActiveUp) (hc : T.c ∈ T.I₀)
    (hU : ∀ u, 0 ≤ u → u < T.c → 1 ≤ T.upperHeight u) :
    ∃ y : ℤ → HahnSeries ℤ LamK, (capSetup T hA hc).IsProj (ProjSetup.capRhs T.c) y ∧
      (∀ y', (capSetup T hA hc).IsProj (ProjSetup.capRhs T.c) y' → y' = y) ∧
      ∀ i ∈ (capSetup T hA hc).I₀ ∪ (capSetup T hA hc).Z,
        Small 1 (y i - cK ((capSetup T hA hc).capLim T.c i)) :=
  (capSetup T hA hc).capVector_limit (capSetup_det_ne_zero T hA hc hU) T.c

end SkewRibbonPeriod.Response
