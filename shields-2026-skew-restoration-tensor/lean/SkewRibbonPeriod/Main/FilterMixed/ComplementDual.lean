-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/FilterMixed/ComplementDual.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/FilterMixed/ComplementDual.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/FilterMixed/ComplementDual.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.Filter.UpperEnd
import SkewRibbonPeriod.Main.Filter.LowerEnd

/-!
# The complement dual of an upper cap frame

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Type and clock compatibility"
(`prop:clocks`: "on a return band `(I, C)` to `(K ∖ C, K ∖ I)` for `K = {0, …, c}`") read on the
upper cap lists of a `CapTemplate`.

The complement dual sends a band `(I, C)` in `K = [0, c]` to `(K ∖ C, K ∖ I)`.  On the upper side of
a template it keeps the strict core `(I₀, C₀)` and the active index `σ`, replaces the common units
by the vacancies of the original, and exchanges the frame kind: a row frame (`σ` a new cap row)
becomes a column frame (`σ` removed from the cap columns) and conversely.  `dualUpper` is that
template (its lower side is a placeholder, never read).  Then

* `dualUpper_capRows`, `dualUpper_capCols`: the cap lists are `K ∖ C₊` and `K ∖ U_cap`;
* `dualUpper_upperHeight`: the upper cap height is unchanged;
* `mem_dualUpper_refRows`: a return unit of the dual is a return unit of neither original list.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open Finset

namespace CapTemplate

variable (T : CapTemplate)

/-- The vacancies of the reference units: the units of the dual frame. -/
noncomputable def dualZ : Finset ℤ := by
  classical
  exact (Finset.Icc 0 T.c).filter fun x => x ∉ T.I₀ ∧ x ∉ T.C₀ ∧ x ∉ T.Zref

/-- **The complement dual** of the upper side of a template. -/
noncomputable def dualUpper : CapTemplate where
  c := T.c
  I₀ := T.I₀
  C₀ := T.C₀
  Zref := T.dualZ
  ZrefL := ∅
  σ := T.σ
  τ := 0
  kind := if T.kind = .ordinaryRow then .mixed else .ordinaryRow
  core_range := T.core_range
  core_disjoint := T.core_disjoint
  core_card := T.core_card
  zref_vacant z hz := by
    classical
    unfold dualZ at hz
    simp only [Finset.mem_filter, Finset.mem_Icc] at hz
    exact ⟨hz.1.1, hz.1.2, hz.2.1, hz.2.2.1⟩
  zrefL_vacant z hz := absurd hz (Finset.notMem_empty z)

variable {T}

theorem mem_dualZ {x : ℤ} :
    x ∈ T.dualZ ↔ (0 ≤ x ∧ x ≤ T.c) ∧ x ∉ T.I₀ ∧ x ∉ T.C₀ ∧ x ∉ T.Zref := by
  classical
  unfold dualZ
  simp only [Finset.mem_filter, Finset.mem_Icc]

theorem dualUpper_c : T.dualUpper.c = T.c := rfl

theorem dualUpper_I₀ : T.dualUpper.I₀ = T.I₀ := rfl

theorem dualUpper_C₀ : T.dualUpper.C₀ = T.C₀ := rfl

theorem dualUpper_σ : T.dualUpper.σ = T.σ := rfl

theorem dualUpper_kind_row (h : T.kind ≠ .ordinaryRow) : T.dualUpper.kind = .ordinaryRow := by
  change (if T.kind = .ordinaryRow then RefKind.mixed else RefKind.ordinaryRow) = _
  simp [h]

theorem dualUpper_kind_ne (h : T.kind = .ordinaryRow) : T.dualUpper.kind ≠ .ordinaryRow := by
  change (if T.kind = .ordinaryRow then RefKind.mixed else RefKind.ordinaryRow) ≠ _
  simp [h]

theorem mem_dualUpper_refRows {x : ℤ} :
    x ∈ T.dualUpper.refRows ↔ (0 ≤ x ∧ x ≤ T.c) ∧ x ∉ T.refCols := by
  change x ∈ T.I₀ ∪ T.dualZ ↔ _
  rw [Finset.mem_union, mem_dualZ]
  unfold refCols
  simp only [Finset.mem_union]
  constructor
  · rintro (h | ⟨h1, h2, h3, h4⟩)
    · exact ⟨(T.core_range x (Finset.mem_union_left _ h)),
        fun hh => hh.elim (fun h' => Finset.disjoint_left.mp T.core_disjoint h h')
          (fun h' => Finset.disjoint_left.mp zref_disjoint_I₀ h h')⟩
    · exact ⟨h1, fun hh => hh.elim h3 h4⟩
  · rintro ⟨h1, h2⟩
    by_cases hI : x ∈ T.I₀
    · exact Or.inl hI
    · exact Or.inr ⟨h1, hI, fun h => h2 (Or.inl h), fun h => h2 (Or.inr h)⟩

theorem mem_dualUpper_refCols {x : ℤ} :
    x ∈ T.dualUpper.refCols ↔ (0 ≤ x ∧ x ≤ T.c) ∧ x ∉ T.refRows := by
  change x ∈ T.C₀ ∪ T.dualZ ↔ _
  rw [Finset.mem_union, mem_dualZ]
  unfold refRows
  simp only [Finset.mem_union]
  constructor
  · rintro (h | ⟨h1, h2, h3, h4⟩)
    · exact ⟨(T.core_range x (Finset.mem_union_right _ h)),
        fun hh => hh.elim (fun h' => Finset.disjoint_left.mp T.core_disjoint h' h)
          (fun h' => Finset.disjoint_left.mp zref_disjoint_C₀ h h')⟩
    · exact ⟨h1, fun hh => hh.elim h2 h4⟩
  · rintro ⟨h1, h2⟩
    by_cases hC : x ∈ T.C₀
    · exact Or.inl hC
    · exact Or.inr ⟨h1, fun h => h2 (Or.inl h), hC, fun h => h2 (Or.inr h)⟩

/-- The dual of an upper-active template is upper-active. -/
theorem dualUpper_activeUp (hA : T.ActiveUp) : T.dualUpper.ActiveUp where
  sigma_row hk := by
    have hk' : T.kind ≠ .ordinaryRow := by
      intro h; exact dualUpper_kind_ne h hk
    have h1 := hA.sigma_col hk'
    have hr : 0 ≤ T.σ ∧ T.σ ≤ T.c := by
      rcases Finset.mem_union.mp h1 with h | h
      · exact T.core_range _ (Finset.mem_union_right _ h)
      · exact ⟨(T.zref_vacant _ h).1, (T.zref_vacant _ h).2.1⟩
    refine ⟨?_, hr⟩
    rw [mem_dualUpper_refRows]
    exact fun h => h.2 h1
  sigma_col hk := by
    have hk' : T.kind = .ordinaryRow := by
      by_contra h; exact hk (dualUpper_kind_row h)
    obtain ⟨h1, h2, h3⟩ := hA.sigma_row hk'
    rw [mem_dualUpper_refCols]
    exact ⟨⟨h2, h3⟩, h1⟩

theorem dualUpper_capRows (hA : T.ActiveUp) {x : ℤ} :
    x ∈ T.dualUpper.capRows ↔ (0 ≤ x ∧ x ≤ T.c) ∧ x ∉ T.capCols := by
  by_cases hk : T.kind = .ordinaryRow
  · rw [capRows_of_ne (dualUpper_kind_ne hk), mem_dualUpper_refRows, capCols_of_row hk]
  · rw [capRows_of_row (dualUpper_kind_row hk), Finset.mem_insert, mem_dualUpper_refRows,
      capCols_of_ne hk, Finset.mem_erase]
    have h1 := hA.sigma_col hk
    have hr : 0 ≤ T.σ ∧ T.σ ≤ T.c := by
      rcases Finset.mem_union.mp h1 with h | h
      · exact T.core_range _ (Finset.mem_union_right _ h)
      · exact ⟨(T.zref_vacant _ h).1, (T.zref_vacant _ h).2.1⟩
    change x = T.σ ∨ _ ↔ _
    constructor
    · rintro (rfl | ⟨h, h'⟩)
      · exact ⟨hr, fun hh => hh.1 rfl⟩
      · exact ⟨h, fun hh => h' hh.2⟩
    · rintro ⟨h, h'⟩
      by_cases hx : x = T.σ
      · exact Or.inl hx
      · exact Or.inr ⟨h, fun hh => h' ⟨hx, hh⟩⟩

theorem dualUpper_capCols (hA : T.ActiveUp) {x : ℤ} :
    x ∈ T.dualUpper.capCols ↔ (0 ≤ x ∧ x ≤ T.c) ∧ x ∉ T.capRows := by
  by_cases hk : T.kind = .ordinaryRow
  · rw [capCols_of_ne (dualUpper_kind_ne hk), Finset.mem_erase, mem_dualUpper_refCols,
      capRows_of_row hk, Finset.mem_insert]
    obtain ⟨h1, h2, h3⟩ := hA.sigma_row hk
    change x ≠ T.σ ∧ _ ↔ _
    constructor
    · rintro ⟨h, h', h''⟩
      exact ⟨h', fun hh => hh.elim h h''⟩
    · rintro ⟨h, h'⟩
      exact ⟨fun hh => h' (Or.inl hh), h, fun hh => h' (Or.inr hh)⟩
  · rw [capCols_of_row (dualUpper_kind_row hk), mem_dualUpper_refCols, capRows_of_ne hk]

/-- The complement dual leaves the upper cap height unchanged. -/
theorem dualUpper_upperHeight (hA : T.ActiveUp) (u : ℤ) :
    T.dualUpper.upperHeight u = T.upperHeight u := by
  rw [T.dualUpper.upperHeight_eq_up (dualUpper_activeUp hA), T.upperHeight_eq_up hA]
  rfl

/-- The complement dual of the complement dual has the original cap rows. -/
theorem dualUpper_dual_capRows (hA : T.ActiveUp) {x : ℤ} :
    x ∈ T.dualUpper.dualUpper.capRows ↔ x ∈ T.capRows := by
  rw [dualUpper_capRows (dualUpper_activeUp hA), dualUpper_capCols hA]
  constructor
  · rintro ⟨h, h'⟩
    by_contra hn
    exact h' ⟨h, hn⟩
  · intro h
    exact ⟨capRows_range hA h, fun hh => hh.2 h⟩

end CapTemplate

end SkewRibbonPeriod.Response
