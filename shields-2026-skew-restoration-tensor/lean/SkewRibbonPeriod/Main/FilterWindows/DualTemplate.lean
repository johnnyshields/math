-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/FilterWindows/DualTemplate.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/FilterWindows/DualTemplate.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/FilterWindows/DualTemplate.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.FilterWindows.ComparisonAnti
import SkewRibbonPeriod.Main.FilterMixed.MixedStates
import SkewRibbonPeriod.Response.Producers.Assemble

/-!
# The complement dual of an ordinary cap template

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Type and clock compatibility"
(`prop:clocks`: "on a return band `(I, C)` to `(K ∖ C, K ∖ I)` for `K = {0, …, c}`").

The complement dual `T.dual` of an ordinary cap template (a row or a column frame) keeps the
strict core `(I₀, C₀)` and the active indices `σ`, `τ`, replaces the common units of both return
pairs by the vacancies of the original, and exchanges the frame kind: row becomes column and
column becomes row.  Its four reference lists and four cap lists are the complements in
`K = [0, c]` of the original lists, exchanged: `refRows* = K ∖ refCols`, `capRows* = K ∖ capCols`,
`lowCapRows* = K ∖ lowCapCols`, and so on.  Antitransposition exchanges the proper flags by
complement (`ComparisonAnti`), so for a template whose lists are those of `S` the dual has the
lists of `AT S` (`dual_actual`), with the same cap heights.

`ActualTemplate S g r A T` records that `T` is an actual cap template of `S` over the
`p`-translate bands, `p = A g`.

**Differs from the paper's route.**  The dual is built on the lists of the template rather than
by antitransposing the whole comparison, which would need `JointBelow` invariant under the
Schur involution.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open Finset SkewGluing

namespace CapTemplate

variable (T : CapTemplate)

/-- The vacancies of the lower reference units. -/
noncomputable def dualZL : Finset ℤ := by
  classical
  exact (Finset.Icc 0 T.c).filter fun x => x ∉ T.I₀ ∧ x ∉ T.C₀ ∧ x ∉ T.ZrefL

/-- The kind of the complement dual: row and column exchange. -/
def dualKind : RefKind → RefKind
  | .ordinaryRow => .ordinaryColumn
  | .ordinaryColumn => .ordinaryRow
  | .mixed => .mixed

/-- **The complement dual** of a cap template. -/
noncomputable def dual : CapTemplate where
  c := T.c
  I₀ := T.I₀
  C₀ := T.C₀
  Zref := T.dualZ
  ZrefL := T.dualZL
  σ := T.σ
  τ := T.τ
  kind := dualKind T.kind
  core_range := T.core_range
  core_disjoint := T.core_disjoint
  core_card := T.core_card
  zref_vacant z hz := by
    classical
    unfold dualZ at hz
    simp only [Finset.mem_filter, Finset.mem_Icc] at hz
    exact ⟨hz.1.1, hz.1.2, hz.2.1, hz.2.2.1⟩
  zrefL_vacant z hz := by
    classical
    unfold dualZL at hz
    simp only [Finset.mem_filter, Finset.mem_Icc] at hz
    exact ⟨hz.1.1, hz.1.2, hz.2.1, hz.2.2.1⟩

variable {T}

theorem mem_dualZL {x : ℤ} :
    x ∈ T.dualZL ↔ (0 ≤ x ∧ x ≤ T.c) ∧ x ∉ T.I₀ ∧ x ∉ T.C₀ ∧ x ∉ T.ZrefL := by
  classical
  unfold dualZL
  simp only [Finset.mem_filter, Finset.mem_Icc]

theorem dual_c : T.dual.c = T.c := rfl

theorem dual_σ : T.dual.σ = T.σ := rfl

theorem dual_τ : T.dual.τ = T.τ := rfl

theorem dual_I₀ : T.dual.I₀ = T.I₀ := rfl

theorem dual_C₀ : T.dual.C₀ = T.C₀ := rfl

theorem dual_kind_row (h : T.kind = .ordinaryRow) : T.dual.kind = .ordinaryColumn := by
  change dualKind T.kind = _
  rw [h]; rfl

theorem dual_kind_col (h : T.kind = .ordinaryColumn) : T.dual.kind = .ordinaryRow := by
  change dualKind T.kind = _
  rw [h]; rfl

theorem dual_kind_ne_mixed (h : T.kind ≠ .mixed) : T.dual.kind ≠ .mixed := by
  change dualKind T.kind ≠ _
  cases hk : T.kind <;> simp [dualKind] <;> exact absurd hk h

theorem mem_dual_refRows {x : ℤ} :
    x ∈ T.dual.refRows ↔ (0 ≤ x ∧ x ≤ T.c) ∧ x ∉ T.refCols :=
  mem_dualUpper_refRows

theorem mem_dual_refCols {x : ℤ} :
    x ∈ T.dual.refCols ↔ (0 ≤ x ∧ x ≤ T.c) ∧ x ∉ T.refRows :=
  mem_dualUpper_refCols

theorem mem_dual_lowRefRows {x : ℤ} :
    x ∈ T.dual.lowRefRows ↔ (0 ≤ x ∧ x ≤ T.c) ∧ x ∉ T.lowRefCols := by
  change x ∈ T.I₀ ∪ T.dualZL ↔ _
  rw [Finset.mem_union, mem_dualZL]
  unfold lowRefCols
  simp only [Finset.mem_union]
  constructor
  · rintro (h | ⟨h1, h2, h3, h4⟩)
    · exact ⟨(T.core_range x (Finset.mem_union_left _ h)),
        fun hh => hh.elim (fun h' => Finset.disjoint_left.mp T.core_disjoint h h')
          (fun h' => Finset.disjoint_left.mp zrefL_disjoint_I₀ h h')⟩
    · exact ⟨h1, fun hh => hh.elim h3 h4⟩
  · rintro ⟨h1, h2⟩
    by_cases hI : x ∈ T.I₀
    · exact Or.inl hI
    · exact Or.inr ⟨h1, hI, fun h => h2 (Or.inl h), fun h => h2 (Or.inr h)⟩

theorem mem_dual_lowRefCols {x : ℤ} :
    x ∈ T.dual.lowRefCols ↔ (0 ≤ x ∧ x ≤ T.c) ∧ x ∉ T.lowRefRows := by
  change x ∈ T.C₀ ∪ T.dualZL ↔ _
  rw [Finset.mem_union, mem_dualZL]
  unfold lowRefRows
  simp only [Finset.mem_union]
  constructor
  · rintro (h | ⟨h1, h2, h3, h4⟩)
    · exact ⟨(T.core_range x (Finset.mem_union_right _ h)),
        fun hh => hh.elim (fun h' => Finset.disjoint_left.mp T.core_disjoint h' h)
          (fun h' => Finset.disjoint_left.mp zrefL_disjoint_C₀ h h')⟩
    · exact ⟨h1, fun hh => hh.elim h2 h4⟩
  · rintro ⟨h1, h2⟩
    by_cases hC : x ∈ T.C₀
    · exact Or.inl hC
    · exact Or.inr ⟨h1, fun h => h2 (Or.inl h), hC, fun h => h2 (Or.inr h)⟩

theorem lowRefRows_range {x : ℤ} (hx : x ∈ T.lowRefRows) : 0 ≤ x ∧ x ≤ T.c := by
  rcases Finset.mem_union.mp hx with h | h
  · exact T.core_range x (Finset.mem_union_left _ h)
  · exact ⟨(T.zrefL_vacant x h).1, (T.zrefL_vacant x h).2.1⟩

theorem lowRefCols_range {x : ℤ} (hx : x ∈ T.lowRefCols) : 0 ≤ x ∧ x ≤ T.c := by
  rcases Finset.mem_union.mp hx with h | h
  · exact T.core_range x (Finset.mem_union_right _ h)
  · exact ⟨(T.zrefL_vacant x h).1, (T.zrefL_vacant x h).2.1⟩

theorem refRows_range {x : ℤ} (hx : x ∈ T.refRows) : 0 ≤ x ∧ x ≤ T.c := by
  rcases Finset.mem_union.mp hx with h | h
  · exact T.core_range x (Finset.mem_union_left _ h)
  · exact ⟨(T.zref_vacant x h).1, (T.zref_vacant x h).2.1⟩

theorem refCols_range {x : ℤ} (hx : x ∈ T.refCols) : 0 ≤ x ∧ x ≤ T.c := by
  rcases Finset.mem_union.mp hx with h | h
  · exact T.core_range x (Finset.mem_union_right _ h)
  · exact ⟨(T.zref_vacant x h).1, (T.zref_vacant x h).2.1⟩

/-- The dual of an ordinary template is active. -/
theorem dual_active (hA : T.Active) (hk : T.kind ≠ .mixed) : T.dual.Active where
  sigma_row h := by
    have hc : T.kind = .ordinaryColumn := by
      cases hk' : T.kind <;> simp_all [dual, dualKind]
    have h1 := hA.sigma_col (by rw [hc]; decide)
    refine ⟨?_, refCols_range (T := T) h1⟩
    rw [mem_dual_refRows]; exact fun hh => hh.2 h1
  sigma_col h := by
    have hr : T.kind = .ordinaryRow := by
      cases hk' : T.kind <;> simp_all [dual, dualKind]
    obtain ⟨h1, h2, h3⟩ := hA.sigma_row hr
    rw [mem_dual_refCols]; exact ⟨⟨h2, h3⟩, h1⟩
  tau_row h := by
    have hc : T.kind = .ordinaryColumn := by
      cases hk' : T.kind <;> simp_all [dual, dualKind]
    have h1 := hA.tau_col hc
    refine ⟨?_, lowRefRows_range (T := T) h1⟩
    rw [mem_dual_lowRefCols]; exact fun hh => hh.2 h1
  tau_col h := by
    have hr : T.kind = .ordinaryRow := by
      cases hk' : T.kind <;> simp_all [dual, dualKind]
    obtain ⟨h1, h2, h3⟩ := hA.tau_row (by rw [hr]; decide)
    rw [mem_dual_lowRefRows]; exact ⟨⟨h2, h3⟩, h1⟩

theorem dual_capRows_eq (hk : T.kind ≠ .mixed) : T.dual.capRows = T.dualUpper.capRows := by
  unfold capRows
  have hd : T.dual.refRows = T.dualUpper.refRows := rfl
  cases hk' : T.kind
  · have h1 : T.dual.kind = .ordinaryColumn := dual_kind_row hk'
    have h2 : T.dualUpper.kind = .mixed := by
      change (if T.kind = .ordinaryRow then RefKind.mixed else RefKind.ordinaryRow) = _
      simp [hk']
    rw [h1, h2]; exact hd
  · have h1 : T.dual.kind = .ordinaryRow := dual_kind_col hk'
    have h2 : T.dualUpper.kind = .ordinaryRow := by
      change (if T.kind = .ordinaryRow then RefKind.mixed else RefKind.ordinaryRow) = _
      simp [hk']
    rw [h1, h2]
    show insert T.σ T.dual.refRows = insert T.σ T.dualUpper.refRows
    rw [hd]
  · exact absurd hk' hk

theorem dual_capCols_eq (hk : T.kind ≠ .mixed) : T.dual.capCols = T.dualUpper.capCols := by
  unfold capCols
  have hd : T.dual.refCols = T.dualUpper.refCols := rfl
  cases hk' : T.kind
  · have h1 : T.dual.kind = .ordinaryColumn := dual_kind_row hk'
    have h2 : T.dualUpper.kind = .mixed := by
      change (if T.kind = .ordinaryRow then RefKind.mixed else RefKind.ordinaryRow) = _
      simp [hk']
    rw [h1, h2]
    show T.dual.refCols.erase T.σ = T.dualUpper.refCols.erase T.σ
    rw [hd]
  · have h1 : T.dual.kind = .ordinaryRow := dual_kind_col hk'
    have h2 : T.dualUpper.kind = .ordinaryRow := by
      change (if T.kind = .ordinaryRow then RefKind.mixed else RefKind.ordinaryRow) = _
      simp [hk']
    rw [h1, h2]; exact hd
  · exact absurd hk' hk

theorem mem_dual_capRows (hA : T.Active) (hk : T.kind ≠ .mixed) {x : ℤ} :
    x ∈ T.dual.capRows ↔ (0 ≤ x ∧ x ≤ T.c) ∧ x ∉ T.capCols := by
  rw [dual_capRows_eq hk]; exact dualUpper_capRows hA.up

theorem mem_dual_capCols (hA : T.Active) (hk : T.kind ≠ .mixed) {x : ℤ} :
    x ∈ T.dual.capCols ↔ (0 ≤ x ∧ x ≤ T.c) ∧ x ∉ T.capRows := by
  rw [dual_capCols_eq hk]; exact dualUpper_capCols hA.up

theorem mem_dual_lowCapRows (hA : T.Active) (hk : T.kind ≠ .mixed) {x : ℤ} :
    x ∈ T.dual.lowCapRows ↔ (0 ≤ x ∧ x ≤ T.c) ∧ x ∉ T.lowCapCols := by
  rcases hk' : T.kind with _ | _ | _
  · -- row: lower caps are `lowRefRows` and `insert τ lowRefCols`
    have h1 := dual_kind_row hk'
    rw [lowCapRows_of_col h1, lowCapCols_of_ne (by rw [hk']; decide), Finset.mem_erase,
      mem_dual_lowRefRows, Finset.mem_insert]
    change x ≠ T.τ ∧ _ ↔ _
    constructor
    · rintro ⟨h, h', h''⟩
      exact ⟨h', fun hh => hh.elim h h''⟩
    · rintro ⟨h, h'⟩
      exact ⟨fun hh => h' (Or.inl hh), h, fun hh => h' (Or.inr hh)⟩
  · have h1 := dual_kind_col hk'
    rw [lowCapRows_of_ne (by rw [h1]; decide), mem_dual_lowRefRows,
      lowCapCols_of_col hk']
  · exact absurd hk' hk

theorem mem_dual_lowCapCols (hA : T.Active) (hk : T.kind ≠ .mixed) {x : ℤ} :
    x ∈ T.dual.lowCapCols ↔ (0 ≤ x ∧ x ≤ T.c) ∧ x ∉ T.lowCapRows := by
  rcases hk' : T.kind with _ | _ | _
  · have h1 := dual_kind_row hk'
    rw [lowCapCols_of_col h1, mem_dual_lowRefCols, lowCapRows_of_ne (by rw [hk']; decide)]
  · have h1 := dual_kind_col hk'
    have hτ := hA.tau_col hk'
    have hτr := lowRefRows_range hτ
    rw [lowCapCols_of_ne (by rw [h1]; decide), lowCapRows_of_col hk', Finset.mem_insert,
      mem_dual_lowRefCols, Finset.mem_erase]
    change x = T.τ ∨ _ ↔ _
    constructor
    · rintro (rfl | ⟨h, h'⟩)
      · exact ⟨hτr, fun hh => hh.1 rfl⟩
      · exact ⟨h, fun hh => h' hh.2⟩
    · rintro ⟨h, h'⟩
      by_cases hx : x = T.τ
      · exact Or.inl hx
      · exact Or.inr ⟨h, fun hh => h' ⟨hx, hh⟩⟩
  · exact absurd hk' hk

theorem dual_upperHeight (hA : T.Active) (hk : T.kind ≠ .mixed) (u : ℤ) :
    T.dual.upperHeight u = T.upperHeight u := by
  rw [T.upperHeight_eq hA, T.dual.upperHeight_eq (dual_active hA hk)]
  rfl

theorem dual_lowerHeight (hA : T.Active) (hk : T.kind ≠ .mixed) (u : ℤ) :
    T.dual.lowerHeight u = T.lowerHeight u := by
  rw [T.lowerHeight_eq hA, T.dual.lowerHeight_eq (dual_active hA hk)]
  rfl

end CapTemplate

end SkewRibbonPeriod.Response

namespace SkewRibbonPeriod

open SkewGluing Response

/-- **The complement dual of a template of `S` is a template of the antitranspose.**  If the lists
of an ordinary template `T` are the cap and `p`-translate bands of `S`, those of `T.dual` are the
bands of `AT S`, and its cap heights are those of `T`. -/
theorem dual_actual {S : Diagram} (hS : IsConnectedSkew S) {p c : ℤ} (hp : 1 ≤ p)
    (hpc : 1 ≤ (span S : ℤ) - p - c) (hpc2 : p + c < (span S : ℤ)) (hc : 0 ≤ c)
    (hcN : c < (span S : ℤ)) {T : CapTemplate} (hA : T.Active) (hk : T.kind ≠ .mixed)
    (hTc : T.c = c) (h1 : T.capRows = Ucap S c) (h2 : T.capCols = Cplus S c)
    (h3 : T.lowCapRows = Iminus S c) (h4 : T.lowCapCols = Vcap S c)
    (e1 : T.refRows = refRowsOf S p c) (e2 : T.refCols = refColsOf S p c)
    (e3 : T.lowRefRows = lowRowsOf S p c) (e4 : T.lowRefCols = lowColsOf S p c) :
    T.dual.c = c ∧ T.dual.capRows = Ucap (antitranspose S) c ∧
      T.dual.capCols = Cplus (antitranspose S) c ∧
      T.dual.lowCapRows = Iminus (antitranspose S) c ∧
      T.dual.lowCapCols = Vcap (antitranspose S) c ∧
      T.dual.refRows = refRowsOf (antitranspose S) p c ∧
      T.dual.refCols = refColsOf (antitranspose S) p c ∧
      T.dual.lowRefRows = lowRowsOf (antitranspose S) p c ∧
      T.dual.lowRefCols = lowColsOf (antitranspose S) p c := by
  have hcc : c ∉ Cplus S c := fun h => lt_irrefl _ (Cplus_range hcN.le h).2
  have h0c : (0 : ℤ) ∉ Iminus S c := fun h => by have := Iminus_range h; omega
  refine ⟨hTc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext x
    rw [CapTemplate.mem_dual_capRows hA hk, h2, Ucap, Finset.mem_insert, mem_Iplus_anti hS hcN,
      hTc]
    constructor
    · rintro ⟨⟨a, b⟩, d⟩
      by_cases hx : x = c
      · exact Or.inl hx
      · exact Or.inr ⟨⟨a, by omega⟩, d⟩
    · rintro (rfl | ⟨⟨a, b⟩, d⟩)
      · exact ⟨⟨hc, le_rfl⟩, hcc⟩
      · exact ⟨⟨a, b.le⟩, d⟩
  · ext x
    rw [CapTemplate.mem_dual_capCols hA hk, h1, Ucap, Finset.mem_insert, mem_Cplus_anti hS hcN,
      hTc]
    constructor
    · rintro ⟨⟨a, b⟩, d⟩
      refine ⟨⟨a, lt_of_le_of_ne b fun hx => d (Or.inl hx)⟩, fun hh => d (Or.inr hh)⟩
    · rintro ⟨⟨a, b⟩, d⟩
      exact ⟨⟨a, b.le⟩, fun hh => hh.elim (fun e => by omega) d⟩
  · ext x
    rw [CapTemplate.mem_dual_lowCapRows hA hk, h4, Vcap, Finset.mem_insert, mem_Iminus_anti hS hcN,
      hTc]
    constructor
    · rintro ⟨⟨a, b⟩, d⟩
      refine ⟨⟨lt_of_le_of_ne a fun hx => d (Or.inl hx.symm), b⟩, fun hh => d (Or.inr hh)⟩
    · rintro ⟨⟨a, b⟩, d⟩
      exact ⟨⟨by omega, b⟩, fun hh => hh.elim (fun e => by omega) d⟩
  · ext x
    rw [CapTemplate.mem_dual_lowCapCols hA hk, h3, Vcap, Finset.mem_insert, mem_Cminus_anti hS hcN,
      hTc]
    constructor
    · rintro ⟨⟨a, b⟩, d⟩
      by_cases hx : x = 0
      · exact Or.inl hx
      · exact Or.inr ⟨⟨by omega, b⟩, d⟩
    · rintro (rfl | ⟨⟨a, b⟩, d⟩)
      · exact ⟨⟨le_rfl, hc⟩, h0c⟩
      · exact ⟨⟨by omega, b⟩, d⟩
  · ext x
    rw [CapTemplate.mem_dual_refRows, e2, mem_refRowsOf_anti hS hp hpc, hTc]
  · ext x
    rw [CapTemplate.mem_dual_refCols, e1, mem_refColsOf_anti hS hp hpc, hTc]
  · ext x
    rw [CapTemplate.mem_dual_lowRefRows, e4, mem_lowRowsOf_anti hS hp hpc2, hTc]
  · ext x
    rw [CapTemplate.mem_dual_lowRefCols, e3, mem_lowColsOf_anti hS hp hpc2, hTc]

end SkewRibbonPeriod
