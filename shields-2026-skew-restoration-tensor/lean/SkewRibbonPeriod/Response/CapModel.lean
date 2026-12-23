-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Response/CapModel.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Response/CapModel.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Response/CapModel.lean (dependency closure of the cell admission)
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# The cap and reference lists over the common weak core

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Periodic cores and actual boundary
comparisons" (`sec:geometry`, the complete weak return frames, `eq:ordinary-references`,
`eq:vacancy-template`) and section "Endpoint poles and outward boundary defects" (`sec:poles`,
`eq:reference-differences`, `eq:cap-height-pole`, `eq:cap-height-positive`).

In the relative index universe `K = [0, c]`, deleting every common beta from the reference lists
leaves the strict disjoint weak core `(I₀, C₀)`, so the upper reference lists are
`(I₀ ∪ Z_R*, C₀ ∪ Z_R*)` and the lower ones `(I₀ ∪ Z_L*, C₀ ∪ Z_L*)`, with `Z_R*`, `Z_L*` two sets of
vacancies (`eq:vacancy-template`, one restored common-beta set per frame).  The upper cap lists `(U_cap, C₊)` are recovered
from them and the active index `σ` according to the frame kind (`eq:ordinary-references` and its
column and mixed variants); the lower cap lists `(I₋, V_cap)` likewise with `τ`.  The lists are
defined from the template, so the vacancy template holds by construction.

The producers of the template, `σ`, `τ`, the frame kind and the connectedness of the caps from an
actual comparison are the chart-coding statements of `sec:geometry`; they are inputs to this
module, not proved here.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

/-- The kind of an actual reference frame (`eq:ordinary-references`): ordinary-(a) row, ordinary-(a)
column, or mixed-(d). -/
inductive RefKind
  | ordinaryRow
  | ordinaryColumn
  | mixed
  deriving DecidableEq

/-- The common weak core `(I₀, C₀)` in the relative universe `[0, c]`, the upper and lower reference
unit sets `Z_R*`, `Z_L*` of vacancies, and the active indices `σ`, `τ`. -/
structure CapTemplate where
  c : ℤ
  I₀ : Finset ℤ
  C₀ : Finset ℤ
  Zref : Finset ℤ
  ZrefL : Finset ℤ
  σ : ℤ
  τ : ℤ
  kind : RefKind
  core_range : ∀ x ∈ I₀ ∪ C₀, 0 ≤ x ∧ x ≤ c
  core_disjoint : Disjoint I₀ C₀
  core_card : I₀.card = C₀.card
  zref_vacant : ∀ z ∈ Zref, 0 ≤ z ∧ z ≤ c ∧ z ∉ I₀ ∧ z ∉ C₀
  zrefL_vacant : ∀ z ∈ ZrefL, 0 ≤ z ∧ z ≤ c ∧ z ∉ I₀ ∧ z ∉ C₀

namespace CapTemplate

variable (T : CapTemplate)

/-- The vacancy universe `Ω = K ∖ (I₀ ∪ C₀)`. -/
def Omega : Finset ℤ := (Finset.Icc 0 T.c).filter fun x => x ∉ T.I₀ ∧ x ∉ T.C₀

/-- The reference rows `I_R^*`. -/
def refRows : Finset ℤ := T.I₀ ∪ T.Zref

/-- The reference columns `C_R^*`. -/
def refCols : Finset ℤ := T.C₀ ∪ T.Zref

/-- The upper cap rows `U_cap`. -/
def capRows : Finset ℤ :=
  match T.kind with
  | .ordinaryRow => insert T.σ T.refRows
  | _ => T.refRows

/-- The upper cap columns `C₊`. -/
def capCols : Finset ℤ :=
  match T.kind with
  | .ordinaryRow => T.refCols
  | _ => T.refCols.erase T.σ

/-- The lower reference rows `I_L^*`. -/
def lowRefRows : Finset ℤ := T.I₀ ∪ T.ZrefL

/-- The lower reference columns `C_L^*`. -/
def lowRefCols : Finset ℤ := T.C₀ ∪ T.ZrefL

/-- The lower cap rows `I₋`. -/
def lowCapRows : Finset ℤ :=
  match T.kind with
  | .ordinaryColumn => T.lowRefRows.erase T.τ
  | _ => T.lowRefRows

/-- The lower cap columns `V_cap`. -/
def lowCapCols : Finset ℤ :=
  match T.kind with
  | .ordinaryColumn => T.lowRefCols
  | _ => insert T.τ T.lowRefCols

/-- The hypotheses on the active indices in each frame kind: `σ` is a new cap row not in the
reference rows (row kind), or a reference column absent from the cap (column and mixed kinds);
`τ` likewise on the lower side. -/
structure Active : Prop where
  sigma_row : T.kind = .ordinaryRow → T.σ ∉ T.refRows ∧ 0 ≤ T.σ ∧ T.σ ≤ T.c
  sigma_col : T.kind ≠ .ordinaryRow → T.σ ∈ T.refCols
  tau_row : T.kind ≠ .ordinaryColumn → T.τ ∉ T.lowRefCols ∧ 0 ≤ T.τ ∧ T.τ ≤ T.c
  tau_col : T.kind = .ordinaryColumn → T.τ ∈ T.lowRefRows

/-- Indicator of membership in a finite set of integers. -/
def ind (S : Finset ℤ) (x : ℤ) : ℤ := if x ∈ S then 1 else 0

variable {T}

/-- `eq:reference-differences`, upper side. -/
theorem upper_reference_differences (hA : T.Active) (x : ℤ) :
    ind T.refRows x - ind T.refCols x
      = ind T.capRows x - ind T.capCols x - (if x = T.σ then 1 else 0) := by
  unfold ind capRows capCols
  cases hk : T.kind
  · obtain ⟨h1, -⟩ := hA.sigma_row hk
    by_cases hx : x = T.σ
    · subst hx; simp [h1]
    · simp [Finset.mem_insert, hx]
  · have h1 := hA.sigma_col (by rw [hk]; decide)
    by_cases hx : x = T.σ
    · subst hx; simp [h1]
    · simp [Finset.mem_erase, hx]
  · have h1 := hA.sigma_col (by rw [hk]; decide)
    by_cases hx : x = T.σ
    · subst hx; simp [h1]
    · simp [Finset.mem_erase, hx]

/-- `eq:reference-differences`, lower side. -/
theorem lower_reference_differences (hA : T.Active) (x : ℤ) :
    ind T.lowRefCols x - ind T.lowRefRows x
      = ind T.lowCapCols x - ind T.lowCapRows x - (if x = T.τ then 1 else 0) := by
  unfold ind lowCapCols lowCapRows
  cases hk : T.kind
  · obtain ⟨h1, -⟩ := hA.tau_row (by rw [hk]; decide)
    by_cases hx : x = T.τ
    · subst hx; simp [h1]
    · simp [Finset.mem_insert, hx]
  · have h1 := hA.tau_col hk
    by_cases hx : x = T.τ
    · subst hx; simp [h1]
    · simp [Finset.mem_erase, hx]
  · obtain ⟨h1, -⟩ := hA.tau_row (by rw [hk]; decide)
    by_cases hx : x = T.τ
    · subst hx; simp [h1]
    · simp [Finset.mem_insert, hx]

/-- The height `h_D(u) = #{i ∈ I₀ : i > u} - #{j ∈ C₀ : j > u}` of the core. -/
def hD (u : ℤ) : ℤ :=
  ((T.I₀.filter fun i => u < i).card : ℤ) - (T.C₀.filter fun j => u < j).card

/-- The upper cap height `#{x ∈ U_cap : x > u} - #{x ∈ C₊ : x > u}`. -/
def upperHeight (u : ℤ) : ℤ :=
  ((T.capRows.filter fun i => u < i).card : ℤ) - (T.capCols.filter fun j => u < j).card

/-- The lower cap height `#{x ∈ V_cap : x ≤ u} - #{x ∈ I₋ : x ≤ u}`. -/
def lowerHeight (u : ℤ) : ℤ :=
  ((T.lowCapCols.filter fun j => j ≤ u).card : ℤ) - (T.lowCapRows.filter fun i => i ≤ u).card

theorem card_filter_union_disjoint (A B : Finset ℤ) (h : Disjoint A B) (p : ℤ → Prop)
    [DecidablePred p] :
    ((A ∪ B).filter p).card = (A.filter p).card + (B.filter p).card := by
  rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter h)]

theorem zref_disjoint_I₀ : Disjoint T.I₀ T.Zref := by
  rw [Finset.disjoint_left]; intro x hx hz
  exact (T.zref_vacant x hz).2.2.1 hx

theorem zref_disjoint_C₀ : Disjoint T.C₀ T.Zref := by
  rw [Finset.disjoint_left]; intro x hx hz
  exact (T.zref_vacant x hz).2.2.2 hx

/-- The reference height is the core height: the common units cancel. -/
theorem refHeight_eq (u : ℤ) :
    ((T.refRows.filter fun i => u < i).card : ℤ) - (T.refCols.filter fun j => u < j).card
      = T.hD u := by
  unfold refRows refCols hD
  rw [card_filter_union_disjoint _ _ zref_disjoint_I₀, card_filter_union_disjoint _ _ zref_disjoint_C₀]
  push_cast; ring

theorem zrefL_disjoint_I₀ : Disjoint T.I₀ T.ZrefL := by
  rw [Finset.disjoint_left]; intro x hx hz
  exact (T.zrefL_vacant x hz).2.2.1 hx

theorem zrefL_disjoint_C₀ : Disjoint T.C₀ T.ZrefL := by
  rw [Finset.disjoint_left]; intro x hx hz
  exact (T.zrefL_vacant x hz).2.2.2 hx

/-- The lower reference height is the core height as well: its common units cancel. -/
theorem lowRefHeight_eq (u : ℤ) :
    ((T.lowRefRows.filter fun i => u < i).card : ℤ) - (T.lowRefCols.filter fun j => u < j).card
      = T.hD u := by
  unfold lowRefRows lowRefCols hD
  rw [card_filter_union_disjoint _ _ zrefL_disjoint_I₀,
    card_filter_union_disjoint _ _ zrefL_disjoint_C₀]
  push_cast; ring

theorem card_filter_gt_erase {S : Finset ℤ} {u σ : ℤ} (h : σ ∈ S) :
    (((S.erase σ).filter fun j => u < j).card : ℤ)
      = ((S.filter fun j => u < j).card : ℤ) - (if u < σ then 1 else 0) := by
  by_cases hu : u < σ
  · have e : (S.erase σ).filter (fun j => u < j) = (S.filter fun j => u < j).erase σ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
    have hm : σ ∈ S.filter (fun j => u < j) := by simp [h, hu]
    rw [e, Finset.card_erase_of_mem hm, if_pos hu]
    have : 1 ≤ (S.filter fun j => u < j).card := Finset.card_pos.mpr ⟨σ, hm⟩
    push_cast [this]; ring
  · have e : (S.erase σ).filter (fun j => u < j) = S.filter fun j => u < j := by
      ext x; simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · tauto
      · rintro ⟨hx, hu'⟩; exact ⟨⟨fun e => hu (e ▸ hu'), hx⟩, hu'⟩
    rw [e, if_neg hu]; ring

theorem card_filter_gt_insert {S : Finset ℤ} {u σ : ℤ} (h : σ ∉ S) :
    (((insert σ S).filter fun j => u < j).card : ℤ)
      = ((S.filter fun j => u < j).card : ℤ) + (if u < σ then 1 else 0) := by
  by_cases hu : u < σ
  · rw [Finset.filter_insert, if_pos hu, Finset.card_insert_of_notMem (by simp [h]), if_pos hu]
    push_cast; ring
  · rw [Finset.filter_insert, if_neg hu, if_neg hu]; ring

/-- `eq:cap-height-pole`, upper: `H_upper(u) = 1 + h_D(u) - 1_{u ≥ σ}`. -/
theorem upperHeight_eq (hA : T.Active) (u : ℤ) :
    T.upperHeight u = T.hD u + (if u < T.σ then 1 else 0) := by
  rw [← refHeight_eq u]
  unfold upperHeight
  cases hk : T.kind
  · obtain ⟨h1, -⟩ := hA.sigma_row hk
    have e1 : T.capRows = insert T.σ T.refRows := by unfold capRows; rw [hk]
    have e2 : T.capCols = T.refCols := by unfold capCols; rw [hk]
    rw [e1, e2, card_filter_gt_insert h1]; ring
  · have h1 := hA.sigma_col (by rw [hk]; decide)
    have e1 : T.capRows = T.refRows := by unfold capRows; rw [hk]
    have e2 : T.capCols = T.refCols.erase T.σ := by unfold capCols; rw [hk]
    rw [e1, e2, card_filter_gt_erase h1]; ring
  · have h1 := hA.sigma_col (by rw [hk]; decide)
    have e1 : T.capRows = T.refRows := by unfold capRows; rw [hk]
    have e2 : T.capCols = T.refCols.erase T.σ := by unfold capCols; rw [hk]
    rw [e1, e2, card_filter_gt_erase h1]; ring

theorem card_le_eq (S : Finset ℤ) (u : ℤ) :
    ((S.filter fun j => j ≤ u).card : ℤ) = S.card - (S.filter fun j => u < j).card := by
  have := Finset.card_filter_add_card_filter_not (s := S) (fun j => j ≤ u)
  have e : S.filter (fun j => ¬ j ≤ u) = S.filter fun j => u < j := by
    ext x; simp
  rw [e] at this
  omega

theorem card_refRows : T.refRows.card = T.I₀.card + T.Zref.card := by
  unfold refRows; exact Finset.card_union_of_disjoint zref_disjoint_I₀

theorem card_refCols : T.refCols.card = T.C₀.card + T.Zref.card := by
  unfold refCols; exact Finset.card_union_of_disjoint zref_disjoint_C₀

theorem card_lowRefRows : T.lowRefRows.card = T.I₀.card + T.ZrefL.card := by
  unfold lowRefRows; exact Finset.card_union_of_disjoint zrefL_disjoint_I₀

theorem card_lowRefCols : T.lowRefCols.card = T.C₀.card + T.ZrefL.card := by
  unfold lowRefCols; exact Finset.card_union_of_disjoint zrefL_disjoint_C₀

/-- `eq:cap-height-pole`, lower: `H_lower(u) = 1 + h_D(u) - 1_{u < τ}`. -/
theorem lowerHeight_eq (hA : T.Active) (u : ℤ) :
    T.lowerHeight u = 1 + T.hD u - (if u < T.τ then 1 else 0) := by
  have hcard : (T.lowRefRows.card : ℤ) = T.lowRefCols.card := by
    rw [card_lowRefRows, card_lowRefCols, T.core_card]
  have hh := lowRefHeight_eq (T := T) u
  unfold lowerHeight
  rw [card_le_eq, card_le_eq]
  cases hk : T.kind
  · obtain ⟨h1, -⟩ := hA.tau_row (by rw [hk]; decide)
    have e1 : T.lowCapCols = insert T.τ T.lowRefCols := by unfold lowCapCols; rw [hk]
    have e2 : T.lowCapRows = T.lowRefRows := by unfold lowCapRows; rw [hk]
    rw [e1, e2, card_filter_gt_insert h1, Finset.card_insert_of_notMem h1]
    push_cast
    linarith [hh, hcard]
  · have h1 := hA.tau_col hk
    have e1 : T.lowCapCols = T.lowRefCols := by unfold lowCapCols; rw [hk]
    have e2 : T.lowCapRows = T.lowRefRows.erase T.τ := by unfold lowCapRows; rw [hk]
    rw [e1, e2, card_filter_gt_erase h1, Finset.card_erase_of_mem h1]
    have : 1 ≤ T.lowRefRows.card := Finset.card_pos.mpr ⟨T.τ, h1⟩
    push_cast [this]
    linarith [hh, hcard]
  · obtain ⟨h1, -⟩ := hA.tau_row (by rw [hk]; decide)
    have e1 : T.lowCapCols = insert T.τ T.lowRefCols := by unfold lowCapCols; rw [hk]
    have e2 : T.lowCapRows = T.lowRefRows := by unfold lowCapRows; rw [hk]
    rw [e1, e2, card_filter_gt_insert h1, Finset.card_insert_of_notMem h1]
    push_cast
    linarith [hh, hcard]

/-- `eq:cap-height-positive`, upper: connectedness of the upper cap gives `h_D ≥ 1` on `[σ, c)`. -/
theorem hD_pos_upper (hA : T.Active)
    (hconn : ∀ u, 0 ≤ u → u < T.c → 1 ≤ T.upperHeight u) {u : ℤ}
    (h0 : 0 ≤ u) (hσ : T.σ ≤ u) (hc : u < T.c) : 1 ≤ T.hD u := by
  have := hconn u h0 hc
  rw [upperHeight_eq hA, if_neg (not_lt.mpr hσ)] at this
  linarith

/-- `eq:cap-height-positive`, lower: connectedness of the lower cap gives `h_D ≥ 1` on `[0, τ)`. -/
theorem hD_pos_lower (hA : T.Active)
    (hconn : ∀ u, 0 ≤ u → u < T.c → 1 ≤ T.lowerHeight u) {u : ℤ}
    (h0 : 0 ≤ u) (hτ : u < T.τ) (hc : u < T.c) : 1 ≤ T.hD u := by
  have := hconn u h0 hc
  rw [lowerHeight_eq hA, if_pos hτ] at this
  linarith

/-- The highest positive core component, when `σ < c`: support `[b, c)` with `b ≤ σ`. -/
theorem upper_component {σ c : ℤ} (hD : ℤ → ℤ) (h0 : 0 ≤ σ) (hσc : σ < c)
    (hpos : ∀ u, σ ≤ u → u < c → 1 ≤ hD u) :
    ∃ b, 0 ≤ b ∧ b ≤ σ ∧ (∀ u, b ≤ u → u < c → 1 ≤ hD u) ∧ (b = 0 ∨ ¬ 1 ≤ hD (b - 1)) := by
  classical
  let S := (Finset.Icc 0 σ).filter fun b => ∀ u, b ≤ u → u < c → 1 ≤ hD u
  have hne : S.Nonempty :=
    ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h0, le_rfl⟩, hpos⟩⟩
  have hb := Finset.min'_mem S hne
  set b := S.min' hne
  simp only [S, Finset.mem_filter, Finset.mem_Icc] at hb
  refine ⟨b, hb.1.1, hb.1.2, hb.2, ?_⟩
  by_cases hb0 : b = 0
  · exact Or.inl hb0
  · right
    intro hcon
    have : b - 1 ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by omega, by omega⟩, fun u hu hu2 => ?_⟩
      by_cases e : u = b - 1
      · exact e ▸ hcon
      · exact hb.2 u (by omega) hu2
    have := Finset.min'_le S _ this
    omega

/-- The lowest positive core component, when `τ > 0`: support `[0, d)` with `τ ≤ d`. -/
theorem lower_component {τ c : ℤ} (hD : ℤ → ℤ) (hτc : τ ≤ c)
    (hpos : ∀ u, 0 ≤ u → u < τ → 1 ≤ hD u) :
    ∃ d, τ ≤ d ∧ d ≤ c ∧ (∀ u, 0 ≤ u → u < d → 1 ≤ hD u) ∧ (d = c ∨ ¬ 1 ≤ hD d) := by
  classical
  let S := (Finset.Icc τ c).filter fun d => ∀ u, 0 ≤ u → u < d → 1 ≤ hD u
  have hne : S.Nonempty :=
    ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hτc⟩, hpos⟩⟩
  have hb := Finset.max'_mem S hne
  set d := S.max' hne
  simp only [S, Finset.mem_filter, Finset.mem_Icc] at hb
  refine ⟨d, hb.1.1, hb.1.2, hb.2, ?_⟩
  by_cases hdc : d = c
  · exact Or.inl hdc
  · right
    intro hcon
    have : d + 1 ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by omega, by omega⟩, fun u hu hu2 => ?_⟩
      by_cases e : u = d
      · exact e ▸ hcon
      · exact hb.2 u hu (by omega)
    have := Finset.le_max' S _ this
    omega

end CapTemplate

end SkewRibbonPeriod.Response
