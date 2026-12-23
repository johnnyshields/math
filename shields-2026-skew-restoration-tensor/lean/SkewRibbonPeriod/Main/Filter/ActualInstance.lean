-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/Filter/ActualInstance.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/Filter/ActualInstance.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/Filter/ActualInstance.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.Filter.ActualSetup
import SkewRibbonPeriod.Response.CapModel

/-!
# The extreme components of the actual cap template

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Endpoint poles and outward boundary
defects" (`sec:poles`, "Actual masks and cap-height placement": `eq:cap-height-pole`,
`eq:cap-height-positive`; and the highest and lowest positive components of the common weak
core).

For a `CapTemplate` with active indices, the core heights `h_D(u) = #{I₀ > u} - #{C₀ > u}` are
nonnegative (`hD_nonneg`), so the weak core is feasible (`feas_core`), and its order-preserving
bijection `sortedEquiv` gives the core setup `coreSetup` with any unit set `Z` disjoint from the
core.  The cap heights give `h_D ≥ 1` on `[σ, c)` and on `[0, τ)`, which places the highest
component `[b, c)` with `b ≤ σ` (when `σ < c`) and the lowest component `[0, d)` with `τ ≤ d`
(when `0 < τ`) as `TopData` of the core setup (`upper_topData`) and of its reflection
(`lower_topData`).

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open Finset SkewRibbonPeriod.Contacts

namespace CapTemplate

variable (T : CapTemplate)

/-- The upper half of `Active`: the hypotheses on `σ` alone. -/
structure ActiveUp : Prop where
  sigma_row : T.kind = .ordinaryRow → T.σ ∉ T.refRows ∧ 0 ≤ T.σ ∧ T.σ ≤ T.c
  sigma_col : T.kind ≠ .ordinaryRow → T.σ ∈ T.refCols

/-- `eq:cap-height-pole`, upper, from the upper hypotheses alone. -/
theorem upperHeight_eq_up (hA : T.ActiveUp) (u : ℤ) :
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

/-- `eq:cap-height-positive`, upper, from the upper hypotheses alone. -/
theorem hD_pos_upper_up (hA : T.ActiveUp)
    (hconn : ∀ u, 0 ≤ u → u < T.c → 1 ≤ T.upperHeight u) {u : ℤ}
    (h0 : 0 ≤ u) (hσ : T.σ ≤ u) (hc : u < T.c) : 1 ≤ T.hD u := by
  have := hconn u h0 hc
  rw [T.upperHeight_eq_up hA, if_neg (not_lt.mpr hσ)] at this
  linarith

theorem hD_zero_of_lt {u : ℤ} (hu : u < 0) : T.hD u = 0 := by
  unfold hD
  have h1 : T.I₀.filter (fun i => u < i) = T.I₀ :=
    Finset.filter_true_of_mem fun i hi => by have := (T.core_range i (Finset.mem_union_left _ hi)).1; omega
  have h2 : T.C₀.filter (fun i => u < i) = T.C₀ :=
    Finset.filter_true_of_mem fun i hi => by have := (T.core_range i (Finset.mem_union_right _ hi)).1; omega
  rw [h1, h2, T.core_card]; ring

theorem hD_zero_of_ge {u : ℤ} (hu : T.c ≤ u) : T.hD u = 0 := by
  unfold hD
  have h1 : T.I₀.filter (fun i => u < i) = ∅ :=
    Finset.filter_false_of_mem fun i hi => by have := (T.core_range i (Finset.mem_union_left _ hi)).2; omega
  have h2 : T.C₀.filter (fun i => u < i) = ∅ :=
    Finset.filter_false_of_mem fun i hi => by have := (T.core_range i (Finset.mem_union_right _ hi)).2; omega
  rw [h1, h2]; simp

theorem card_filter_pred_gt (S : Finset ℤ) (x : ℤ) :
    ((S.filter (fun y => x - 1 < y)).card : ℤ) =
      (S.filter (fun y => x < y)).card + (if x ∈ S then 1 else 0) := by
  by_cases hx : x ∈ S
  · have e : S.filter (fun y => x - 1 < y) = insert x (S.filter (fun y => x < y)) := by
      ext y; simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases hyx : y = x
        · exact Or.inl hyx
        · exact Or.inr ⟨h1, by omega⟩
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨hx, by omega⟩
        · exact ⟨h1, by omega⟩
    rw [e, Finset.card_insert_of_notMem (by simp), if_pos hx]; push_cast; ring
  · have e : S.filter (fun y => x - 1 < y) = S.filter (fun y => x < y) :=
      Finset.filter_congr fun y hy => by
        have : y ≠ x := fun h => hx (h ▸ hy)
        omega
    rw [e, if_neg hx]; ring

/-- The one-step change of the core height. -/
theorem hD_step (x : ℤ) :
    T.hD (x - 1) = T.hD x + (if x ∈ T.I₀ then 1 else 0) - (if x ∈ T.C₀ then 1 else 0) := by
  unfold hD
  rw [card_filter_pred_gt, card_filter_pred_gt]; ring

/-- The core heights are nonnegative: on `[0, c)` the upper cap height is at least one and equals
`1 + h_D - 1_{u < σ}`. -/
theorem hD_nonneg (hA : T.ActiveUp) (hU : ∀ u, 0 ≤ u → u < T.c → 1 ≤ T.upperHeight u) (u : ℤ) :
    0 ≤ T.hD u := by
  by_cases h0 : u < 0
  · rw [T.hD_zero_of_lt h0]
  by_cases h1 : T.c ≤ u
  · rw [T.hD_zero_of_ge h1]
  have := hU u (by omega) (by omega)
  rw [T.upperHeight_eq_up hA] at this
  split_ifs at this <;> omega

theorem card_ge_eq (S : Finset ℤ) (x : ℤ) :
    (S.filter (fun y => x ≤ y)).card = (S.filter (fun y => x - 1 < y)).card := by
  congr 1
  exact Finset.filter_congr fun y _ => by omega

/-- The weak core is feasible. -/
theorem feas_core (hA : T.ActiveUp) (hU : ∀ u, 0 ≤ u → u < T.c → 1 ≤ T.upperHeight u) :
    Feas T.I₀ T.C₀ := by
  refine ⟨T.core_card.symm, fun x => ?_⟩
  have := T.hD_nonneg hA hU (x - 1)
  unfold hD at this
  rw [card_ge_eq, card_ge_eq]
  omega

theorem sigma_nonneg (hA : T.ActiveUp) : 0 ≤ T.σ := by
  cases hk : T.kind
  · exact (hA.sigma_row hk).2.1
  all_goals
    have h := hA.sigma_col (by rw [hk]; decide)
    rcases Finset.mem_union.mp h with h | h
    · exact (T.core_range T.σ (Finset.mem_union_right _ h)).1
    · exact (T.zref_vacant T.σ h).1

/-- The top row `c`, in the cap rows with every cap column below it and `σ < c`, is a core row. -/
theorem top_mem_core (hcap : T.c ∈ T.capRows) (hcols : ∀ y ∈ T.capCols, y < T.c)
    (hσc : T.σ < T.c) : T.c ∈ T.I₀ := by
  have hnz : T.c ∉ T.Zref := by
    intro hz
    have hmem : T.c ∈ T.refCols := Finset.mem_union_right _ hz
    have : T.c ∈ T.capCols := by
      unfold capCols
      cases hk : T.kind
      · simpa using hmem
      all_goals simpa [hk, Finset.mem_erase, show T.c ≠ T.σ from by omega] using hmem
    exact absurd (hcols _ this) (lt_irrefl _)
  unfold capRows at hcap
  cases hk : T.kind
  all_goals
    rw [hk] at hcap
    simp only [Finset.mem_insert, refRows, Finset.mem_union] at hcap
  · rcases hcap with h | h | h
    · omega
    · exact h
    · exact absurd h hnz
  all_goals
    rcases hcap with h | h
    · exact h
    · exact absurd h hnz

/-- The upper half of `Active`. -/
theorem Active.up {T : CapTemplate} (hA : T.Active) : T.ActiveUp :=
  ⟨hA.sigma_row, hA.sigma_col⟩

end CapTemplate

/-- The core setup of a template with a unit set `Z` disjoint from the core: the weak core `(I₀, C₀)`
joined by the order-preserving bijection. -/
noncomputable def coreSetup (T : CapTemplate) (Z : Finset ℤ) (hIZ : Disjoint T.I₀ Z)
    (hCZ : Disjoint T.C₀ Z) : ProjSetup where
  I₀ := T.I₀
  C₀ := T.C₀
  Z := Z
  hIZ := hIZ
  hCZ := hCZ
  hIC := T.core_disjoint
  e := sortedEquiv T.I₀ T.C₀ T.core_card

theorem coreSetup_e_mono (T : CapTemplate) (Z : Finset ℤ) (hIZ : Disjoint T.I₀ Z)
    (hCZ : Disjoint T.C₀ Z) : ∀ k k' : (coreSetup T Z hIZ hCZ).I₀, (k : ℤ) < k' →
    ((coreSetup T Z hIZ hCZ).e k : ℤ) < (coreSetup T Z hIZ hCZ).e k' :=
  fun k k' h => sortedEquiv_mono T.I₀ T.C₀ T.core_card k k' h

theorem coreSetup_e_le (T : CapTemplate) (hF : Feas T.I₀ T.C₀) (Z : Finset ℤ)
    (hIZ : Disjoint T.I₀ Z) (hCZ : Disjoint T.C₀ Z) :
    ∀ k : (coreSetup T Z hIZ hCZ).I₀, ((coreSetup T Z hIZ hCZ).e k : ℤ) ≤ k :=
  fun k => sortedEquiv_le T.I₀ T.C₀ T.core_card hF k

/-- **The highest component of the actual core.**  When `σ < c`, with the cap heights positive,
the highest positive component `[b, c)` of the core, `b ≤ σ`, is a `TopData` of the core setup
with any units below `c`. -/
theorem upper_topData (T : CapTemplate) (hA : T.ActiveUp)
    (hU : ∀ u, 0 ≤ u → u < T.c → 1 ≤ T.upperHeight u) (hcap : T.c ∈ T.capRows)
    (hcols : ∀ y ∈ T.capCols, y < T.c) (hσc : T.σ < T.c) (Z : Finset ℤ)
    (hIZ : Disjoint T.I₀ Z) (hCZ : Disjoint T.C₀ Z) (hZc : ∀ z ∈ Z, z < T.c) :
    ∃ (b : ℤ) (ibot : (coreSetup T Z hIZ hCZ).I₀) (m : ℕ) (c : (coreSetup T Z hIZ hCZ).I₀)
      (D : TopData (coreSetup T Z hIZ hCZ) (Fin m)
        (lowerField ((c : ℤ) - (coreSetup T Z hIZ hCZ).e ibot))),
      (c : ℤ) = T.c ∧ 0 ≤ b ∧ b ≤ T.σ ∧ D.c = c ∧ D.ibot = ibot ∧ D.b = b ∧
        0 < (c : ℤ) - (coreSetup T Z hIZ hCZ).e ibot ∧ TopGeom D := by
  have hF := T.feas_core hA hU
  have hcI : T.c ∈ T.I₀ := T.top_mem_core hcap hcols hσc
  obtain ⟨b, hb0, hbσ, hpos, hb⟩ := CapTemplate.upper_component T.hD (T.sigma_nonneg hA) hσc
    (fun u h1 h2 => T.hD_pos_upper_up hA hU (by have := T.sigma_nonneg hA; omega) h1 h2)
  have hD0 := T.hD_nonneg hA hU
  let c : (coreSetup T Z hIZ hCZ).I₀ := ⟨T.c, hcI⟩
  have hIc : ∀ i ∈ (coreSetup T Z hIZ hCZ).I₀, i ≤ (c : ℤ) := fun i hi =>
    (T.core_range i (Finset.mem_union_left _ hi)).2
  have hZ' : ∀ z ∈ (coreSetup T Z hIZ hCZ).Z, z < (c : ℤ) := hZc
  have hbc : b ≤ (c : ℤ) := by change b ≤ T.c; omega
  have hh : ∀ x, b < x → x ≤ (c : ℤ) →
      ((coreSetup T Z hIZ hCZ).C₀.filter (fun y => x ≤ y)).card + 1 ≤
        ((coreSetup T Z hIZ hCZ).I₀.filter (fun y => x ≤ y)).card := by
    intro x h1 h2
    have := hpos (x - 1) (by omega) (by change x ≤ T.c at h2; omega)
    unfold CapTemplate.hD at this
    change (T.C₀.filter (fun y => x ≤ y)).card + 1 ≤ (T.I₀.filter (fun y => x ≤ y)).card
    rw [CapTemplate.card_ge_eq, CapTemplate.card_ge_eq]
    omega
  have hb' : ((coreSetup T Z hIZ hCZ).C₀.filter (fun y => b ≤ y)).card =
      ((coreSetup T Z hIZ hCZ).I₀.filter (fun y => b ≤ y)).card := by
    have h0 : T.hD (b - 1) = 0 := by
      rcases hb with rfl | hb
      · exact T.hD_zero_of_lt (by omega)
      · have := hD0 (b - 1); omega
    unfold CapTemplate.hD at h0
    change (T.C₀.filter (fun y => b ≤ y)).card = (T.I₀.filter (fun y => b ≤ y)).card
    rw [CapTemplate.card_ge_eq, CapTemplate.card_ge_eq]
    omega
  have hbC : b ∈ (coreSetup T Z hIZ hCZ).C₀ := by
    have hst := T.hD_step b
    have h0 : T.hD (b - 1) = 0 := by
      rcases hb with rfl | hb
      · exact T.hD_zero_of_lt (by omega)
      · have := hD0 (b - 1); omega
    have h1 := hpos b le_rfl (by omega)
    change b ∈ T.C₀
    by_contra hn
    rw [if_neg hn] at hst
    split_ifs at hst <;> omega
  obtain ⟨ibot, m, D, h1, h2, h3, h4, h5⟩ := topData_of_component (coreSetup T Z hIZ hCZ)
    (coreSetup_e_mono T Z hIZ hCZ) (coreSetup_e_le T hF Z hIZ hCZ) c hIc hZ' b hbc hh hb' hbC
  exact ⟨b, ibot, m, c, D, rfl, hb0, hbσ, h1, h2, h3, h4, h5⟩

/-- **The lowest component of the actual core.**  When `0 < τ`, with the lower cap heights positive,
the lowest positive component `[0, d)`, `τ ≤ d`, is the highest component of the reflected core
setup, with bottom column `0`. -/
theorem lower_topData (T : CapTemplate) (hA : T.Active)
    (hU : ∀ u, 0 ≤ u → u < T.c → 1 ≤ T.upperHeight u)
    (hL : ∀ u, 0 ≤ u → u < T.c → 1 ≤ T.lowerHeight u) (hτ : 0 < T.τ) (hτc : T.τ ≤ T.c)
    (Z : Finset ℤ) (hIZ : Disjoint T.I₀ Z) (hCZ : Disjoint T.C₀ Z)
    (hZpos : ∀ z ∈ Z, 0 < z) :
    ∃ d : ℤ, T.τ ≤ d ∧ d ≤ T.c ∧
      ∃ (ibot : ((coreSetup T Z hIZ hCZ).reflect T.c).I₀) (m : ℕ)
        (c : ((coreSetup T Z hIZ hCZ).reflect T.c).I₀)
        (D : TopData ((coreSetup T Z hIZ hCZ).reflect T.c) (Fin m)
          (lowerField ((c : ℤ) - ((coreSetup T Z hIZ hCZ).reflect T.c).e ibot))),
        D.c = c ∧ D.ibot = ibot ∧ D.b = T.c - d ∧ (c : ℤ) = T.c ∧
          0 < (c : ℤ) - ((coreSetup T Z hIZ hCZ).reflect T.c).e ibot ∧ TopGeom D := by
  have hF := T.feas_core hA.up hU
  have hD0 := T.hD_nonneg hA.up hU
  have hτ0 : 1 ≤ T.hD 0 := T.hD_pos_lower hA hL le_rfl hτ (by omega)
  obtain ⟨d, hτd, hdc, hpos, hd⟩ := CapTemplate.lower_component T.hD hτc
    (fun u h1 h2 => T.hD_pos_lower hA hL h1 h2 (by omega))
  -- `0` is a core column
  have hc0C : (0 : ℤ) ∈ T.C₀ := by
    by_contra hn
    have h2 : T.C₀.filter (fun i => (0 : ℤ) < i) = T.C₀ :=
      Finset.filter_true_of_mem fun i hi => by
        have := (T.core_range i (Finset.mem_union_right _ hi)).1
        have : i ≠ 0 := fun e => hn (e ▸ hi)
        omega
    have h1 := Finset.card_filter_le T.I₀ (fun i => (0 : ℤ) < i)
    unfold CapTemplate.hD at hτ0
    rw [h2] at hτ0
    have := T.core_card
    omega
  have hcmin : ∀ j ∈ T.C₀, (0 : ℤ) ≤ j := fun j hj => (T.core_range j (Finset.mem_union_right _ hj)).1
  have hZ' : ∀ z ∈ (coreSetup T Z hIZ hCZ).Z, (0 : ℤ) < z := hZpos
  have hhh : ∀ w, 0 ≤ w → w < d →
      ((coreSetup T Z hIZ hCZ).I₀.filter (fun y => y ≤ w)).card + 1 ≤
        ((coreSetup T Z hIZ hCZ).C₀.filter (fun y => y ≤ w)).card := by
    intro w h1 h2
    have := hpos w h1 h2
    unfold CapTemplate.hD at this
    have hcI := Finset.card_filter_add_card_filter_not (s := T.I₀) (fun j => j ≤ w)
    have hcC := Finset.card_filter_add_card_filter_not (s := T.C₀) (fun j => j ≤ w)
    have e1 : T.I₀.filter (fun j => ¬ j ≤ w) = T.I₀.filter fun j => w < j :=
      Finset.filter_congr fun y _ => by omega
    have e2 : T.C₀.filter (fun j => ¬ j ≤ w) = T.C₀.filter fun j => w < j :=
      Finset.filter_congr fun y _ => by omega
    rw [e1] at hcI; rw [e2] at hcC
    change (T.I₀.filter (fun y => y ≤ w)).card + 1 ≤ (T.C₀.filter (fun y => y ≤ w)).card
    have := T.core_card
    omega
  have hbb : ((coreSetup T Z hIZ hCZ).I₀.filter (fun y => y ≤ d)).card =
      ((coreSetup T Z hIZ hCZ).C₀.filter (fun y => y ≤ d)).card := by
    have h0 : T.hD d = 0 := by
      rcases hd with rfl | hd
      · exact T.hD_zero_of_ge le_rfl
      · have := hD0 d; omega
    unfold CapTemplate.hD at h0
    have hcI := Finset.card_filter_add_card_filter_not (s := T.I₀) (fun j => j ≤ d)
    have hcC := Finset.card_filter_add_card_filter_not (s := T.C₀) (fun j => j ≤ d)
    have e1 : T.I₀.filter (fun j => ¬ j ≤ d) = T.I₀.filter fun j => d < j :=
      Finset.filter_congr fun y _ => by omega
    have e2 : T.C₀.filter (fun j => ¬ j ≤ d) = T.C₀.filter fun j => d < j :=
      Finset.filter_congr fun y _ => by omega
    rw [e1] at hcI; rw [e2] at hcC
    change (T.I₀.filter (fun y => y ≤ d)).card = (T.C₀.filter (fun y => y ≤ d)).card
    have := T.core_card
    omega
  have hdI : d ∈ (coreSetup T Z hIZ hCZ).I₀ := by
    have hst := T.hD_step d
    have h0 : T.hD d = 0 := by
      rcases hd with rfl | hd
      · exact T.hD_zero_of_ge le_rfl
      · have := hD0 d; omega
    have h1 := hpos (d - 1) (by omega) (by omega)
    change d ∈ T.I₀
    by_contra hn
    rw [if_neg hn] at hst
    split_ifs at hst <;> omega
  obtain ⟨ibot, m, c, D, h1, h2, h3, h4, h5, h6⟩ := reflect_component (coreSetup T Z hIZ hCZ)
    (coreSetup_e_mono T Z hIZ hCZ) (coreSetup_e_le T hF Z hIZ hCZ) T.c 0 d hc0C hcmin hZ'
    (by omega) hdI hhh hbb
  exact ⟨d, hτd, hdc, ibot, m, c, D, h1, h2, h3, by rw [h4]; ring, h5, h6⟩

end SkewRibbonPeriod.Response
