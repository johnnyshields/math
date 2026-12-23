-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Poles/CapLedger.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Poles/CapLedger.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Poles/CapLedger.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Response.CapModel

/-!
# The active terms of the cap ledger

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Whole-determinant noncancellation"
(`sec:whole-sign`, the active-position ledger after `tab:cap-signs`, and the relative signs of the
nonactive cap records in `tab:cap-signs`).

A shift moves a source label from one list to another: it is *absent* when the source label is not
there, a *duplicate* when the target label is already present, and *live* otherwise
(`shiftStatus`).  At the active indices the four shifts are

* upper row `𝓡_{N-c+σ}`: from the cap row `σ ∈ U_cap` to the return row `σ ∈ I_R`;
* upper column `𝓒_{a+σ}`: from the return column `σ ∈ C_R` to the cap column `σ ∈ C₊`;
* lower row `𝓡_{q+τ}`: from the return row `τ ∈ I_L` to the cap row `τ ∈ I₋`;
* lower column `𝓒_τ`: from the cap column `τ ∈ V_cap` to the return column `τ ∈ C_L`,

with the return lists `I_R = I₀ ∪ Z_R`, `C_R = C₀ ∪ Z_R` and `I_L = I₀ ∪ Z_L`, `C_L = C₀ ∪ Z_L`
over return unit sets of vacancies.  The cap pairs come from `eq:reference-differences`
(`upper_reference_differences`).

* `upper_ledger`, `lower_ledger`: the rows of the active ledger, in the paper's Boolean
  convention (`upperBool`, `lowerBool`): at `e_R = 0` the upper column term is not live, at
  `e_R = 1` the upper row term is not live; at `e_L = 0` the lower row term is not live, at
  `e_L = 1` the lower column term is not live.
* `ledger_states`: hence in the ordinary state `00` the live active terms are the upper row and the
  lower column, of weight `σ - σ = 0` and `τ - τ = 0`; in the mixed state `10` no active row term is
  live; in the mixed state `01` no active column term is live.
* `missing_upper_sign`, `missing_lower_sign`: the nonactive rows of `tab:cap-signs` for missing cap
  units: with the heights of the table the relative sign is `(-1)^{1_{v > σ}}` (resp.
  `(-1)^{1_{v < τ}}`), and its product with the ordinary coefficient `v - σ` (resp. `τ - v`) is
  negative on either side of the active index.

**Differs from the paper's route.**  The Boolean value is the paper's "exact meaning" of the limits
of `lem:boolean`: at a vacancy anchor `e = 1_{σ ∈ Z}`, at a core anchor `e = 0` exactly when the cap
holds both labels.  The identification of the source shift labels with the cap and return labels
(`x = N - c + σ`, `x - q = a + σ`, …) is the embedding of the caps into the source in
`sec:geometry`, an input here.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

/-- The status of a shift from a source label to a target label. -/
inductive ShiftStatus
  | absent
  | duplicate
  | live
  deriving DecidableEq

/-- A shift is absent without its source label, a duplicate onto a present target, live
otherwise. -/
def shiftStatus (src tgt : Prop) [Decidable src] [Decidable tgt] : ShiftStatus :=
  if ¬ src then .absent else if tgt then .duplicate else .live

namespace CapTemplate

variable {T : CapTemplate}

/-- The active index `σ` is not a core row. -/
theorem sigma_not_I₀ (hA : T.Active) : T.σ ∉ T.I₀ := by
  cases hk : T.kind
  · exact fun h => (hA.sigma_row hk).1 (Finset.mem_union_left _ h)
  all_goals
    have h1 := hA.sigma_col (by rw [hk]; decide)
    intro h
    rcases Finset.mem_union.mp h1 with h1 | h1
    · exact Finset.disjoint_left.mp T.core_disjoint h h1
    · exact (T.zref_vacant _ h1).2.2.1 h

/-- The active index `τ` is not a core column. -/
theorem tau_not_C₀ (hA : T.Active) : T.τ ∉ T.C₀ := by
  cases hk : T.kind
  case ordinaryColumn =>
    have h1 := hA.tau_col hk
    intro h
    rcases Finset.mem_union.mp h1 with h1 | h1
    · exact Finset.disjoint_left.mp T.core_disjoint h1 h
    · exact (T.zrefL_vacant _ h1).2.2.2 h
  all_goals exact fun h => (hA.tau_row (by rw [hk]; decide)).1 (Finset.mem_union_left _ h)

theorem ind_eq_one {S : Finset ℤ} {x : ℤ} : ind S x = 1 ↔ x ∈ S := by
  unfold ind; split_ifs with h <;> simp [h]

theorem ind_eq_zero {S : Finset ℤ} {x : ℤ} : ind S x = 0 ↔ x ∉ S := by
  unfold ind; split_ifs with h <;> simp [h]

/-- **Upper cap pair.**  At a vacancy anchor the cap holds the row `σ` and not the column; at a
core-column anchor it holds both or neither. -/
theorem upper_cap_pair (hA : T.Active) :
    (T.σ ∉ T.C₀ → T.σ ∈ T.capRows ∧ T.σ ∉ T.capCols) ∧
      (T.σ ∈ T.C₀ → (T.σ ∈ T.capRows ↔ T.σ ∈ T.capCols)) := by
  have h := upper_reference_differences hA T.σ
  simp only [ite_true] at h
  have hI := sigma_not_I₀ hA
  have hb : ∀ S : Finset ℤ, ind S T.σ = 0 ∨ ind S T.σ = 1 := fun S => by
    unfold ind; split_ifs <;> simp
  constructor
  · intro hC
    have e : ind T.refRows T.σ = ind T.refCols T.σ := by
      unfold ind refRows refCols
      simp only [Finset.mem_union, hI, hC, false_or]
    rw [e, sub_self] at h
    rcases hb T.capRows with h1 | h1 <;> rcases hb T.capCols with h2 | h2 <;>
      rw [h1, h2] at h <;> norm_num at h
    exact ⟨ind_eq_one.mp h1, ind_eq_zero.mp h2⟩
  · intro hC
    have e1 : ind T.refRows T.σ = 0 := by
      rw [ind_eq_zero]; unfold refRows
      simp only [Finset.mem_union, hI, false_or]
      exact fun h => (T.zref_vacant _ h).2.2.2 hC
    have e2 : ind T.refCols T.σ = 1 := by
      rw [ind_eq_one]; unfold refCols; exact Finset.mem_union_left _ hC
    rw [e1, e2] at h
    rcases hb T.capRows with h1 | h1 <;> rcases hb T.capCols with h2 | h2 <;>
      rw [h1, h2] at h <;> norm_num at h
    · exact ⟨fun h => absurd (ind_eq_one.mpr h) (by rw [h1]; norm_num),
        fun h => absurd (ind_eq_one.mpr h) (by rw [h2]; norm_num)⟩
    · exact ⟨fun _ => ind_eq_one.mp h2, fun _ => ind_eq_one.mp h1⟩

/-- **Lower cap pair.**  At a vacancy anchor the cap holds the column `τ` and not the row; at a
core-row anchor it holds both or neither. -/
theorem lower_cap_pair (hA : T.Active) :
    (T.τ ∉ T.I₀ → T.τ ∈ T.lowCapCols ∧ T.τ ∉ T.lowCapRows) ∧
      (T.τ ∈ T.I₀ → (T.τ ∈ T.lowCapRows ↔ T.τ ∈ T.lowCapCols)) := by
  have h := lower_reference_differences hA T.τ
  simp only [ite_true] at h
  have hC := tau_not_C₀ hA
  have hb : ∀ S : Finset ℤ, ind S T.τ = 0 ∨ ind S T.τ = 1 := fun S => by
    unfold ind; split_ifs <;> simp
  constructor
  · intro hI
    have e : ind T.lowRefCols T.τ = ind T.lowRefRows T.τ := by
      unfold ind lowRefRows lowRefCols
      simp only [Finset.mem_union, hI, hC, false_or]
    rw [e, sub_self] at h
    rcases hb T.lowCapCols with h1 | h1 <;> rcases hb T.lowCapRows with h2 | h2 <;>
      rw [h1, h2] at h <;> norm_num at h
    exact ⟨ind_eq_one.mp h1, ind_eq_zero.mp h2⟩
  · intro hI
    have e1 : ind T.lowRefCols T.τ = 0 := by
      rw [ind_eq_zero]; unfold lowRefCols
      simp only [Finset.mem_union, hC, false_or]
      exact fun h => (T.zrefL_vacant _ h).2.2.1 hI
    have e2 : ind T.lowRefRows T.τ = 1 := by
      rw [ind_eq_one]; unfold lowRefRows; exact Finset.mem_union_left _ hI
    rw [e1, e2] at h
    rcases hb T.lowCapCols with h1 | h1 <;> rcases hb T.lowCapRows with h2 | h2 <;>
      rw [h1, h2] at h <;> norm_num at h
    · exact ⟨fun h => absurd (ind_eq_one.mpr h) (by rw [h2]; norm_num),
        fun h => absurd (ind_eq_one.mpr h) (by rw [h1]; norm_num)⟩
    · exact ⟨fun _ => ind_eq_one.mp h1, fun _ => ind_eq_one.mp h2⟩

open Classical in
/-- The upper Boolean value in the paper's convention: `1_{σ ∈ Z_R}` at a vacancy anchor, and `0`
exactly when the cap holds both labels at a core-column anchor. -/
noncomputable def upperBool (T : CapTemplate) (ZR : Finset ℤ) : ℕ :=
  if T.σ ∈ T.C₀ then (if T.σ ∈ T.capRows then 0 else 1) else (if T.σ ∈ ZR then 1 else 0)

open Classical in
/-- The lower Boolean value: `1_{τ ∈ Z_L}` at a vacancy anchor, and `0` exactly when the cap holds
both labels at a core-row anchor. -/
noncomputable def lowerBool (T : CapTemplate) (ZL : Finset ℤ) : ℕ :=
  if T.τ ∈ T.I₀ then (if T.τ ∈ T.lowCapRows then 0 else 1) else (if T.τ ∈ ZL then 1 else 0)

open Classical in
/-- The upper active row term `𝓡_{N-c+σ}`: from the cap row to the return row. -/
noncomputable def upperRow (T : CapTemplate) (ZR : Finset ℤ) : ShiftStatus :=
  shiftStatus (T.σ ∈ T.capRows) (T.σ ∈ T.I₀ ∪ ZR)

open Classical in
/-- The upper active column term `𝓒_{a+σ}`: from the return column to the cap column. -/
noncomputable def upperCol (T : CapTemplate) (ZR : Finset ℤ) : ShiftStatus :=
  shiftStatus (T.σ ∈ T.C₀ ∪ ZR) (T.σ ∈ T.capCols)

open Classical in
/-- The lower active row term `𝓡_{q+τ}`: from the return row to the cap row. -/
noncomputable def lowerRow (T : CapTemplate) (ZL : Finset ℤ) : ShiftStatus :=
  shiftStatus (T.τ ∈ T.I₀ ∪ ZL) (T.τ ∈ T.lowCapRows)

open Classical in
/-- The lower active column term `𝓒_τ`: from the cap column to the return column. -/
noncomputable def lowerCol (T : CapTemplate) (ZL : Finset ℤ) : ShiftStatus :=
  shiftStatus (T.τ ∈ T.lowCapCols) (T.τ ∈ T.C₀ ∪ ZL)

/-- **The upper rows of the active ledger.**  For a return unit set of vacancies, at `e_R = 0` the
upper column term is not live and at `e_R = 1` the upper row term is not live. -/
theorem upper_ledger (hA : T.Active) {ZR : Finset ℤ}
    (hZ : ∀ z ∈ ZR, z ∉ T.I₀ ∧ z ∉ T.C₀) :
    (upperBool T ZR = 0 → upperCol T ZR ≠ .live) ∧
      (upperBool T ZR = 1 → upperRow T ZR ≠ .live) := by
  obtain ⟨hvac, hcore⟩ := upper_cap_pair hA
  have hI := sigma_not_I₀ hA
  unfold upperBool upperCol upperRow shiftStatus
  by_cases hC : T.σ ∈ T.C₀
  · have hσZ : T.σ ∉ ZR := fun h => (hZ _ h).2 hC
    have hiff := hcore hC
    by_cases hr : T.σ ∈ T.capRows
    · have hc : T.σ ∈ T.capCols := hiff.mp hr
      simp [hC, hr, hc]
    · have hc : T.σ ∉ T.capCols := fun h => hr (hiff.mpr h)
      simp [hC, hr, hc, hσZ]
  · obtain ⟨hr, hc⟩ := hvac hC
    by_cases hz : T.σ ∈ ZR
    · simp [hC, hz, hr]
    · simp [hC, hz, hI]

/-- **The lower rows of the active ledger.**  For a return unit set of vacancies, at `e_L = 0` the
lower row term is not live and at `e_L = 1` the lower column term is not live. -/
theorem lower_ledger (hA : T.Active) {ZL : Finset ℤ}
    (hZ : ∀ z ∈ ZL, z ∉ T.I₀ ∧ z ∉ T.C₀) :
    (lowerBool T ZL = 0 → lowerRow T ZL ≠ .live) ∧
      (lowerBool T ZL = 1 → lowerCol T ZL ≠ .live) := by
  obtain ⟨hvac, hcore⟩ := lower_cap_pair hA
  have hC := tau_not_C₀ hA
  unfold lowerBool lowerCol lowerRow shiftStatus
  by_cases hI : T.τ ∈ T.I₀
  · have hτZ : T.τ ∉ ZL := fun h => (hZ _ h).1 hI
    have hiff := hcore hI
    by_cases hr : T.τ ∈ T.lowCapRows
    · simp [hI, hr]
    · have hc : T.τ ∉ T.lowCapCols := fun h => hr (hiff.mpr h)
      simp [hI, hr, hc]
  · obtain ⟨hc, hr⟩ := hvac hI
    by_cases hz : T.τ ∈ ZL
    · simp [hI, hz, hc]
    · simp [hI, hz, hC]

/-- The Boolean values are binary. -/
theorem upperBool_le (T : CapTemplate) (ZR : Finset ℤ) :
    upperBool T ZR = 0 ∨ upperBool T ZR = 1 := by
  unfold upperBool; split_ifs <;> simp

theorem lowerBool_le (T : CapTemplate) (ZL : Finset ℤ) :
    lowerBool T ZL = 0 ∨ lowerBool T ZL = 1 := by
  unfold lowerBool; split_ifs <;> simp

/-- **The three states of the ledger.**  In the ordinary state `00` only the upper row and the lower
column active terms can be live (their ordinary weights `σ - σ`, `τ - τ` vanish); in the mixed state
`10` neither active row term is live; in the mixed state `01` neither active column term is live. -/
theorem ledger_states (hA : T.Active) {ZR ZL : Finset ℤ}
    (hZR : ∀ z ∈ ZR, z ∉ T.I₀ ∧ z ∉ T.C₀) (hZL : ∀ z ∈ ZL, z ∉ T.I₀ ∧ z ∉ T.C₀) :
    (upperBool T ZR = 0 → lowerBool T ZL = 0 →
        upperCol T ZR ≠ .live ∧ lowerRow T ZL ≠ .live) ∧
      (upperBool T ZR = 1 → lowerBool T ZL = 0 →
        upperRow T ZR ≠ .live ∧ lowerRow T ZL ≠ .live) ∧
      (upperBool T ZR = 0 → lowerBool T ZL = 1 →
        upperCol T ZR ≠ .live ∧ lowerCol T ZL ≠ .live) := by
  have hu := upper_ledger hA hZR
  have hl := lower_ledger hA hZL
  exact ⟨fun h1 h2 => ⟨hu.1 h1, hl.1 h2⟩, fun h1 h2 => ⟨hu.2 h1, hl.1 h2⟩,
    fun h1 h2 => ⟨hu.1 h1, hl.2 h2⟩⟩

end CapTemplate

/-! ### The nonactive cap records of `tab:cap-signs` -/

/-- **A missing upper cap unit.**  With the heights `H_S(a + v) = 1 + h`,
`H_S(N - c + v - 1) = 1 + h - 1_{v > σ}` and `a + v ∉ Y`, the relative-sign exponent
`H_S(w₀) - H_S(x - 1) + 1_{w₀ ∈ Y}` is `1_{v > σ}`, and the signed coefficient
`(-1)^{1_{v > σ}} (v - σ)` is negative for `v ≠ σ`. -/
theorem missing_upper_sign {h v σ Hw Hx : ℤ} (hw : Hw = 1 + h)
    (hx : Hx = 1 + h - (if σ < v then 1 else 0)) (hv : v ≠ σ) :
    Hw - Hx + 0 = (if σ < v then 1 else 0) ∧
      (-1 : ℤ) ^ (if σ < v then 1 else 0) * (v - σ) < 0 := by
  refine ⟨by rw [hw, hx]; ring, ?_⟩
  split_ifs with h1
  · simp; omega
  · simp; omega

/-- **A missing lower cap unit.**  With relative-sign exponent `1_{v < τ}` and ordinary coefficient
`τ - v`, the signed coefficient is negative for `v ≠ τ`. -/
theorem missing_lower_sign {v τ : ℤ} (hv : v ≠ τ) :
    (-1 : ℤ) ^ (if v < τ then 1 else 0) * (τ - v) < 0 := by
  split_ifs with h1
  · simp; omega
  · simp; omega

/-- **An added unit.**  The added lower row unit has relative sign `(-1)^{1_{v < τ}}` and
coefficient `v - r_*`, the added upper column unit `(-1)^{1_{v > σ}}` and coefficient `τ - a - v`;
with `v < r_*` and `τ < a + v` the signed coefficient is negative exactly outside the outward
interval: below `τ` on the lower side, above `σ` on the upper side. -/
theorem added_sign {v τ σ a rstar : ℤ} (hlow : v < rstar) (hup : τ < a + v) :
    ((-1 : ℤ) ^ (if v < τ then 1 else 0) * (v - rstar) < 0 ↔ ¬ v < τ) ∧
      ((-1 : ℤ) ^ (if σ < v then 1 else 0) * (τ - a - v) < 0 ↔ ¬ σ < v) := by
  constructor
  · split_ifs with h1
    · simp; omega
    · simp; omega
  · split_ifs with h1
    · simp; omega
    · simp; omega

end SkewRibbonPeriod.Response
