-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/Hat/Phases.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Hat/Phases.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/Hat/Phases.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Coincident.Hat.Interval

/-!
# Phases of the dual data and its middle

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:hat-dual`), the paragraph "the full-span hypothesis makes this a connected
width-`w` end mark and forces `0 < t < w`, `0 < s < w`; the new middle has the northwest lower tail
`[t, w - 1]`, the unchanged private band, and the southeast upper tail `[q, q + s - 1]`".

For a legal case-(a) mark with full-span connected hat, `Phases ω s t` records the row offsets of
the two tails (lower tail on the marked residues `[s, w - 1]`, upper tail on `[0, t - 1]`) together
with `1 ≤ s, t ≤ w - 1`.  Row by row, the middle of the dual data is then the single cell
`(a, ℓ_a)` on the diagonals `a ∈ [t, w - 1]`, the private band, and the single cell
`h_{a+q}` on the diagonals `a + q`, `a ∈ [0, s - 1]`.

Sorry-free.
-/

namespace SkewRibbonPeriod.Coincident.Hat

open SkewGluing SkewGluing.MarkedInner

variable {ω : MarkedInner}

/-- The two phases of a legal case-(a) mark with full-span hat, as row offsets. -/
structure Phases (ω : MarkedInner) (s t : ℤ) : Prop where
  s_pos : 1 ≤ s
  s_lt : s ≤ ω.widthZ - 1
  t_pos : 1 ≤ t
  t_lt : t ≤ ω.widthZ - 1
  lo_off : ∀ a, 0 ≤ a → a ≤ ω.widthZ - 1 →
    (a < t → ω.lo (a + ω.period) - ω.rowShift = ω.lo a - 1) ∧
      (t ≤ a → ω.lo (a + ω.period) - ω.rowShift = ω.lo a)
  hi_off : ∀ a, 0 ≤ a → a ≤ ω.widthZ - 1 →
    (a < s → ω.hi (a + ω.period) - ω.rowShift = ω.hi a) ∧
      (s ≤ a → ω.hi (a + ω.period) - ω.rowShift = ω.hi a - 1)

theorem exists_phases_a (h : ω.IsLegalNonempty) (hc : ω.case = .a) (hf : FullSpanHat ω) :
    ∃ s t, Phases ω s t := by
  obtain ⟨s, t, hs1, hs2, ht1, ht2, hS, hT⟩ := h.exists_phases
  have hw := h.width_pos
  have hq := h.width_lt_period
  have n0 := hat_nonempty_rows h hc hf (a := 0) le_rfl (by omega)
  simp only [zero_add] at n0
  have nl := hat_nonempty_rows h hc hf (a := ω.widthZ - 1) (by omega) le_rfl
  have z0 := h.lo_zero
  have z1 := h.lo_last
  have e : ω.widthZ - 1 + ω.period = ω.period + ω.widthZ - 1 := by ring
  rw [e] at nl
  have b0 := offsets_a h hc (a := 0) le_rfl (by omega)
  have b1 := offsets_a h hc (a := ω.widthZ - 1) (by omega) le_rfl
  simp only [dLo, dHi, zero_add] at b0 b1
  rw [e] at b1
  have t0 := (hT 0 le_rfl (by omega)).mpr
  have s0 := (hS (ω.widthZ - 1) (by omega) le_rfl).mp
  unfold TailUpper dLo dHi at t0
  unfold TailLower dLo dHi at s0
  rw [e] at s0
  simp only [zero_add] at t0
  refine ⟨s, t, ⟨hs1, ?_, ?_, by omega, ?_, ?_⟩⟩
  · by_contra hcon
    have : s = ω.widthZ := by omega
    have := (hS (ω.widthZ - 1) (by omega) le_rfl).mpr (by omega)
    unfold TailLower dLo dHi at this
    rw [e] at this
    omega
  · by_contra hcon
    have : t = 0 := by omega
    have := (hT 0 le_rfl (by omega)).mp
    unfold TailUpper dLo dHi at this
    simp only [zero_add] at this
    have h2 := this (by omega)
    omega
  · intro a ha0 ha1
    have := hT a ha0 ha1
    have bb := offsets_a h hc ha0 ha1
    unfold TailUpper dLo dHi at this
    unfold dLo dHi at bb
    constructor <;> intro hh
    · have := this.mpr hh; omega
    · by_contra hcon
      have := this.mp (by omega)
      omega
  · intro a ha0 ha1
    have := hS a ha0 ha1
    have bb := offsets_a h hc ha0 ha1
    unfold TailLower dLo dHi at this
    unfold dLo dHi at bb
    constructor <;> intro hh
    · by_contra hcon
      have := this.mpr (by omega)
      omega
    · have := this.mpr hh; omega

section Rows

variable {s t : ℤ}

theorem dual_W_range (h : ω.IsLegalNonempty) (hc : ω.case = .a) {x : ℤ × ℤ}
    (hx : x ∈ (dual ω).W) :
    ∃ a r, x = ω.cell a r ∧ 0 ≤ a ∧ a ≤ ω.widthZ - 1 ∧
      ω.lo (a + ω.period) - ω.rowShift + 1 ≤ r ∧ r ≤ ω.hi a := by
  obtain ⟨a, r, rfl⟩ := ω.exists_cell x
  exact ⟨a, r, rfl, (mem_dual_W h hc).mp hx⟩

theorem not_dual_upper_of_lt (h : ω.IsLegalNonempty) (hc : ω.case = .a) {a r : ℤ}
    (ha : a < ω.period) : ω.cell a r ∉ (dual ω).upper := by
  intro hu
  have e : a = (a - ω.period) + ω.period := by ring
  rw [e, mem_dual_upper, mem_dual_W h hc] at hu
  omega

theorem mem_middle_dual (ω : MarkedInner) {a r : ℤ} :
    ω.cell a r ∈ (dual ω).middle ↔
      ω.cell a r ∈ ω.E ∧ ω.cell a r ∉ (dual ω).W ∧ ω.cell a r ∉ (dual ω).upper := by
  unfold MarkedInner.middle
  simp only [Finset.mem_sdiff, Finset.mem_union, not_or]
  rfl

theorem mem_middle_dual_lower (h : ω.IsLegalNonempty) (hc : ω.case = .a) {a r : ℤ}
    (ha : a < ω.period) :
    ω.cell a r ∈ (dual ω).middle ↔ ω.cell a r ∈ ω.E ∧ ω.cell a r ∉ (dual ω).W := by
  rw [mem_middle_dual]
  simp [not_dual_upper_of_lt h hc ha]

theorem mem_middle_dual_upper (h : ω.IsLegalNonempty) (hc : ω.case = .a) {b r : ℤ}
    (hb : 0 ≤ b) :
    ω.cell (b + ω.period) r ∈ (dual ω).middle ↔
      ω.cell (b + ω.period) r ∈ ω.E ∧ ω.cell b (r - (ω.rowShift - 1)) ∉ (dual ω).W := by
  have hq := h.width_lt_period
  have hw := h.width_pos
  rw [mem_middle_dual, mem_dual_upper]
  have : ω.cell (b + ω.period) r ∉ (dual ω).W := by
    rw [mem_dual_W h hc]; omega
  simp [this]

end Rows

end SkewRibbonPeriod.Coincident.Hat
