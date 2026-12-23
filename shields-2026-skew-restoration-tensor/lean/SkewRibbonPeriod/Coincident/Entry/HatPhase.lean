-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/Entry/HatPhase.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Entry/HatPhase.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/Entry/HatPhase.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Coincident.Hat.Gauge
import SkewRibbonPeriod.Reduction.Defs

/-!
# The full hat of an ordinary mark with `s ≤ t`

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:one-coincident-entry`): "For an ordinary mark, `t > s` would make its full
hat positive throughout width `w`, by the interval formula ... That connected prime occurs in a
row-outer corner."

For a legal case-(a) mark with phases `s ≤ t` (the hat is positive on every diagonal), the full hat is a connected skew diagram of the span
of the mark, so the hypothesis `FullSpanHat` of `lem:hat-dual` holds (`fullSpanHat_of_phase_le`).
The phases `s`, `t` of `IsPhases` are the `phaseS`, `phaseT` of `Reduction.Defs`
(`phaseS_eq`, `phaseT_eq`).

Sorry-free.
-/

namespace SkewRibbonPeriod.Coincident.Hat

open SkewGluing SkewGluing.MarkedInner SkewRibbonPeriod

variable {ω : MarkedInner} {s t : ℤ}

theorem phaseS_eq (h : ω.IsLegalNonempty) (hp : ω.IsPhases s t) : phaseS ω = s := by
  have hc := h.contents_middle hp
  have hmid : ω.middle.Nonempty := by
    obtain ⟨hs1, hs2, ht1, ht2, hS, hT⟩ := hp
    have hq := h.width_lt_period
    have : minContent ω.E + s ∈ contents ω.middle := by
      rw [hc, Finset.mem_Icc]; omega
    obtain ⟨x, hx, -⟩ := Finset.mem_image.mp this
    exact ⟨x, hx⟩
  unfold phaseS
  have : minContent ω.middle = minContent ω.E + s := by
    apply le_antisymm
    · apply minContent_le; rw [hc, Finset.mem_Icc]
      obtain ⟨hs1, hs2, ht1, ht2, hS, hT⟩ := hp
      have hq := h.width_lt_period
      omega
    · have := minContent_mem hmid
      rw [hc, Finset.mem_Icc] at this
      exact this.1
  omega

theorem phaseT_eq (h : ω.IsLegalNonempty) (hp : ω.IsPhases s t) : phaseT ω = t := by
  have hc := h.contents_middle hp
  obtain ⟨hs1, hs2, ht1, ht2, hS, hT⟩ := hp
  have hq := h.width_lt_period
  have hmid : ω.middle.Nonempty := by
    have : minContent ω.E + s ∈ contents ω.middle := by
      rw [hc, Finset.mem_Icc]; omega
    obtain ⟨x, hx, -⟩ := Finset.mem_image.mp this
    exact ⟨x, hx⟩
  unfold phaseT
  have : maxContent ω.middle = minContent ω.E + ω.period + t - 1 := by
    apply le_antisymm
    · have := maxContent_mem hmid
      rw [hc, Finset.mem_Icc] at this
      exact this.2
    · apply le_maxContent; rw [hc, Finset.mem_Icc]; omega
  omega

/-- The row offsets of a legal case-(a) mark in terms of its phases. -/
theorem offsets_of_phases (h : ω.IsLegalNonempty) (hc : ω.case = .a) (hp : ω.IsPhases s t)
    {a : ℤ} (h0 : 0 ≤ a) (h1 : a ≤ ω.widthZ - 1) :
    (a < t → ω.lo (a + ω.period) - ω.rowShift = ω.lo a - 1) ∧
      (t ≤ a → ω.lo (a + ω.period) - ω.rowShift = ω.lo a) ∧
      (a < s → ω.hi (a + ω.period) - ω.rowShift = ω.hi a) ∧
      (s ≤ a → ω.hi (a + ω.period) - ω.rowShift = ω.hi a - 1) := by
  obtain ⟨hs1, hs2, ht1, ht2, hS, hT⟩ := hp
  have bb := offsets_a h hc h0 h1
  have h2 := hT a h0 h1
  have h3 := hS a h0 h1
  unfold TailUpper dLo dHi at h2
  unfold TailLower dLo dHi at h3
  simp only [dLo, dHi] at bb
  refine ⟨fun hh => ?_, fun hh => ?_, fun hh => ?_, fun hh => ?_⟩
  · have := h2.mpr hh; omega
  · by_contra hcon
    have := h2.mp (by omega)
    omega
  · by_contra hcon
    have := h3.mp (by omega)
    omega
  · have := h3.mpr hh; omega

/-- **Hat of an ordinary mark with `s ≤ t`.**  For a legal case-(a) mark whose phases satisfy
`s ≤ t` (in particular a coincident mark `s = t`), the full hat is a connected skew diagram of the span of the mark. -/
theorem fullSpanHat_of_phase_le (h : ω.IsLegalNonempty) (hc : ω.case = .a)
    (hp : ω.IsPhases s t) (hst : s ≤ t) : FullSpanHat ω := by
  have hq := h.width_lt_period
  have hw := h.width_pos
  have hs1 := hp.1
  have ht2 := hp.2.2.2.1
  have off := fun a h0 h1 => offsets_of_phases h hc hp (a := a) h0 h1
  have nonempty : ∀ a, 0 ≤ a → a ≤ ω.widthZ - 1 →
      ω.lo (a + ω.period) - ω.rowShift ≤ ω.hi a - 1 := by
    intro a h0 h1
    obtain ⟨o1, o2, o3, o4⟩ := off a h0 h1
    have l1 := h.lo_le_hi (a := a) h0 (by omega)
    have l2 := h.lo_le_hi (a := a + ω.period) (by omega) (by omega)
    by_cases hat : a < t
    · have := o1 hat; omega
    · have := o2 (by omega); have := o4 (by omega); omega
  have hconn : IsConnectedSkew (hatMarkWindow ω) := by
    refine isConnectedSkew_of_rows _ (minContent ω.E) (minContent ω.E + ω.widthZ - 1)
      (fun k => ω.lo (k - minContent ω.E + ω.period) - ω.rowShift)
      (fun k => ω.hi (k - minContent ω.E) - 1) (by omega) ?_ ?_ ?_ ?_ ?_ ?_
    · intro i k
      rw [pair_eq_cell, mem_hatMarkWindow h hc]
      constructor
      · rintro ⟨a1, a2, a3, a4⟩; exact ⟨by omega, by omega, a3, a4⟩
      · rintro ⟨a1, a2, a3, a4⟩; exact ⟨by omega, by omega, a3, a4⟩
    · intro k hk1 hk2
      exact nonempty _ (by omega) (by omega)
    · intro k hk1 hk2
      have := h.bit_lo (a := k - minContent ω.E + ω.period) (by omega) (by omega)
      have e : k - 1 - minContent ω.E + ω.period = k - minContent ω.E + ω.period - 1 := by ring
      show ω.lo (k - 1 - minContent ω.E + ω.period) - ω.rowShift -
        (ω.lo (k - minContent ω.E + ω.period) - ω.rowShift) = 0 ∨ _
      rw [e]; omega
    · intro k hk1 hk2
      have := h.bit_hi (a := k - minContent ω.E) (by omega) (by omega)
      have e : k - 1 - minContent ω.E = k - minContent ω.E - 1 := by ring
      show ω.hi (k - 1 - minContent ω.E) - 1 - (ω.hi (k - minContent ω.E) - 1) = 0 ∨ _
      rw [e]; omega
    · show ω.lo (minContent ω.E - minContent ω.E + ω.period) - ω.rowShift =
        ω.hi (minContent ω.E - minContent ω.E) - 1
      have e : minContent ω.E - minContent ω.E = 0 := by ring
      rw [e]
      have := (off 0 le_rfl (by omega)).1 (by omega)
      have := h.lo_zero
      simp only [zero_add] at *
      omega
    · show ω.lo (minContent ω.E + ω.widthZ - 1 - minContent ω.E + ω.period) - ω.rowShift =
        ω.hi (minContent ω.E + ω.widthZ - 1 - minContent ω.E) - 1
      have e : minContent ω.E + ω.widthZ - 1 - minContent ω.E = ω.widthZ - 1 := by ring
      rw [e]
      have hoff := (off (ω.widthZ - 1) (by omega) le_rfl).2.2.2 (by omega)
      have e2 : ω.widthZ - 1 + ω.period = ω.period + ω.widthZ - 1 := by ring
      have hl := h.lo_last
      rw [e2] at hoff ⊢
      omega
  refine ⟨hconn, ?_⟩
  have hc2 : contents (hatMarkWindow ω) =
      Finset.Icc (minContent ω.E) (minContent ω.E + ω.widthZ - 1) := by
    ext k
    rw [Finset.mem_Icc, mem_contents_iff]
    constructor
    · rintro ⟨i, hi⟩
      rw [pair_eq_cell ω i k, mem_hatMarkWindow h hc] at hi
      omega
    · rintro ⟨k1, k2⟩
      refine ⟨ω.lo (k - minContent ω.E + ω.period) - ω.rowShift, ?_⟩
      rw [pair_eq_cell ω _ k, mem_hatMarkWindow h hc]
      have := nonempty (k - minContent ω.E) (by omega) (by omega)
      refine ⟨by omega, by omega, le_rfl, by omega⟩
  unfold span
  rw [hc2, Int.card_Icc]
  have e : (span ω.W : ℤ) = ω.widthZ := rfl
  unfold span at e
  omega

end SkewRibbonPeriod.Coincident.Hat
