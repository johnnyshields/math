-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/RegroupSlotGeom.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/RegroupSlotGeom.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/RegroupSlotGeom.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.RegroupLower
import SkewGluing.OrdinaryFold.Mark

/-!
# A legal ordinary mark yields slot geometry

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Reduction of the original comparison"
(`sec:reduction`, `lem:regroup`), the first step of the legality of the regrouped mark.

For a legal mark `ω` with a nonempty copy, the diagonal rows `ω.lo`, `ω.hi` satisfy the fields of
`SkewGluing.OrdinaryFold.SlotGeom` with `q` the period, `w` the width and `(σ, τ)` the middle
phases.  This file proves the fields that follow directly from
`shields-2026-skew-gluing.tex#lem:gluing-local`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner SkewGluing.OrdinaryFold

variable {ω : MarkedInner}

theorem slot_w_pos (h : ω.IsLegalNonempty) : 1 ≤ ω.widthZ := h.width_pos

theorem slot_w_lt (h : ω.IsLegalNonempty) : ω.widthZ < ω.period := h.width_lt_period

theorem slot_sing_w (h : ω.IsLegalNonempty) : ω.lo ω.widthZ = ω.hi ω.widthZ :=
  (h.1.gluing_local_one h.2).2.2.1

theorem slot_sing_q (h : ω.IsLegalNonempty) : ω.lo (ω.period - 1) = ω.hi (ω.period - 1) :=
  (h.1.gluing_local_one h.2).2.2.2

theorem slot_phases (h : ω.IsLegalNonempty) :
    ∃ s t : ℤ, 1 ≤ s ∧ s ≤ ω.widthZ ∧ 0 ≤ t ∧ t < ω.widthZ ∧
      (∀ a, 0 ≤ a → a ≤ ω.widthZ - 1 →
        ((∃ r, ω.cell a r ∈ ω.middle) ↔ s ≤ a) ∧
        ((∃ r, ω.cell (a + ω.period) r ∈ ω.middle) ↔ a < t)) := by
  obtain ⟨s, t, h1, h2, h3, h4, -, h5, -⟩ := h.1.gluing_local_two h.2
  exact ⟨s, t, h1, h2, h3, h4, h5⟩

section Offsets

variable {s t : ℤ}

theorem slot_dLo_eq (h : ω.IsLegalNonempty) (hc : ω.case = .a) (hp : ω.IsPhases s t) {a : ℤ}
    (h0 : 0 ≤ a) (h1 : a ≤ ω.widthZ - 1) :
    ω.dLo a = if a < t then -1 else 0 := by
  have h2 := h.sides_a hc h0 h1
  have h3 := h.thin_upper h0 h1
  have h4 := hp.2.2.2.2.2 a h0 h1
  unfold TailUpper at h4
  split_ifs with hat
  · have := h4.mpr hat; omega
  · have := mt h4.mp hat; omega

theorem slot_dHi_eq (h : ω.IsLegalNonempty) (hc : ω.case = .a) (hp : ω.IsPhases s t) {a : ℤ}
    (h0 : 0 ≤ a) (h1 : a ≤ ω.widthZ - 1) :
    ω.dHi a = if s ≤ a then -1 else 0 := by
  have h2 := h.sides_a hc h0 h1
  have h3 := h.thin_lower a h0 h1
  have h4 := hp.2.2.2.2.1 a h0 h1
  unfold TailLower at h4
  split_ifs with hat
  · have := h4.mpr hat; omega
  · have := mt h4.mp hat; omega

theorem slot_elo_lt (h : ω.IsLegalNonempty) (hc : ω.case = .a) (hp : ω.IsPhases s t) {r : ℤ}
    (h0 : 0 ≤ r) (h1 : r < t) : ω.lo (ω.period + r) + 1 = ω.lo r + ω.rowShift := by
  have := slot_dLo_eq h hc hp h0 (by have := hp.2.2.2.1; omega)
  rw [if_pos h1] at this
  unfold dLo at this
  rw [add_comm r] at this
  omega

theorem slot_elo_ge (h : ω.IsLegalNonempty) (hc : ω.case = .a) (hp : ω.IsPhases s t) {r : ℤ}
    (h0 : t ≤ r) (h1 : r < ω.widthZ) : ω.lo (ω.period + r) = ω.lo r + ω.rowShift := by
  have := slot_dLo_eq h hc hp (by have := hp.2.2.1; omega) (by omega : r ≤ ω.widthZ - 1)
  rw [if_neg (by omega)] at this
  unfold dLo at this
  rw [add_comm r] at this
  omega

theorem slot_ehi_lt (h : ω.IsLegalNonempty) (hc : ω.case = .a) (hp : ω.IsPhases s t) {r : ℤ}
    (h0 : 0 ≤ r) (h1 : r < s) : ω.hi (ω.period + r) = ω.hi r + ω.rowShift := by
  have := slot_dHi_eq h hc hp h0 (by have := hp.2.1; omega)
  rw [if_neg (by omega)] at this
  unfold dHi at this
  rw [add_comm r] at this
  omega

theorem slot_ehi_ge (h : ω.IsLegalNonempty) (hc : ω.case = .a) (hp : ω.IsPhases s t) {r : ℤ}
    (h0 : s ≤ r) (h1 : r < ω.widthZ) :
    ω.hi (ω.period + r) = ω.hi r - 1 + ω.rowShift := by
  have := slot_dHi_eq h hc hp (by have := hp.1; omega) (by omega : r ≤ ω.widthZ - 1)
  rw [if_pos h0] at this
  unfold dHi at this
  rw [add_comm r] at this
  omega

end Offsets

theorem slot_shape (h : ω.IsLegalNonempty) :
    DiagShape 0 (ω.period + ω.widthZ - 1) ω.lo ω.hi where
  le := by have := h.width_pos; have := h.width_lt_period; omega
  ne := fun k h0 h1 => h.lo_le_hi h0 h1
  stepLo := fun k h0 h1 => h.bit_lo (by omega) h1
  stepHi := fun k h0 h1 => h.bit_hi (by omega) h1
  endLo := h.lo_zero
  endHi := h.lo_last

theorem slot_pos (h : ω.IsLegalNonempty) (hc : ω.case = .a) {s t : ℤ} (hp : ω.IsPhases s t)
    {r : ℤ} (h0 : 0 ≤ r) (h1 : r < ω.widthZ) :
    ω.lo r + (if s ≤ r then 1 else 0) ≤ ω.hi r := by
  have hq := h.width_lt_period
  have hle := h.lo_le_hi (a := r) h0 (by omega)
  split_ifs with hs
  · obtain ⟨r', a1, a2, a3, a4⟩ := h.W_row (a := r) h0 (by omega)
    have := slot_ehi_ge h hc hp hs h1
    rw [add_comm ω.period r] at this
    omega
  · omega

theorem slot_capB (h : ω.IsLegalNonempty) (hc : ω.case = .a) {s t : ℤ} (hp : ω.IsPhases s t)
    (hs : s < ω.widthZ) : ω.hi (s - 1) = ω.hi s := by
  have hq := h.width_lt_period
  have h1 := hp.1
  have e1 := slot_ehi_lt h hc hp (r := s - 1) (by omega) (by omega)
  have e2 := slot_ehi_ge h hc hp (r := s) le_rfl hs
  have b1 := h.bit_hi (a := s) (by omega) (by omega)
  have b2 := h.bit_hi (a := s + ω.period) (by omega) (by omega)
  have e : s + ω.period - 1 = ω.period + (s - 1) := by ring
  have e3 : s + ω.period = ω.period + s := by ring
  rw [e, e3] at b2
  omega

theorem slot_lowerH (h : ω.IsLegalNonempty) (hc : ω.case = .a) {s t : ℤ} (hp : ω.IsPhases s t) :
    ω.lo (s - 1) ≤ ω.hi s := by
  have hq := h.width_lt_period
  have h1 := hp.1
  have hLH := (h.attach.1 hc).1
  have hw := h.width_pos
  have hsw' := hp.2.1
  by_cases hs : s < ω.widthZ
  · have hT : ω.TailLower s := (hp.2.2.2.2.1 s (by omega) (by omega)).mpr le_rfl
    obtain ⟨r, hrm, hrW⟩ := ((h.first_tail_cell (by omega) (by omega) hT (fun b hb hbs hbt =>
      by have := (hp.2.2.2.2.1 b hb (by omega)).mp hbt; omega)).1 hLH)
    have hW := (h.mem_W).mp hrW
    have hm := h.mem_middle_lt (a := s) (r := r) (by omega) |>.mp hrm
    have hE := (h.mem_E).mp hm.1
    have hnW := hm.2
    have hd := slot_dHi_eq h hc hp (a := s) (by omega) (by omega)
    rw [if_pos le_rfl] at hd
    have hdl := slot_dLo_eq h hc hp (a := s) (by omega) (by omega)
    unfold dHi at hd
    unfold dLo at hdl
    have e3 : s + ω.period = ω.period + s := by ring
    have hnW' : ¬ (0 ≤ s ∧ s ≤ ω.widthZ - 1 ∧ ω.lo s ≤ r ∧ r ≤ ω.hi s ∧
        ω.lo (s + ω.period) ≤ r + ω.rowShift ∧ r + ω.rowShift ≤ ω.hi (s + ω.period)) :=
      fun hh => hnW ((h.mem_W).mpr hh)
    rw [e3] at hnW' 
    split_ifs at hdl <;> omega
  · have hsw : s = ω.widthZ := by omega
    have hT : ¬ ω.TailLower (ω.widthZ - 1) := fun ht =>
      by have := (hp.2.2.2.2.1 (ω.widthZ - 1) (by omega) le_rfl).mp ht; omega
    have := (h.attach_w_cell hT).1 hLH
    have hW := (h.mem_W).mp this
    have := slot_sing_w h
    rw [hsw]
    omega

theorem slot_upperH (h : ω.IsLegalNonempty) (hc : ω.case = .a) {s t : ℤ} (hp : ω.IsPhases s t) :
    ω.lo (ω.period + t - 1) ≤ ω.hi (ω.period + t) := by
  have hr := h.rotate
  have hrc : ω.rotate.case = .a := by rw [rotate_case, hc]; rfl
  have hw := h.width_pos
  have hwr := widthZ_rotate ω
  have hph : ω.rotate.IsPhases (ω.widthZ - t) (ω.widthZ - s) := by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
    refine ⟨by omega, by omega, by omega, by omega, ?_, ?_⟩
    · intro a ha0 ha1
      rw [hwr] at ha1
      rw [← show ω.widthZ - 1 - (ω.widthZ - 1 - a) = a by ring, ← h.tailUpper_iff]
      rw [h6 _ (by omega) (by omega)]
      omega
    · intro a ha0 ha1
      rw [hwr] at ha1
      have e1 := h.dLo_rotate (ω.widthZ - 1 - a)
      have e2 := h.dHi_rotate (ω.widthZ - 1 - a)
      rw [show ω.widthZ - 1 - (ω.widthZ - 1 - a) = a by ring] at e1 e2
      unfold TailUpper
      rw [e1, e2]
      have := h5 (ω.widthZ - 1 - a) (by omega) (by omega)
      unfold TailLower at this
      omega
  have := slot_lowerH hr hrc hph
  rw [h.lo_rotate, h.hi_rotate] at this
  have e1 : ω.period + ω.widthZ - 1 - (ω.widthZ - t - 1) = ω.period + t := by ring
  have e2 : ω.period + ω.widthZ - 1 - (ω.widthZ - t) = ω.period + t - 1 := by ring
  rw [e1, e2] at this
  omega

/-- **A legal ordinary case-(a) mark with a nonempty copy yields slot geometry** for its own
diagonal rows `ω.lo`, `ω.hi`, with `q` the period, `w` the width, `(σ, τ)` the middle phases and
`v₁` the row displacement. -/
theorem slotGeom_of_legal (h : ω.IsLegalNonempty) (hc : ω.case = .a) :
    ∃ s t : ℤ, ω.IsPhases s t ∧
      SlotGeom ω.period ω.widthZ t s ω.rowShift ω.lo ω.hi := by
  obtain ⟨s, t, hp⟩ := h.exists_phases
  refine ⟨s, t, hp, ?_⟩
  obtain ⟨h1, h2, h3, h4, -, -⟩ := id hp
  exact
    { w_pos := h.width_pos
      w_lt := h.width_lt_period
      σ_pos := h1
      σ_le := h2
      τ_nonneg := h3
      τ_lt := h4
      shape := slot_shape h
      elo_lt := fun r h0 h1' => slot_elo_lt h hc hp h0 h1'
      elo_ge := fun r h0 h1' => slot_elo_ge h hc hp h0 h1'
      ehi_lt := fun r h0 h1' => slot_ehi_lt h hc hp h0 h1'
      ehi_ge := fun r h0 h1' => slot_ehi_ge h hc hp h0 h1'
      sing_w := slot_sing_w h
      sing_q := slot_sing_q h
      pos := fun r h0 h1' => slot_pos h hc hp h0 h1'
      capB := fun hs => slot_capB h hc hp hs
      lowerH := slot_lowerH h hc hp
      upperH := slot_upperH h hc hp }

end SkewRibbonPeriod
