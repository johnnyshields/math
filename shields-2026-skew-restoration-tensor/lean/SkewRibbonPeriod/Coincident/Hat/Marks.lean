-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/Hat/Marks.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Hat/Marks.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/Hat/Marks.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Coincident.Hat.Phases

/-!
# The dual data is a nonempty mark

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:hat-dual`), the first paragraph of the proof: the full intersection
`E ∩ (E - v_b)` is a connected width-`w` end mark, and "the actual steps at `t` and `s` give
vertical attachments".

The dual data `dual ω` has connected skew copies inside `E`, the lower copy containing `sw(E)`, the
upper copy containing `ne(E)`, and the actual attachment of `E`, `W₋`, `W₊` is vertical at both
ends, so it is a well-formed marked inner of case (b).

Sorry-free.
-/

namespace SkewRibbonPeriod.Coincident.Hat

open SkewGluing SkewGluing.MarkedInner

variable {ω : MarkedInner} {s t : ℤ}

theorem sw_E_eq (_h : ω.IsLegalNonempty) : sw ω.E = ω.cell 0 (ω.lo 0) := by
  unfold cell sw lo
  simp

theorem ne_E_eq (h : ω.IsLegalNonempty) :
    ne ω.E = ω.cell (ω.widthZ - 1 + ω.period) (ω.lo (ω.period + ω.widthZ - 1)) := by
  unfold cell ne lo
  have := h.maxContent_E
  have e : minContent ω.E + (ω.widthZ - 1 + ω.period) = maxContent ω.E := by omega
  have e2 : minContent ω.E + (ω.period + ω.widthZ - 1) = maxContent ω.E := by omega
  rw [e, e2]

theorem dual_isConnectedSkew_W (hf : FullSpanHat ω) : IsConnectedSkew (dual ω).W :=
  isConnectedSkew_translate _ hf.1

theorem dual_W_nonempty (hf : FullSpanHat ω) : (dual ω).W.Nonempty :=
  (dual_isConnectedSkew_W hf).2.1

theorem dual_W_subset (h : ω.IsLegalNonempty) (hc : ω.case = .a) (hp : Phases ω s t) :
    (dual ω).W ⊆ ω.E := by
  intro x hx
  obtain ⟨a, r, rfl, h0, h1, h2, h3⟩ := dual_W_range h hc hx
  have hq := h.width_lt_period
  have := hp.lo_off a h0 h1
  rw [h.mem_E]
  omega

theorem dual_upper_subset (h : ω.IsLegalNonempty) (hc : ω.case = .a) (hp : Phases ω s t) :
    (dual ω).upper ⊆ ω.E := by
  intro x hx
  obtain ⟨b, r, rfl⟩ := ω.exists_cell x
  obtain ⟨a, rfl⟩ : ∃ a, b = a + ω.period := ⟨b - ω.period, by ring⟩
  rw [mem_dual_upper, mem_dual_W h hc] at hx
  obtain ⟨h0, h1, h2, h3⟩ := hx
  have hq := h.width_lt_period
  have := hp.hi_off a h0 h1
  have := hp.lo_off a h0 h1
  have := h.lo_le_hi (a := a + ω.period) (by omega) (by omega)
  rw [h.mem_E]
  omega

theorem dual_sw_mem (h : ω.IsLegalNonempty) (hc : ω.case = .a) (hp : Phases ω s t) :
    sw (dual ω).E ∈ (dual ω).W := by
  have hq := h.width_lt_period
  have hw := h.width_pos
  change sw ω.E ∈ (dual ω).W
  rw [sw_E_eq h, mem_dual_W h hc]
  have := (hp.lo_off 0 le_rfl (by omega)).1 hp.t_pos
  have := h.lo_zero
  omega

theorem dual_ne_mem (h : ω.IsLegalNonempty) (hc : ω.case = .a) (hp : Phases ω s t) :
    ne (dual ω).E ∈ (dual ω).upper := by
  have hq := h.width_lt_period
  have hw := h.width_pos
  change ne ω.E ∈ (dual ω).upper
  rw [ne_E_eq h]
  have e : ω.widthZ - 1 + ω.period = ω.period + ω.widthZ - 1 := by ring
  have key : ω.cell (ω.widthZ - 1 + ω.period) (ω.lo (ω.period + ω.widthZ - 1)) ∈
      (dual ω).upper ↔ ω.cell (ω.widthZ - 1) (ω.lo (ω.period + ω.widthZ - 1) - (ω.rowShift - 1))
        ∈ (dual ω).W := mem_dual_upper ω (ω.widthZ - 1) _
  rw [key, mem_dual_W h hc]
  have hoff := (hp.hi_off (ω.widthZ - 1) (by omega) le_rfl).2 (hp.s_lt)
  rw [e] at hoff
  have := h.lo_last
  rw [e]
  omega

/-- The lower end of the middle: the southwest cell of the dual middle is `(t, ℓ_t)`. -/
theorem dual_middle_lower_cell (h : ω.IsLegalNonempty) (hc : ω.case = .a) (hp : Phases ω s t) :
    ω.cell t (ω.lo t) ∈ (dual ω).middle := by
  have hq := h.width_lt_period
  have hw := h.width_pos
  have := hp.t_pos
  have := hp.t_lt
  rw [mem_middle_dual_lower h hc (by omega), h.mem_E, mem_dual_W h hc]
  have := (hp.lo_off t (by have := hp.t_pos; omega) hp.t_lt).2 le_rfl
  have := h.lo_le_hi (a := t) (by have := hp.t_pos; omega) (by have := hp.t_lt; omega)
  omega

theorem dual_middle_ge (h : ω.IsLegalNonempty) (hc : ω.case = .a) (hp : Phases ω s t)
    {b r : ℤ} (hx : ω.cell b r ∈ (dual ω).middle) : t ≤ b := by
  have hq := h.width_lt_period
  have hw := h.width_pos
  by_contra hlt
  have := hp.t_pos
  have := hp.t_lt
  have hE : ω.cell b r ∈ ω.E := ((mem_middle_dual ω).mp hx).1
  have hW := ((mem_middle_dual ω).mp hx).2.1
  rw [h.mem_E] at hE
  rw [mem_dual_W h hc] at hW
  have := hp.lo_off b hE.1 (by have := hp.t_lt; omega)
  omega

theorem dual_middle_upper_cell (h : ω.IsLegalNonempty) (hc : ω.case = .a) (hp : Phases ω s t) :
    ω.cell (s - 1 + ω.period) (ω.hi (s - 1 + ω.period)) ∈ (dual ω).middle := by
  have hq := h.width_lt_period
  have hw := h.width_pos
  have := hp.s_pos
  have := hp.s_lt
  rw [mem_middle_dual_upper h hc (by omega), h.mem_E, mem_dual_W h hc]
  have := (hp.hi_off (s - 1) (by omega) (by omega)).1 (by omega)
  have := h.lo_le_hi (a := s - 1 + ω.period) (by omega) (by omega)
  omega

theorem dual_middle_le (h : ω.IsLegalNonempty) (hc : ω.case = .a) (hp : Phases ω s t)
    {b r : ℤ} (hx : ω.cell b r ∈ (dual ω).middle) : b ≤ s - 1 + ω.period := by
  have hq := h.width_lt_period
  have hw := h.width_pos
  by_contra hlt
  have := hp.s_pos
  have := hp.s_lt
  have hE : ω.cell b r ∈ ω.E := ((mem_middle_dual ω).mp hx).1
  rw [h.mem_E] at hE
  obtain ⟨a, rfl⟩ : ∃ a, b = a + ω.period := ⟨b - ω.period, by ring⟩
  rw [mem_middle_dual_upper h hc (by omega), h.mem_E] at hx
  obtain ⟨-, hW⟩ := hx
  rw [mem_dual_W h hc] at hW
  have := hp.hi_off a (by omega) (by omega)
  omega

theorem dual_lowerV (h : ω.IsLegalNonempty) (hc : ω.case = .a) (hp : Phases ω s t) :
    (dual ω).LowerV := by
  have hq := h.width_lt_period
  have hw := h.width_pos
  have ht1 := hp.t_pos
  have ht2 := hp.t_lt
  refine ⟨ω.cell t (ω.lo t), dual_middle_lower_cell h hc hp, ?_, ?_⟩
  · symm
    rw [content_cell]
    apply minContent_eq_of (mem_contents_iff.mpr ⟨_, dual_middle_lower_cell h hc hp⟩)
    intro k hk
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨b, r, rfl⟩ := ω.exists_cell y
    have := dual_middle_ge h hc hp hy
    simp only [content_cell]
    omega
  · have e : ((ω.cell t (ω.lo t)).1 + 1, (ω.cell t (ω.lo t)).2) = ω.cell (t - 1) (ω.lo t + 1) := by
      unfold cell
      ext <;> simp
      omega
    rw [e, mem_dual_W h hc]
    have l1 := (hp.lo_off (t - 1) (by omega) (by omega)).1 (by omega)
    have l2 := (hp.lo_off t (by omega) (by omega)).2 le_rfl
    have b1 := h.bit_lo' (a := t - 1) (b := t) (by ring) (by omega) (by omega)
    have b2 := h.bit_lo (a := t + ω.period) (by omega) (by omega)
    have e2 : t + ω.period - 1 = t - 1 + ω.period := by ring
    rw [e2] at b2
    have := h.lo_le_hi (a := t - 1) (by omega) (by omega)
    omega

theorem dual_upperV (h : ω.IsLegalNonempty) (hc : ω.case = .a) (hp : Phases ω s t) :
    (dual ω).UpperV := by
  have hq := h.width_lt_period
  have hw := h.width_pos
  have hs1 := hp.s_pos
  have hs2 := hp.s_lt
  refine ⟨ω.cell (s - 1 + ω.period) (ω.hi (s - 1 + ω.period)),
    dual_middle_upper_cell h hc hp, ?_, ?_⟩
  · symm
    rw [content_cell]
    apply maxContent_eq_of (mem_contents_iff.mpr ⟨_, dual_middle_upper_cell h hc hp⟩)
    intro k hk
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨b, r, rfl⟩ := ω.exists_cell y
    have := dual_middle_le h hc hp hy
    simp only [content_cell]
    omega
  · have e : ((ω.cell (s - 1 + ω.period) (ω.hi (s - 1 + ω.period))).1 - 1,
        (ω.cell (s - 1 + ω.period) (ω.hi (s - 1 + ω.period))).2) =
        ω.cell (s + ω.period) (ω.hi (s - 1 + ω.period) - 1) := by
      unfold cell
      ext <;> simp
      omega
    rw [e, mem_dual_upper, mem_dual_W h hc]
    have l1 := (hp.hi_off (s - 1) (by omega) (by omega)).1 (by omega)
    have l2 := (hp.hi_off s (by omega) (by omega)).2 le_rfl
    have b1 := h.bit_hi' (a := s - 1) (b := s) (by ring) (by omega) (by omega)
    have b2 := h.bit_hi (a := s + ω.period) (by omega) (by omega)
    have e2 : s + ω.period - 1 = s - 1 + ω.period := by ring
    rw [e2] at b2
    have := h.lo_le_hi (a := s + ω.period) (by omega) (by omega)
    omega

theorem dual_isNonemptyMark (h : ω.IsLegalNonempty) (hc : ω.case = .a) (hf : FullSpanHat ω)
    (hp : Phases ω s t) : (dual ω).IsNonemptyMark := by
  refine ⟨dual_W_nonempty hf, dual_isConnectedSkew_W hf, dual_W_subset h hc hp,
    dual_upper_subset h hc hp, dual_sw_mem h hc hp, dual_ne_mem h hc hp, ?_⟩
  refine ⟨fun hh => absurd hh (by simp), fun _ => ⟨dual_lowerV h hc hp, dual_upperV h hc hp⟩,
    fun hh => absurd hh (by simp), fun hh => absurd hh (by simp)⟩

theorem dual_isWellFormed (h : ω.IsLegalNonempty) (hc : ω.case = .a) (hf : FullSpanHat ω)
    (hp : Phases ω s t) : (dual ω).IsWellFormed :=
  ⟨h.isConnectedSkew_E, Or.inr (dual_isNonemptyMark h hc hf hp)⟩

end SkewRibbonPeriod.Coincident.Hat
