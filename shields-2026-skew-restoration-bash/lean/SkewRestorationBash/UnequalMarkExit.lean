/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewGluing.Decoder.Ports
import SkewGluing.Decoder.Native
import SkewGluing.PeriodWords.Cycle
import SkewGluing.FoldSupplied.MixedChart
import SkewRestorationBash.CellMarkTransport

/-! # Opposite-sign spikes of unequal lower heads -/
namespace SkewRestorationBash

open SkewGluing MarkedInner

/-- The indicator of a closed boundary seat. -/
def seat (a x : ℤ) : ℤ := if x = a then 1 else 0

/-- The signed row comparison at the actual original-mark contacts. -/
def upperRowChange (cs : AttachCase) (s t x : ℤ) : ℤ :=
  match cs with
  | .a => seat s x
  | .b => seat t x
  | .c => seat s x + seat t x
  | .d => 0

/-- The signed column comparison at the actual original-mark contacts. -/
def upperColChange (cs : AttachCase) (s t x : ℤ) : ℤ :=
  match cs with
  | .a => -seat t x
  | .b => -seat s x
  | .c => 0
  | .d => -(seat s x + seat t x)

private theorem ordinary_mark_tails {ω : MarkedInner} (h : ω.IsLegalNonempty)
    (hc : ω.case = .a) {s t : ℤ} (hp : ω.IsPhases s t) {x : ℤ}
    (h₀ : 0 ≤ x) (h₁ : x < ω.widthZ) :
    ω.dHi x = -(if s ≤ x then 1 else 0) ∧ ω.dLo x = -(if x < t then 1 else 0) := by
  have hm : ¬ ω.case.IsMixed := by simp [hc, AttachCase.IsMixed]
  have hT : ω.ordT = 0 := by simp [ordT, hc]
  obtain ⟨hLo₁, hLo₂, hHi₁, hHi₂⟩ := (ord_offsets h hm hp h₀ (by omega)).1 hT
  constructor
  · by_cases hx : s ≤ x
    · simpa only [ite_eq_left hx] using hHi₁ hx
    · simpa only [ite_eq_right hx, neg_zero] using hHi₂ (by omega)
  · by_cases hx : x < t
    · simpa only [ite_eq_left hx] using hLo₁ hx
    · simpa only [ite_eq_right hx, neg_zero] using hLo₂ (by omega)

private theorem mixed_mark_tails_d {ω : MarkedInner} (h : ω.IsLegalNonempty)
    (hc : ω.case = .d) {s t : ℤ} (hp : ω.IsPhases s t) {x : ℤ}
    (h₀ : 0 ≤ x) (h₁ : x < ω.widthZ) :
    ω.dHi x = 0 ∧ ω.dLo x = (if s ≤ x then 1 else 0) - (if x < t then 1 else 0) := by
  have hst := h.phases_lt (Or.inr hc) hp
  obtain ⟨hh, hb₁, hb₂, ht₁, ht₂, hs₁, hs₂⟩ := d_E_facts h hc hp h₀ (by omega)
  refine ⟨hh, ?_⟩
  by_cases hs : s ≤ x <;> by_cases ht : x < t <;> simp only [hs, ht, ite_true, ite_false]
  · omega
  · have := hs₁ hs; omega
  · have := ht₁ ht; omega
  · have := ht₂ (by omega); have := hs₂ (by omega); omega

private theorem interior_mark_step (ω : MarkedInner)
    (hS : (SkewGluing.span ω.E : ℤ) = ω.period + ω.widthZ)
    (hp : 0 < ω.period) {x : ℤ} (hx : 0 < x) (hxw : x < ω.widthZ) :
    Xw ω.E (ω.period + x) - Xw ω.E x = ω.dHi (x - 1) - ω.dHi x ∧
    Yw ω.E (ω.period + x) - Yw ω.E x = ω.dLo (x - 1) - ω.dLo x := by
  rw [Xw_of_mem (by omega) (by omega), Xw_of_mem (by omega) (by omega),
    Yw_of_mem (by omega) (by omega), Yw_of_mem (by omega) (by omega)]
  unfold wordA wordB bitA bitB dHi dLo hi lo
  have h₁ : minContent ω.E + (ω.period + x) - 1 =
      minContent ω.E + (x - 1 + ω.period) := by ring
  have h₂ : minContent ω.E + (ω.period + x) = minContent ω.E + (x + ω.period) := by ring
  have h₃ : minContent ω.E + x - 1 = minContent ω.E + (x - 1) := by ring
  rw [h₁, h₂, h₃]
  constructor <;> ring

private theorem lower_end_mark_step (ω : MarkedInner)
    (hS : (SkewGluing.span ω.E : ℤ) = ω.period + ω.widthZ)
    (hp : 0 < ω.period) (hw : 0 < ω.widthZ) :
    Xw ω.E ω.period - Xw ω.E 0 = ω.hi (ω.period - 1) - ω.hi ω.period ∧
    Yw ω.E ω.period - Yw ω.E 0 = ω.lo (ω.period - 1) - ω.lo ω.period - 1 := by
  rw [Xw_zero, Yw_zero, Xw_of_mem (by omega) (by omega), Yw_of_mem (by omega) (by omega)]
  unfold wordA wordB bitA bitB hi lo
  rw [show minContent ω.E + ω.period - 1 = minContent ω.E + (ω.period - 1) by ring, sub_zero]
  exact ⟨rfl, rfl⟩

private theorem upper_end_mark_step (ω : MarkedInner)
    (hS : (SkewGluing.span ω.E : ℤ) = ω.period + ω.widthZ)
    (hp : 0 < ω.period) (hw : 0 < ω.widthZ) :
    Xw ω.E (ω.period + ω.widthZ) - Xw ω.E ω.widthZ =
      1 - (ω.hi (ω.widthZ - 1) - ω.hi ω.widthZ) ∧
    Yw ω.E (ω.period + ω.widthZ) - Yw ω.E ω.widthZ =
      -(ω.lo (ω.widthZ - 1) - ω.lo ω.widthZ) := by
  rw [← hS, Xw_span (by omega), Yw_span (by omega),
    Xw_of_mem (by omega) (by omega), Yw_of_mem (by omega) (by omega)]
  unfold wordA wordB bitA bitB hi lo
  rw [show minContent ω.E + ω.widthZ - 1 = minContent ω.E + (ω.widthZ - 1) by ring, zero_sub]
  exact ⟨rfl, rfl⟩

private theorem marked_comparison_a {ω : MarkedInner} (h : ω.IsLegalNonempty)
    (hc : ω.case = .a) {s t : ℤ} (hph : ω.IsPhases s t) {x : ℤ}
    (h₀ : 0 ≤ x) (h₁ : x ≤ ω.widthZ) :
    Xw ω.E (ω.period + x) - Xw ω.E x = seat s x ∧
    Yw ω.E (ω.period + x) - Yw ω.E x = -seat t x := by
  have hw := h.width_pos
  have hp := h.width_lt_period
  have H : (SkewGluing.span ω.E : ℤ) = ω.period + ω.widthZ := h.span_eq
  have hS : 1 ≤ s ∧ s ≤ ω.widthZ := ⟨hph.1, hph.2.1⟩
  have hT : 0 ≤ t ∧ t < ω.widthZ := ⟨hph.2.2.1, hph.2.2.2.1⟩
  have hattach := h.attach.1 hc
  have hl := h.lower_caps_H hattach.1
  have hu := h.upper_caps_H hattach.2
  rcases eq_or_lt_of_le h₀ with hx | hx
  · subst x
    obtain ⟨hf, hg⟩ := lower_end_mark_step ω H (by omega) (by omega)
    obtain ⟨_, ht⟩ := ordinary_mark_tails h hc hph (x := 0) (by omega) (by omega)
    constructor
    · rw [add_zero, hf]
      simp only [seat, ite_eq_right (show (0 : ℤ) ≠ s by omega)]
      omega
    · rw [add_zero, hg]
      unfold seat
      split_ifs at ht ⊢ <;> omega
  · rcases lt_or_eq_of_le h₁ with hx' | hx'
    · obtain ⟨hf, hg⟩ := interior_mark_step ω H (by omega) hx hx'
      obtain ⟨hxa, hxb⟩ := ordinary_mark_tails h hc hph h₀ hx'
      obtain ⟨hya, hyb⟩ := ordinary_mark_tails h hc hph (x := x - 1) (by omega) (by omega)
      rw [hf, hg, hxa, hxb, hya, hyb]
      unfold seat
      constructor <;> split_ifs <;> omega
    · subst x
      obtain ⟨hf, hg⟩ := upper_end_mark_step ω H (by omega) (by omega)
      obtain ⟨hs, _⟩ := ordinary_mark_tails h hc hph (x := ω.widthZ - 1) (by omega) (by omega)
      rw [hf, hg]
      unfold seat
      constructor <;> split_ifs at hs ⊢ <;> omega

private theorem marked_comparison_d {ω : MarkedInner} (h : ω.IsLegalNonempty)
    (hc : ω.case = .d) {s t : ℤ} (hph : ω.IsPhases s t) {x : ℤ}
    (h₀ : 0 ≤ x) (h₁ : x ≤ ω.widthZ) :
    Xw ω.E (ω.period + x) - Xw ω.E x = 0 ∧
    Yw ω.E (ω.period + x) - Yw ω.E x = -(seat s x + seat t x) := by
  have hw := h.width_pos
  have hp := h.width_lt_period
  have H : (SkewGluing.span ω.E : ℤ) = ω.period + ω.widthZ := h.span_eq
  have hS : 1 ≤ s ∧ s ≤ ω.widthZ := ⟨hph.1, hph.2.1⟩
  have hT : 0 ≤ t ∧ t < ω.widthZ := ⟨hph.2.2.1, hph.2.2.2.1⟩
  have hlo := (d_caps h hc).1
  have hhi := (d_caps h hc).2
  rcases eq_or_lt_of_le h₀ with hx | hx
  · subst x
    obtain ⟨hf, hg⟩ := lower_end_mark_step ω H (by omega) (by omega)
    obtain ⟨_, ht⟩ := mixed_mark_tails_d h hc hph (x := 0) (by omega) (by omega)
    simp only [add_zero]
    rw [hf, hg]
    unfold seat
    constructor <;> split_ifs at ht ⊢ <;> omega
  · rcases lt_or_eq_of_le h₁ with hx' | hx'
    · obtain ⟨hf, hg⟩ := interior_mark_step ω H (by omega) hx hx'
      obtain ⟨hxa, hxb⟩ := mixed_mark_tails_d h hc hph h₀ hx'
      obtain ⟨hya, hyb⟩ := mixed_mark_tails_d h hc hph (x := x - 1) (by omega) (by omega)
      rw [hf, hg, hxa, hxb, hya, hyb]
      unfold seat
      exact ⟨by omega, by split_ifs <;> omega⟩
    · subst x
      obtain ⟨hf, hg⟩ := upper_end_mark_step ω H (by omega) (by omega)
      obtain ⟨_, hs⟩ := mixed_mark_tails_d h hc hph (x := ω.widthZ - 1) (by omega) (by omega)
      rw [hf, hg]
      unfold seat
      constructor <;> split_ifs at hs ⊢ <;> omega

/-- Both actual closed upper words change only at the indicated attachment contacts. -/
theorem actual_mark_comparison {ω : MarkedInner} (h : ω.IsLegalNonempty)
    {s t : ℤ} (hph : ω.IsPhases s t) {x : ℤ} (h₀ : 0 ≤ x) (h₁ : x ≤ ω.widthZ) :
    Xw ω.E (ω.period + x) - Xw ω.E x = upperRowChange ω.case s t x ∧
    Yw ω.E (ω.period + x) - Yw ω.E x = upperColChange ω.case s t x := by
  have hp := h.width_lt_period
  have hw := h.width_pos
  have hs : (SkewGluing.span ω.E : ℤ) = ω.period + ω.widthZ := h.span_eq
  have hA : ω.anti.IsLegalNonempty :=
    ⟨isLegal_anti h.1 h.2, antitranspose_nonempty_iff.mpr h.2⟩
  have ht := h.isPhases_anti hph
  have hwt : x ≤ ω.anti.widthZ := by rwa [widthZ_anti]
  have hxj : 0 ≤ ω.period + x := by omega
  have huj : ω.period + x ≤ (SkewGluing.span ω.E : ℤ) := by omega
  cases hc : ω.case with
  | a => simpa only [upperRowChange, upperColChange, hc] using marked_comparison_a h hc hph h₀ h₁
  | b =>
    have hz : ω.anti.case = .a := by simp [MarkedInner.anti, AttachCase.anti, hc]
    obtain ⟨f, g⟩ := marked_comparison_a hA hz ht h₀ hwt
    rw [anti_E, period_anti, Xw_antitranspose h.1.1.1 hxj huj,
      Xw_antitranspose h.1.1.1 h₀ (by omega)] at f
    rw [anti_E, period_anti, Yw_antitranspose h.1.1.1 hxj huj,
      Yw_antitranspose h.1.1.1 h₀ (by omega)] at g
    simp only [upperRowChange, upperColChange]
    exact ⟨by omega, by omega⟩
  | c =>
    have hz : ω.anti.case = .d := by simp [MarkedInner.anti, AttachCase.anti, hc]
    obtain ⟨f, g⟩ := marked_comparison_d hA hz ht h₀ hwt
    rw [anti_E, period_anti, Xw_antitranspose h.1.1.1 hxj huj,
      Xw_antitranspose h.1.1.1 h₀ (by omega)] at f
    rw [anti_E, period_anti, Yw_antitranspose h.1.1.1 hxj huj,
      Yw_antitranspose h.1.1.1 h₀ (by omega)] at g
    simp only [upperRowChange, upperColChange]
    exact ⟨by omega, by omega⟩
  | d => simpa only [upperRowChange, upperColChange, hc] using marked_comparison_d h hc hph h₀ h₁

/-- The forward difference of a closed word at spacing `q`. -/
def step (q : ℤ) (f : ℤ → ℤ) (x : ℤ) : ℤ := f (x + q) - f x

private theorem step_seat (q a x : ℤ) :
    step q (seat a) x = seat (a - q) x - seat a x := by
  unfold step seat
  simp only [show x + q = a ↔ x = a - q by omega]

private theorem single_contact_cannot_spike {q a b c : ℤ}
    (ha : 0 ≤ a ∧ a < q) (hb : 0 ≤ b ∧ b < q)
    (h₁ : step q (seat c) a = -1) (h₂ : step q (seat c) b = 1) : False := by
  rw [step_seat] at h₁ h₂
  unfold seat at h₁ h₂
  split_ifs at h₁ h₂ <;> omega

private theorem two_contacts_from_spike {q a b s t : ℤ}
    (ha : 0 ≤ a ∧ a < q) (hb : 0 ≤ b ∧ b < q) (hst : t < s)
    (h₁ : step q (fun x => seat s x + seat t x) a = -1)
    (h₂ : step q (fun x => seat s x + seat t x) b = 1) :
    t = a ∧ s = q + b := by
  have decomp (x : ℤ) : step q (fun z => seat s z + seat t z) x =
      step q (seat s) x + step q (seat t) x := by unfold step; ring
  have hl : a = s ∨ a = t := by
    rw [decomp, step_seat, step_seat] at h₁
    unfold seat at h₁
    split_ifs at h₁ <;> omega
  have hr : b + q = s ∨ b + q = t := by
    rw [decomp, step_seat, step_seat] at h₂
    unfold seat at h₂
    split_ifs at h₂ <;> omega
  omega

/-- An opposite-sign row spike pair, including endpoint positions, forces both case-(c) contacts. -/
theorem upper_row_spike_forces_contacts {ω : MarkedInner} (hω : ω.IsLegalNonempty)
    {s t q d a b : ℤ} (hph : ω.IsPhases s t)
    (hd₀ : d < q) (hd₁ : q + d ≤ ω.widthZ) (ha : 0 ≤ a ∧ a ≤ d) (hb : 0 ≤ b ∧ b ≤ d)
    (_hne : a ≠ b)
    (h₁ : step q (fun x => Xw ω.E (ω.period + x) - Xw ω.E x) a = -1)
    (h₂ : step q (fun x => Xw ω.E (ω.period + x) - Xw ω.E x) b = 1) :
    ω.case = .c ∧ t = a ∧ s = q + b := by
  have hvalue (x : ℤ) (hx : 0 ≤ x ∧ x ≤ d) :
      step q (fun y => Xw ω.E (ω.period + y) - Xw ω.E y) x =
        step q (upperRowChange ω.case s t) x := by
    dsimp only [step]
    rw [(actual_mark_comparison hω hph (x := x + q) (by omega) (by omega)).1,
      (actual_mark_comparison hω hph (x := x) hx.1 (by omega)).1]
  rw [hvalue a ha] at h₁
  rw [hvalue b hb] at h₂
  have ha' : 0 ≤ a ∧ a < q := ⟨ha.1, by omega⟩
  have hb' : 0 ≤ b ∧ b < q := ⟨hb.1, by omega⟩
  cases hc : ω.case with
  | a =>
    rw [hc] at h₁ h₂
    exact (single_contact_cannot_spike (c := s) ha' hb' h₁ h₂).elim
  | b =>
    rw [hc] at h₁ h₂
    exact (single_contact_cannot_spike (c := t) ha' hb' h₁ h₂).elim
  | c =>
    rw [hc] at h₁ h₂
    exact ⟨rfl, two_contacts_from_spike ha' hb' (hω.phases_lt (Or.inl hc) hph) h₁ h₂⟩
  | d => simp [hc, upperRowChange, step] at h₁

/-- The sign-reversed column pair likewise forces a case-(d) upper mark and
both of its actual contacts. -/
theorem upper_col_spike_forces_contacts {ω : MarkedInner} (hω : ω.IsLegalNonempty)
    {s t q d a b : ℤ} (hph : ω.IsPhases s t)
    (hd₀ : d < q) (hd₁ : q + d ≤ ω.widthZ) (ha : 0 ≤ a ∧ a ≤ d) (hb : 0 ≤ b ∧ b ≤ d)
    (_hne : a ≠ b)
    (h₁ : step q (fun x => Yw ω.E (ω.period + x) - Yw ω.E x) a = 1)
    (h₂ : step q (fun x => Yw ω.E (ω.period + x) - Yw ω.E x) b = -1) :
    ω.case = .d ∧ t = a ∧ s = q + b := by
  have hvalue (x : ℤ) (hx : 0 ≤ x ∧ x ≤ d) :
      step q (fun y => Yw ω.E (ω.period + y) - Yw ω.E y) x =
        step q (upperColChange ω.case s t) x := by
    dsimp only [step]
    rw [(actual_mark_comparison hω hph (x := x + q) (by omega) (by omega)).2,
      (actual_mark_comparison hω hph (x := x) hx.1 (by omega)).2]
  rw [hvalue a ha] at h₁
  rw [hvalue b hb] at h₂
  have ha' : 0 ≤ a ∧ a < q := ⟨ha.1, by omega⟩
  have hb' : 0 ≤ b ∧ b < q := ⟨hb.1, by omega⟩
  have neg_step (f : ℤ → ℤ) (x : ℤ) : step q (fun z => -f z) x = -(step q f x) := by
    unfold step
    ring
  cases hc : ω.case with
  | a =>
    rw [hc] at h₁ h₂
    change step q (fun z => -seat t z) a = 1 at h₁
    change step q (fun z => -seat t z) b = -1 at h₂
    rw [neg_step] at h₁ h₂
    exact (single_contact_cannot_spike ha' hb' (by omega : step q (seat t) a = -1)
      (by omega : step q (seat t) b = 1)).elim
  | b =>
    rw [hc] at h₁ h₂
    change step q (fun z => -seat s z) a = 1 at h₁
    change step q (fun z => -seat s z) b = -1 at h₂
    rw [neg_step] at h₁ h₂
    exact (single_contact_cannot_spike ha' hb' (by omega : step q (seat s) a = -1)
      (by omega : step q (seat s) b = 1)).elim
  | c =>
    simp only [hc, upperColChange, step, sub_self] at h₁
    omega
  | d =>
    rw [hc] at h₁ h₂
    change step q (fun z => -(seat s z + seat t z)) a = 1 at h₁
    change step q (fun z => -(seat s z + seat t z)) b = -1 at h₂
    rw [neg_step] at h₁ h₂
    exact ⟨rfl, two_contacts_from_spike ha' hb' (hω.phases_lt (Or.inr hc) hph)
      (by omega : step q (fun z => seat s z + seat t z) a = -1)
      (by omega : step q (fun z => seat s z + seat t z) b = 1)⟩

private theorem natPos_in_closed_residue {q M u j a : ℤ}
    (hq : 0 < q) (_hM : 1 ≤ M) (hj : 0 ≤ j ∧ j ≤ M) (ha : 0 ≤ a ∧ a < q)
    (hk : j * q + a ≤ M * q + u) (hu : 0 ≤ u ∧ u < q) :
    natPos q M (j * q + a) = a ∨
      (a ≤ u ∧ natPos q M (j * q + a) = q + a) := by
  by_cases haz : a = 0
  · subst a
    by_cases hjz : j = 0
    · subst j
      left
      simp [natPos]
    · have hjp : 0 < j := by omega
      have hprod : 0 < j * q := mul_pos hjp hq
      have hdiv : (j * q + 0 - 1) / q = j - 1 := by
        apply ediv_eq_of_bounds hq
        · have he : (j - 1) * q = j * q - q := by ring
          rw [he]; omega
        · rw [show j - 1 + 1 = j by ring]; omega
      right
      refine ⟨hu.1, ?_⟩
      unfold natPos
      rw [ite_eq_right (by omega), hdiv, min_eq_left (by omega)]
      ring
  · have hprod : 0 ≤ j * q := mul_nonneg hj.1 hq.le
    have hdiv : (j * q + a - 1) / q = j := by
      apply ediv_eq_of_bounds hq (by omega)
      rw [show (j + 1) * q = j * q + q by ring]
      omega
    unfold natPos
    rw [ite_eq_right (by omega), hdiv]
    by_cases hJ : j ≤ M - 1
    · left
      rw [min_eq_left hJ]
      ring
    · have he : j = M := by omega
      subst j
      right
      rw [min_eq_right (by omega)]
      exact ⟨by omega, by ring⟩

/-- At nonport residues the actual closed composite words equal the native lower words. -/
theorem nonport_closed_words {η : MarkedInner} (hη : η.IsLegal)
    {A : Diagram} (hA : IsConnectedSkew A) (hq : 2 ≤ η.period)
    {s t : ℤ} (hph : η.HasPhases s t) {j a : ℤ}
    (hj : 0 ≤ j ∧ j ≤ (SkewGluing.span A : ℤ))
    (ha : 0 ≤ a ∧ a < η.period)
    (hk : j * η.period + a ≤ (SkewGluing.span (η.compose A) : ℤ)) :
    (a ∉ holesB η.case s t → Xw (η.compose A) (j * η.period + a) = Xw η.E a) ∧
      (a ∉ holesA η.case s t → Yw (η.compose A) (j * η.period + a) = Yw η.E a) := by
  have hq' : 0 < η.period := by omega
  have hu : 0 ≤ η.widthZ := Int.natCast_nonneg _
  have huq : η.widthZ < η.period := hη.2.2.1.2
  have hspan := MarkedInner.span_compose_Z hη hA
  have hmod : (j * η.period + a) % η.period = a := by
    rw [add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt ha.1 ha.2]
  have hh := hη.compose_native hph hq hA _ (by have := mul_nonneg hj.1 hq'.le; omega) hk
  rw [hmod] at hh
  rcases natPos_in_closed_residue hq' (span_pos hA) hj ha (by rwa [← hspan]) ⟨hu, huq⟩
    with hn | ⟨hau, hn⟩
  · simpa only [hn] using hh
  rw [hn] at hh
  rcases hph with ⟨hW, rfl, rfl⟩ | ⟨hW, hph⟩
  · have hEmpty : η.IsLegalEmpty := ⟨hη, hW⟩
    have hz := hEmpty.width_zero
    have hza : a = 0 := by omega
    subst a
    simp [holesA, holesB, hEmpty.case_a]
  · have hη' : η.IsLegalNonempty := ⟨hη, hW⟩
    have hΔ := actual_mark_comparison hη' hph ha.1 hau
    have hX (h : a ∉ holesB η.case s t) : upperRowChange η.case s t a = 0 := by
      cases hC : η.case <;> simp [hC, holesB, upperRowChange, seat] at h ⊢ <;> omega
    have hY (h : a ∉ holesA η.case s t) : upperColChange η.case s t a = 0 := by
      cases hC : η.case <;> simp [hC, holesA, upperColChange, seat] at h ⊢ <;> omega
    exact ⟨fun h => (hh.1 h).trans (sub_eq_zero.mp (by rw [hΔ.1, hX h])),
      fun h => (hh.2 h).trans (sub_eq_zero.mp (by rw [hΔ.2, hY h]))⟩

private theorem lower_step_a {η : MarkedInner} (hη : η.IsLegal) (hc : η.case = .a)
    {A : Diagram} (hA : IsConnectedSkew A) (hq : 2 ≤ η.period)
    {s t : ℤ} (hph : η.HasPhases s t) {j a : ℤ} (hj : 0 ≤ j)
    (hj' : j + 1 ≤ (SkewGluing.span A : ℤ))
    (ha : 0 ≤ a ∧ a < η.period)
    (hwin : (j + 1) * η.period + a ≤ (SkewGluing.span (η.compose A) : ℤ)) :
    step η.period (Xw (η.compose A)) (j * η.period + a) =
      (Xw A (j + 1) - Xw A j) * seat s a ∧
    step η.period (Yw (η.compose A)) (j * η.period + a) =
      (Yw A (j + 1) - Yw A j) * seat t a := by
  have hwin₀ : j * η.period + a ≤ (SkewGluing.span (η.compose A) : ℤ) := by
    have he : (j + 1) * η.period = j * η.period + η.period := by ring
    omega
  have hn₀ := nonport_closed_words hη hA hq hph ⟨hj, by omega⟩ ha hwin₀
  have hn₁ := nonport_closed_words hη hA hq hph ⟨by omega, hj'⟩ ha hwin
  have hp₀ := hη.compose_ports hph hA j hj (by omega)
  have hp₁ := hη.compose_ports hph hA (j + 1) (by omega) hj'
  simp only [portDecode, hc, Prod.mk.injEq] at hp₀ hp₁
  unfold step
  rw [show j * η.period + a + η.period = (j + 1) * η.period + a by ring]
  constructor
  · by_cases hs : a = s
    · subst a; rw [hp₀.1, hp₁.1, seat, ite_eq_left rfl, mul_one]
    · have hh : a ∉ holesB η.case s t := by simp [hc, holesB, hs]
      rw [hn₀.1 hh, hn₁.1 hh, sub_self, seat, ite_eq_right hs, mul_zero]
  · by_cases ht : a = t
    · subst a; rw [hp₀.2, hp₁.2, seat, ite_eq_left rfl, mul_one]
    · have hh : a ∉ holesA η.case s t := by simp [hc, holesA, ht]
      rw [hn₀.2 hh, hn₁.2 hh, sub_self, seat, ite_eq_right ht, mul_zero]

private theorem lower_step_d {η : MarkedInner} (hη : η.IsLegal) (hc : η.case = .d)
    {A : Diagram} (hA : IsConnectedSkew A) (hq : 2 ≤ η.period)
    {s t : ℤ} (hph : η.HasPhases s t) (hst : t < s) {j a : ℤ} (hj : 0 ≤ j)
    (hj' : j + 1 ≤ (SkewGluing.span A : ℤ))
    (ha : 0 ≤ a ∧ a < η.period)
    (hwin : (j + 1) * η.period + a ≤ (SkewGluing.span (η.compose A) : ℤ)) :
    step η.period (Xw (η.compose A)) (j * η.period + a) = 0 ∧
    step η.period (Yw (η.compose A)) (j * η.period + a) =
      (Yw A (j + 1) - Yw A j) * seat t a - (Xw A (j + 1) - Xw A j) * seat s a := by
  have hwin₀ : j * η.period + a ≤ (SkewGluing.span (η.compose A) : ℤ) := by
    have he : (j + 1) * η.period = j * η.period + η.period := by ring
    omega
  have hn₀ := nonport_closed_words hη hA hq hph ⟨hj, by omega⟩ ha hwin₀
  have hn₁ := nonport_closed_words hη hA hq hph ⟨by omega, hj'⟩ ha hwin
  have hp₀ := hη.compose_ports hph hA j hj (by omega)
  have hp₁ := hη.compose_ports hph hA (j + 1) (by omega) hj'
  simp only [portDecode, hc, Prod.mk.injEq] at hp₀ hp₁
  unfold step
  rw [show j * η.period + a + η.period = (j + 1) * η.period + a by ring]
  have hX : a ∉ holesB η.case s t := by simp [hc, holesB]
  refine ⟨by rw [hn₀.1 hX, hn₁.1 hX, sub_self], ?_⟩
  by_cases hs : a = s
  · subst a
    have hn : s ≠ t := by omega
    simp only [seat, hn, ite_false, ite_true, mul_zero, mul_one, zero_sub]
    omega
  · by_cases ht : a = t
    · subst a
      simp only [seat, hs, ite_false, ite_true, mul_zero, mul_one, sub_zero]
      rw [hp₀.2, hp₁.2]
    · have hY : a ∉ holesA η.case s t := by simp [hc, holesA, hs, ht]
      rw [hn₀.2 hY, hn₁.2 hY, sub_self]
      simp only [seat, hs, ht, ite_false, mul_zero, sub_self]

private theorem closed_words_translate {D : Diagram} (hD : IsConnectedSkew D)
    (v : ℤ × ℤ) {k : ℤ} (h₀ : 0 ≤ k) (h₁ : k ≤ (SkewGluing.span D : ℤ)) :
    Xw (SkewGluing.translate v D) k = Xw D k ∧
      Yw (SkewGluing.translate v D) k = Yw D k := by
  have hs : SkewGluing.span (SkewGluing.translate v D) = SkewGluing.span D := span_translate v
  by_cases hzero : k = 0
  · subst k
    exact ⟨(Xw_zero _).trans (Xw_zero _).symm, (Yw_zero _).trans (Yw_zero _).symm⟩
  by_cases htop : k = (SkewGluing.span D : ℤ)
  · have htop' : k = (SkewGluing.span (SkewGluing.translate v D) : ℤ) := by rwa [hs]
    constructor
    · rw [htop', Xw_span (span_pos (isConnectedSkew_translate v hD)), hs,
        Xw_span (span_pos hD)]
    · rw [htop', Yw_span (span_pos (isConnectedSkew_translate v hD)), hs,
        Yw_span (span_pos hD)]
  · constructor
    · rw [Xw_of_mem (by omega) (by omega), Xw_of_mem (by omega) (by omega)]
      exact wordB_translate hD v (by omega) (by omega)
    · rw [Yw_of_mem (by omega) (by omega), Yw_of_mem (by omega) (by omega)]
      exact wordA_translate hD v (by omega) (by omega)

private theorem band_words_change {ω η : MarkedInner} (hω : ω.IsLegal) (hη : η.IsLegal)
    {A : Diagram} (hA : IsConnectedSkew A) {v : ℤ × ℤ}
    (hE : ω.E = SkewGluing.translate v (η.compose A)) {d x : ℤ}
    (hw : ω.widthZ = η.period + d) (hx : 0 ≤ x ∧ x ≤ d) :
    step η.period (fun z => Xw ω.E (ω.period + z) - Xw ω.E z) x =
      step η.period (Xw (η.compose A)) (ω.period + x) -
        step η.period (Xw (η.compose A)) x ∧
    step η.period (fun z => Yw ω.E (ω.period + z) - Yw ω.E z) x =
      step η.period (Yw (η.compose A)) (ω.period + x) -
        step η.period (Yw (η.compose A)) x := by
  have hC := hη.isConnectedSkew_compose hA
  have hS : (SkewGluing.span ω.E : ℤ) = ω.period + ω.widthZ := hω.1.span_eq
  have hSC : SkewGluing.span ω.E = SkewGluing.span (η.compose A) := by rw [hE, span_translate]
  rw [hSC] at hS
  have hp := hω.period_pos
  have hq := hη.period_pos
  have ht (z : ℤ) (h₀ : 0 ≤ z) (h₁ : z ≤ (SkewGluing.span (η.compose A) : ℤ)) :
      Xw ω.E z = Xw (η.compose A) z ∧ Yw ω.E z = Yw (η.compose A) z := by
    rw [hE]
    exact closed_words_translate hC v h₀ h₁
  obtain ⟨hX₀, hY₀⟩ := ht x hx.1 (by omega)
  obtain ⟨hX₁, hY₁⟩ := ht (x + η.period) (by omega) (by omega)
  obtain ⟨hX₂, hY₂⟩ := ht (ω.period + x) (by omega) (by omega)
  obtain ⟨hX₃, hY₃⟩ := ht (ω.period + (x + η.period)) (by omega) (by omega)
  dsimp only [step]
  rw [hX₀, hY₀, hX₁, hY₁, hX₂, hY₂, hX₃, hY₃,
    show ω.period + x + η.period = ω.period + (x + η.period) by ring]
  constructor <;> ring

private theorem upper_band_seats {p q M u d x : ℤ}
    (_hQ : 2 ≤ q) (hM : 2 ≤ M) (hu : 0 ≤ u) (hd : d ≤ q - 2)
    (hx : 0 ≤ x ∧ x ≤ d) (hdu : u < d) (hN : p + (q + d) = M * q + u) :
    let v := d - u
    let j := if x < v then M - 2 else M - 1
    let a := if x < v then q + x - v else x - v
    p + x = j * q + a ∧ (0 ≤ j ∧ j + 1 ≤ M) ∧ (0 ≤ a ∧ a < q) ∧
      (j + 1) * q + a ≤ M * q + u ∧ (x < v → u < a) := by
  dsimp
  by_cases h : x < d - u
  · simp only [ite_eq_left h]
    have he₁ : (M - 2) * q = M * q - 2 * q := by ring
    have he₂ : (M - 2 + 1) * q = M * q - q := by ring
    rw [he₁, he₂]
    omega
  · simp only [ite_eq_right h]
    have he₁ : (M - 1) * q = M * q - q := by ring
    rw [he₁, sub_add_cancel]
    omega

/-- The two full `q`-differences in the ordinary (including EMPTY) lower
reading (`a26admit:ordinary-spikes`). The positions at the two ends of the
comparison interval are part of the statement. -/
theorem actual_ordinary_spike_formula {ω η : MarkedInner}
    (hω : ω.IsLegal) (hη : η.IsLegal) (hc : η.case = .a)
    {A : Diagram} (hA : IsConnectedSkew A) (hM : (2 : ℤ) ≤ SkewGluing.span A)
    {v : ℤ × ℤ} (hE : ω.E = SkewGluing.translate v (η.compose A))
    {s t d l r : ℤ} (hph : η.HasPhases s t)
    (hs : 0 ≤ s ∧ s ≤ η.widthZ) (ht : 0 ≤ t ∧ t ≤ η.widthZ)
    (hw : ω.widthZ = η.period + d) (hdu : η.widthZ < d) (hd : d ≤ η.period - 2)
    (hL : Xw A 1 = l ∧ Yw A 1 = l)
    (hR : Xw A ((SkewGluing.span A : ℤ) - 1) = r ∧
      Yw A ((SkewGluing.span A : ℤ) - 1) = r)
    {x : ℤ} (hx : 0 ≤ x ∧ x ≤ d) :
    let b := d - η.widthZ
    step η.period (fun z => Xw ω.E (ω.period + z) - Xw ω.E z) x =
      (1 - r) * seat (s + b) x - l * seat s x ∧
    step η.period (fun z => Yw ω.E (ω.period + z) - Yw ω.E z) x =
      (1 - l) * seat t x - r * seat (t + b) x := by
  have hC := MarkedInner.span_compose_Z hη hA
  have hN : (SkewGluing.span ω.E : ℤ) = ω.period + ω.widthZ := hω.1.span_eq
  have hSC : SkewGluing.span ω.E = SkewGluing.span (η.compose A) := by rw [hE, span_translate]
  rw [hSC, hC, hw] at hN
  have hu : 0 ≤ η.widthZ := Int.natCast_nonneg _
  have hq : 2 ≤ η.period := by omega
  have hLwin : (0 + 1) * η.period + x ≤ (SkewGluing.span (η.compose A) : ℤ) := by
    rw [hC, zero_add, one_mul]
    have hm := mul_le_mul_of_nonneg_right hM (show 0 ≤ η.period by omega)
    omega
  have hlow := lower_step_a hη hc hA hq hph (j := 0) (a := x)
    (by omega) (by omega) ⟨hx.1, by omega⟩ hLwin
  simp only [zero_mul, zero_add, Xw_zero, Yw_zero, hL.1, hL.2, sub_zero] at hlow
  have hchange := band_words_change hω hη hA hE hw hx
  obtain ⟨he, hj, ha, hlast, htail⟩ := upper_band_seats hq hM hu hd hx hdu hN.symm
  dsimp only at he hj ha hlast htail ⊢
  rw [hchange.1, hchange.2, hlow.1, hlow.2]
  have hhigh := lower_step_a hη hc hA hq hph hj.1 hj.2 ha (by rwa [hC])
  rw [← he] at hhigh
  have hsign : 1 - l = -(l - 1) := by omega
  by_cases hv : x < d - η.widthZ
  · have ha' : η.widthZ < η.period + x - (d - η.widthZ) := by
      simpa only [hv, ite_true] using htail hv
    have hns : x ≠ s + (d - η.widthZ) := by omega
    have hnt : x ≠ t + (d - η.widthZ) := by omega
    simp only [hv, ite_true, seat, show η.period + x - (d - η.widthZ) ≠ s by omega,
      show η.period + x - (d - η.widthZ) ≠ t by omega, ite_false, mul_zero] at hhigh
    rw [hhigh.1, hhigh.2]
    constructor
    · simp only [seat, hns, ite_false, mul_zero]
    · simp only [seat, hnt, ite_false, mul_zero, zero_sub, sub_zero, hsign, neg_mul]
  · simp only [hv, ite_false, sub_add_cancel, hR.1, hR.2,
      Xw_span (span_pos hA), Yw_span (span_pos hA)] at hhigh
    rw [hhigh.1, hhigh.2]
    have hshift (a : ℤ) : seat a (x - (d - η.widthZ)) = seat (a + (d - η.widthZ)) x := by
      simp only [seat, show x - (d - η.widthZ) = a ↔ x = a + (d - η.widthZ) by omega]
    constructor
    · rw [hshift]
    · rw [hshift t]; ring

/-- The actual mixed lower reading has no row spike; its two column terms
are the direct and complemented ports of the complete compiler
(`a26admit:mixed-spikes`). -/
theorem actual_mixed_spike_formula_d {ω η : MarkedInner}
    (hω : ω.IsLegal) (hη : η.IsLegal) (hc : η.case = .d)
    {A : Diagram} (hA : IsConnectedSkew A) (hM : (2 : ℤ) ≤ SkewGluing.span A)
    {v : ℤ × ℤ} (hE : ω.E = SkewGluing.translate v (η.compose A))
    {s t d l r : ℤ} (hph : η.HasPhases s t)
    (hs : 0 ≤ s ∧ s ≤ η.widthZ) (ht : 0 ≤ t ∧ t ≤ η.widthZ) (hst : t < s)
    (hw : ω.widthZ = η.period + d) (hdu : η.widthZ < d) (hd : d ≤ η.period - 2)
    (hL : Xw A 1 = l ∧ Yw A 1 = l)
    (hR : Xw A ((SkewGluing.span A : ℤ) - 1) = r ∧
      Yw A ((SkewGluing.span A : ℤ) - 1) = r)
    {x : ℤ} (hx : 0 ≤ x ∧ x ≤ d) :
    let b := d - η.widthZ
    step η.period (fun z => Xw ω.E (ω.period + z) - Xw ω.E z) x = 0 ∧
    step η.period (fun z => Yw ω.E (ω.period + z) - Yw ω.E z) x =
      (1 - l) * seat t x + l * seat s x - r * seat (t + b) x - (1 - r) * seat (s + b) x := by
  have hC := MarkedInner.span_compose_Z hη hA
  have hN : (SkewGluing.span ω.E : ℤ) = ω.period + ω.widthZ := hω.1.span_eq
  have hSC : SkewGluing.span ω.E = SkewGluing.span (η.compose A) := by rw [hE, span_translate]
  rw [hSC, hC, hw] at hN
  have hu : 0 ≤ η.widthZ := Int.natCast_nonneg _
  have hq : 2 ≤ η.period := by omega
  have hLwin : (0 + 1) * η.period + x ≤ (SkewGluing.span (η.compose A) : ℤ) := by
    rw [hC, zero_add, one_mul]
    have hm := mul_le_mul_of_nonneg_right hM (show 0 ≤ η.period by omega)
    omega
  have hlow := lower_step_d hη hc hA hq hph hst (j := 0) (a := x)
    (by omega) (by omega) ⟨hx.1, by omega⟩ hLwin
  simp only [zero_mul, zero_add, Xw_zero, Yw_zero, hL.1, hL.2, sub_zero] at hlow
  have hchange := band_words_change hω hη hA hE hw hx
  obtain ⟨he, hj, ha, hlast, htail⟩ := upper_band_seats hq hM hu hd hx hdu hN.symm
  dsimp only at he hj ha hlast htail ⊢
  rw [hchange.1, hchange.2, hlow.1, hlow.2]
  have hhigh := lower_step_d hη hc hA hq hph hst hj.1 hj.2 ha (by rwa [hC])
  rw [← he] at hhigh
  rw [hhigh.1, sub_self]
  refine ⟨rfl, ?_⟩
  by_cases hv : x < d - η.widthZ
  · have ha' : η.widthZ < η.period + x - (d - η.widthZ) := by
      simpa only [hv, ite_true] using htail hv
    have hns : x ≠ s + (d - η.widthZ) := by omega
    have hnt : x ≠ t + (d - η.widthZ) := by omega
    rw [hhigh.2]
    simp only [hv, ite_true, seat, show η.period + x - (d - η.widthZ) ≠ s by omega,
      show η.period + x - (d - η.widthZ) ≠ t by omega, hns, hnt, ite_false, mul_zero]
    ring
  · simp only [hv, ite_false, sub_add_cancel, hR.1, hR.2,
      Xw_span (span_pos hA), Yw_span (span_pos hA)] at hhigh
    rw [hhigh.2]
    unfold seat
    simp only [show x - (d - η.widthZ) = s ↔ x = s + (d - η.widthZ) by omega,
      show x - (d - η.widthZ) = t ↔ x = t + (d - η.widthZ) by omega]
    ring

/-- A fold of the actual lower inner at a period dividing both given periods
reassociates twice through the actual outers. The resulting chart contradicts
the original source minimum, without any inferred chart on a mate. -/
theorem common_divisor_fold_contradicts_source_minimum {F : Diagram} {χ ψ κ : Chart}
    (hχ : χ.IsSourceMinimal F) (hψ : ψ.IsProperLegal) (hψE : ψ.IsChartOf χ.ω.E)
    (hκ : κ.IsProperLegal) (hκE : κ.IsChartOf ψ.ω.E)
    (hq : κ.period ∣ ψ.period) (hp : κ.period ∣ χ.period) : False := by
  have hcast {D : Chart} (hD : D.IsProperLegal) : (D.period.toNat : ℤ) = D.period :=
    hD.period_toNat
  obtain ⟨ξ, _, _, _, hξ, hξE, _, hξper, _, _, _, _⟩ :=
    FoldSupplied.exists_lifted_chart hψ hκ hψE hκE hq
  have hdiv : ξ.period.toNat ∣ χ.period.toNat := by
    rw [hξper]
    rw [← hcast hκ, ← hcast hχ.1] at hp
    exact_mod_cast hp
  exact divisor_exclusion hχ hξ hξE hdiv

private theorem gcd_cycle_const (f : ℤ → ℤ) {p q x y : ℤ} (hq : 0 < q)
    (hx : 0 ≤ x ∧ x < q) (hy : 0 ≤ y ∧ y < q)
    (hxy : x % (Int.gcd p q : ℤ) = y % (Int.gcd p q : ℤ))
    (hedge : ∀ z, 0 ≤ z → z < q → z % (Int.gcd p q : ℤ) = x % (Int.gcd p q : ℤ) →
      f z = f ((p + z) % q)) : f x = f y := by
  let g : ℤ := Int.gcd p q
  have hpg : g ∣ p := Int.gcd_dvd_left p q
  have hqg : g ∣ q := Int.gcd_dvd_right p q
  have hr (n : ℤ) : ((x + n * p) % q) % g = x % g := by
    rw [Int.emod_emod_of_dvd _ hqg]
    apply PeriodWords.emod_eq_of_dvd_sub
    rw [show x + n * p - x = p * n by ring]
    exact dvd_mul_of_dvd_left hpg _
  have hac (n : ℤ) : f ((x + n * p) % q) = f ((x + (n + 1) * p) % q) := by
    have h := hedge ((x + n * p) % q) (Int.emod_nonneg _ hq.ne')
      (Int.emod_lt_of_pos _ hq) (hr n)
    have he : (p + (x + n * p) % q) % q = (x + (n + 1) * p) % q := by
      apply PeriodWords.emod_eq_of_dvd_sub
      rw [show p + (x + n * p) % q - (x + (n + 1) * p) =
        (x + n * p) % q - (x + n * p) by ring]
      exact dvd_sub_comm.mp ⟨(x + n * p) / q, by
        have := Int.mul_ediv_add_emod (x + n * p) q
        omega⟩
    rwa [he] at h
  have hi (n : ℤ) : f x = f ((x + n * p) % q) := by
    induction n using Int.induction_on with
    | zero => simp [Int.emod_eq_of_lt hx.1 hx.2]
    | succ n ih => exact ih.trans (hac n)
    | pred n ih =>
      exact ih.trans (by simpa only [sub_add_cancel] using (hac (-(n : ℤ) - 1)).symm)
  have hxy' : g ∣ y - x := PeriodWords.dvd_sub_of_emod_eq hxy.symm
  obtain ⟨m, hm⟩ := hxy'
  have hg : g = p * Int.gcdA p q + q * Int.gcdB p q := Int.gcd_eq_gcd_ab p q
  have he : (x + (Int.gcdA p q * m) * p) % q = y := by
    rw [← Int.emod_eq_of_lt hy.1 hy.2]
    apply PeriodWords.emod_eq_of_dvd_sub
    refine ⟨-(Int.gcdB p q * m), ?_⟩
    have h : y = x + g * m := by omega
    rw [h, hg]
    ring
  simpa only [he] using hi (Int.gcdA p q * m)

private theorem native_words_at_upper_residue {ω η : MarkedInner} (hω : ω.IsLegal)
    (hη : η.IsLegal) {A : Diagram} (hA : IsConnectedSkew A) (hq : 2 ≤ η.period)
    {v : ℤ × ℤ} (hE : ω.E = SkewGluing.translate v (η.compose A))
    {s t x : ℤ} (hph : η.HasPhases s t) (hx : 0 ≤ x ∧ x < η.period)
    (hw : η.period ≤ ω.widthZ) :
    let r := (ω.period + x) % η.period
    (x ∉ holesB η.case s t → r ∉ holesB η.case s t →
      Xw ω.E x = Xw η.E x ∧ Xw ω.E (ω.period + x) = Xw η.E r) ∧
    (x ∉ holesA η.case s t → r ∉ holesA η.case s t →
      Yw ω.E x = Yw η.E x ∧ Yw ω.E (ω.period + x) = Yw η.E r) := by
  have hq' : 0 < η.period := by omega
  have hp := hω.period_pos
  have hM := span_pos hA
  have hu : 0 ≤ η.widthZ := Int.natCast_nonneg _
  have huq : η.widthZ < η.period := hη.2.2.1.2
  have hS : (SkewGluing.span ω.E : ℤ) = ω.period + ω.widthZ := hω.1.span_eq
  have hSC : SkewGluing.span ω.E = SkewGluing.span (η.compose A) := by rw [hE, span_translate]
  rw [hSC] at hS
  let j := (ω.period + x) / η.period
  let r := (ω.period + x) % η.period
  have hdecomp : ω.period + x = j * η.period + r := by
    dsimp only [j, r]
    simpa only [mul_comm] using (Int.mul_ediv_add_emod (ω.period + x) η.period).symm
  have hr : 0 ≤ r ∧ r < η.period :=
    ⟨Int.emod_nonneg _ hq'.ne', Int.emod_lt_of_pos _ hq'⟩
  have hj : 0 ≤ j ∧ j ≤ (SkewGluing.span A : ℤ) := by
    refine ⟨Int.ediv_nonneg (by omega) hq'.le, ?_⟩
    by_contra! hgt
    have hmul := mul_le_mul_of_nonneg_right (show (SkewGluing.span A : ℤ) + 1 ≤ j by omega)
      hq'.le
    have hC := MarkedInner.span_compose_Z hη hA
    rw [show ((SkewGluing.span A : ℤ) + 1) * η.period =
      (SkewGluing.span A : ℤ) * η.period + η.period by ring] at hmul
    omega
  have hx' : 0 * η.period + x ≤ (SkewGluing.span (η.compose A) : ℤ) := by simp; omega
  have hright : j * η.period + r ≤ (SkewGluing.span (η.compose A) : ℤ) := by omega
  have hleftWords := nonport_closed_words hη hA hq hph (j := 0) ⟨by omega, by omega⟩ hx hx'
  have hrightWords := nonport_closed_words hη hA hq hph hj hr hright
  rw [← hdecomp] at hrightWords
  simp only [zero_mul, zero_add] at hleftWords
  have hL := closed_words_translate (hη.isConnectedSkew_compose hA) v hx.1 (by omega)
  have hR := closed_words_translate (hη.isConnectedSkew_compose hA) v (k := ω.period + x)
    (by omega) (by omega)
  rw [hE]
  exact ⟨fun h₁ h₂ => ⟨hL.1.trans (hleftWords.1 h₁), hR.1.trans (hrightWords.1 h₂)⟩,
    fun h₁ h₂ => ⟨hL.2.trans (hleftWords.2 h₁), hR.2.trans (hrightWords.2 h₂)⟩⟩

/-- On every projected class containing neither a lower port nor an upper
contact, the native row word is constant. The original legal comparison is
used on all representatives of the closed interval `[0,q-1]`. -/
theorem native_row_const_on_undisturbed_class {ω η : MarkedInner}
    (hω : ω.IsLegalNonempty) (hη : η.IsLegal) {A : Diagram} (hA : IsConnectedSkew A)
    (hq : 2 ≤ η.period) (hw : η.period ≤ ω.widthZ) {v : ℤ × ℤ}
    (hE : ω.E = SkewGluing.translate v (η.compose A)) {s t S T x y : ℤ}
    (hlo : η.HasPhases s t) (hhi : ω.IsPhases S T)
    (hx : 0 ≤ x ∧ x < η.period) (hy : 0 ≤ y ∧ y < η.period)
    (hxy : x % (Int.gcd ω.period η.period : ℤ) = y % (Int.gcd ω.period η.period : ℤ))
    (hport : ∀ z ∈ holesB η.case s t,
      z % (Int.gcd ω.period η.period : ℤ) ≠ x % (Int.gcd ω.period η.period : ℤ))
    (hcap : ∀ z, z % (Int.gcd ω.period η.period : ℤ) = x % (Int.gcd ω.period η.period : ℤ) →
      upperRowChange ω.case S T z = 0) : Xw η.E x = Xw η.E y := by
  apply gcd_cycle_const (Xw η.E) (show 0 < η.period by omega) hx hy hxy
  intro z hz h bound
  have he : ((ω.period + z) % η.period) % (Int.gcd ω.period η.period : ℤ) =
      x % (Int.gcd ω.period η.period : ℤ) := by
    rw [Int.emod_emod_of_dvd _ (Int.gcd_dvd_right _ _), ← bound]
    apply PeriodWords.emod_eq_of_dvd_sub
    rw [add_sub_cancel_right]
    exact Int.gcd_dvd_left _ _
  have hn₁ : z ∉ holesB η.case s t := fun hp => hport z hp bound
  have hn₂ : (ω.period + z) % η.period ∉ holesB η.case s t := fun hp => hport _ hp he
  have hn := (native_words_at_upper_residue hω.1 hη hA hq hE hlo ⟨hz, h⟩ hw).1 hn₁ hn₂
  have hc := (actual_mark_comparison hω hhi hz (by omega)).1
  rw [hn.1, hn.2, hcap z bound] at hc
  omega

/-- The corresponding closed cycle assertion for the actual native column
word, with the lower column ports and upper column contacts omitted. -/
theorem native_col_const_on_undisturbed_class {ω η : MarkedInner}
    (hω : ω.IsLegalNonempty) (hη : η.IsLegal) {A : Diagram} (hA : IsConnectedSkew A)
    (hq : 2 ≤ η.period) (hw : η.period ≤ ω.widthZ) {v : ℤ × ℤ}
    (hE : ω.E = SkewGluing.translate v (η.compose A)) {s t S T x y : ℤ}
    (hlo : η.HasPhases s t) (hhi : ω.IsPhases S T)
    (hx : 0 ≤ x ∧ x < η.period) (hy : 0 ≤ y ∧ y < η.period)
    (hxy : x % (Int.gcd ω.period η.period : ℤ) = y % (Int.gcd ω.period η.period : ℤ))
    (hport : ∀ z ∈ holesA η.case s t,
      z % (Int.gcd ω.period η.period : ℤ) ≠ x % (Int.gcd ω.period η.period : ℤ))
    (hcap : ∀ z, z % (Int.gcd ω.period η.period : ℤ) = x % (Int.gcd ω.period η.period : ℤ) →
      upperColChange ω.case S T z = 0) : Yw η.E x = Yw η.E y := by
  apply gcd_cycle_const (Yw η.E) (show 0 < η.period by omega) hx hy hxy
  intro z hz h bound
  have he : ((ω.period + z) % η.period) % (Int.gcd ω.period η.period : ℤ) =
      x % (Int.gcd ω.period η.period : ℤ) := by
    rw [Int.emod_emod_of_dvd _ (Int.gcd_dvd_right _ _), ← bound]
    apply PeriodWords.emod_eq_of_dvd_sub
    rw [add_sub_cancel_right]
    exact Int.gcd_dvd_left _ _
  have hn₁ : z ∉ holesA η.case s t := fun hp => hport z hp bound
  have hn₂ : (ω.period + z) % η.period ∉ holesA η.case s t := fun hp => hport _ hp he
  have hn := (native_words_at_upper_residue hω.1 hη hA hq hE hlo ⟨hz, h⟩ hw).2 hn₁ hn₂
  have hc := (actual_mark_comparison hω hhi hz (by omega)).2
  rw [hn.1, hn.2, hcap z bound] at hc
  omega

/-- For an unequal ordinary lower reading, the original upper mark cannot be
ordinary. Its two actual contacts are the same lower port in the two compared
bands, shifted by the actual positive remainder in the second band. -/
theorem actual_ordinary_unequal_contacts {ω η : MarkedInner} (hω : ω.IsLegalNonempty)
    (hη : η.IsLegal) (hc : η.case = .a) {A : Diagram} (hA : IsConnectedSkew A)
    (hM : (2 : ℤ) ≤ SkewGluing.span A) {v : ℤ × ℤ}
    (hE : ω.E = SkewGluing.translate v (η.compose A))
    {s t S T d l r : ℤ} (hph : η.HasPhases s t) (hphω : ω.IsPhases S T)
    (hs : 0 ≤ s ∧ s ≤ η.widthZ) (ht : 0 ≤ t ∧ t ≤ η.widthZ)
    (hw : ω.widthZ = η.period + d) (hu : η.widthZ < d) (hd : d ≤ η.period - 2)
    (hL : Xw A 1 = l ∧ Yw A 1 = l)
    (hR : Xw A ((SkewGluing.span A : ℤ) - 1) = r ∧
      Yw A ((SkewGluing.span A : ℤ) - 1) = r)
    (hbits : (l = 1 ∧ r = 0) ∨ (l = 0 ∧ r = 1)) :
    (ω.case = .c ∧ T = s ∧ S = η.period + (s + (d - η.widthZ))) ∨
      (ω.case = .d ∧ T = t ∧ S = η.period + (t + (d - η.widthZ))) := by
  have hform (x : ℤ) (hx : 0 ≤ x ∧ x ≤ d) :=
    actual_ordinary_spike_formula hω.1 hη hc hA hM hE hph hs ht hw hu hd hL hR hx
  rcases hbits with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · left
    let b := s + (d - η.widthZ)
    have hb : 0 ≤ b ∧ b ≤ d := by dsimp [b]; omega
    have hne : s ≠ b := by dsimp [b]; omega
    have ha := (hform s ⟨hs.1, by omega⟩).1
    have ha' := (hform b hb).1
    change _ = (1 - r) * seat b s - l * seat s s at ha
    change _ = (1 - r) * seat b b - l * seat s b at ha'
    refine upper_row_spike_forces_contacts hω hphω (by omega) (by omega)
      ⟨hs.1, by omega⟩ hb hne ?_ ?_
    · simpa [hl, hr, seat, hne] using ha
    · simpa [hl, hr, seat, hne.symm] using ha'
  · right
    let b := t + (d - η.widthZ)
    have hb : 0 ≤ b ∧ b ≤ d := by dsimp [b]; omega
    have hne : t ≠ b := by dsimp [b]; omega
    have ha := (hform t ⟨ht.1, by omega⟩).2
    have ha' := (hform b hb).2
    change _ = (1 - l) * seat t t - r * seat b t at ha
    change _ = (1 - l) * seat t b - r * seat b b at ha'
    refine upper_col_spike_forces_contacts hω hphω (by omega) (by omega)
      ⟨ht.1, by omega⟩ hb hne ?_ ?_
    · simpa [hl, hr, seat, hne] using ha
    · simpa [hl, hr, seat, hne.symm] using ha'

/-- For the mixed lower reading (d), the original upper mark is also (d),
and its two contacts are supplied by one and the same actual lower port. -/
theorem actual_mixed_unequal_contacts_d {ω η : MarkedInner} (hω : ω.IsLegalNonempty)
    (hη : η.IsLegal) (hc : η.case = .d) {A : Diagram} (hA : IsConnectedSkew A)
    (hM : (2 : ℤ) ≤ SkewGluing.span A) {v : ℤ × ℤ}
    (hE : ω.E = SkewGluing.translate v (η.compose A))
    {s t S T d l r : ℤ} (hph : η.HasPhases s t) (hphω : ω.IsPhases S T)
    (hs : 0 ≤ s ∧ s ≤ η.widthZ) (ht : 0 ≤ t ∧ t ≤ η.widthZ) (hst : t < s)
    (hw : ω.widthZ = η.period + d) (hu : η.widthZ < d) (hd : d ≤ η.period - 2)
    (hL : Xw A 1 = l ∧ Yw A 1 = l)
    (hR : Xw A ((SkewGluing.span A : ℤ) - 1) = r ∧
      Yw A ((SkewGluing.span A : ℤ) - 1) = r)
    (hbits : (l = 1 ∧ r = 0) ∨ (l = 0 ∧ r = 1)) :
    ω.case = .d ∧ ((T = s ∧ S = η.period + (s + (d - η.widthZ))) ∨
      (T = t ∧ S = η.period + (t + (d - η.widthZ)))) := by
  have hform (x : ℤ) (hx : 0 ≤ x ∧ x ≤ d) :=
    actual_mixed_spike_formula_d hω.1 hη hc hA hM hE hph hs ht hst hw hu hd hL hR hx
  rcases hbits with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · let b := s + (d - η.widthZ)
    have hb : 0 ≤ b ∧ b ≤ d := by dsimp [b]; omega
    have hne : s ≠ b := by dsimp [b]; omega
    have hs' := (hform s ⟨hs.1, by omega⟩).2
    have hb' := (hform b hb).2
    have hp₁ : step η.period (fun z => Yw ω.E (ω.period + z) - Yw ω.E z) s = 1 := by
      simpa [hl, hr, seat, b, show s ≠ s + (d - η.widthZ) by exact hne] using hs'
    have hp₂ : step η.period (fun z => Yw ω.E (ω.period + z) - Yw ω.E z) b = -1 := by
      simpa [hl, hr, seat, show b ≠ s by exact hne.symm, b] using hb'
    obtain ⟨h, hT, hS⟩ := upper_col_spike_forces_contacts hω hphω (by omega) (by omega)
      ⟨hs.1, by omega⟩ hb hne hp₁ hp₂
    exact ⟨h, Or.inl ⟨hT, hS⟩⟩
  · let b := t + (d - η.widthZ)
    have hb : 0 ≤ b ∧ b ≤ d := by dsimp [b]; omega
    have hne : t ≠ b := by dsimp [b]; omega
    have ht' := (hform t ⟨ht.1, by omega⟩).2
    have hb' := (hform b hb).2
    have hp₁ : step η.period (fun z => Yw ω.E (ω.period + z) - Yw ω.E z) t = 1 := by
      simpa [hl, hr, seat, b, show t ≠ t + (d - η.widthZ) by exact hne] using ht'
    have hp₂ : step η.period (fun z => Yw ω.E (ω.period + z) - Yw ω.E z) b = -1 := by
      simpa [hl, hr, seat, show b ≠ t by exact hne.symm, b] using hb'
    obtain ⟨h, hT, hS⟩ := upper_col_spike_forces_contacts hω hphω (by omega) (by omega)
      ⟨ht.1, by omega⟩ hb hne hp₁ hp₂
    exact ⟨h, Or.inr ⟨hT, hS⟩⟩

private theorem marks_width_remainder {ω η : MarkedInner}
    (hω : ω.IsLegal) (hη : η.IsLegal) {A : Diagram} (hA : IsConnectedSkew A)
    {v : ℤ × ℤ} (hE : ω.E = SkewGluing.translate v (η.compose A)) {d : ℤ}
    (hw : ω.widthZ = η.period + d) :
    (Int.gcd ω.period η.period : ℤ) ∣ η.period + (d - η.widthZ) := by
  have hN : (SkewGluing.span ω.E : ℤ) = ω.period + ω.widthZ := hω.1.span_eq
  rw [hE, span_translate, MarkedInner.span_compose_Z hη hA, hw] at hN
  have he : η.period + (d - η.widthZ) = (SkewGluing.span A : ℤ) * η.period - ω.period := by
    omega
  rw [he]
  exact dvd_sub (dvd_mul_of_dvd_right (Int.gcd_dvd_right _ _) _) (Int.gcd_dvd_left _ _)

private theorem fill_class_of_same_membership {S : Finset ℕ} {g q ρ : ℕ}
    (hqg : g ∣ q) (hρ : ρ < g)
    (h : ∀ x y : ℕ, x < q → y < q → x % g = ρ → y % g = ρ → (x ∈ S ↔ y ∈ S)) :
    (∀ j, j < q / g → j * g + ρ ∈ S) ∨ (∀ j, j < q / g → j * g + ρ ∉ S) := by
  have hg : 0 < g := by omega
  have hbound (j : ℕ) (hj : j < q / g) : j * g + ρ < q := by
    have H := Nat.mul_le_mul_right g (show j + 1 ≤ q / g by omega)
    rw [Nat.succ_mul, Nat.div_mul_cancel hqg] at H
    omega
  have hmod (j : ℕ) : (j * g + ρ) % g = ρ := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hρ]
  by_cases hy : ∃ j, j < q / g ∧ j * g + ρ ∈ S
  · obtain ⟨j, hj, hej⟩ := hy
    exact Or.inl fun i hi => (h _ _ (hbound j hj) (hbound i hi) (hmod j) (hmod i)).mp hej
  · exact Or.inr fun i hi he => hy ⟨i, hi, he⟩

private theorem cast_nonnegative_mod {g : ℕ} {x : ℤ} (hx : 0 ≤ x) :
    ((x.toNat % g : ℕ) : ℤ) = x % (g : ℤ) := by
  rw [Int.natCast_mod, Int.toNat_of_nonneg hx]

private theorem gcd_proper_divisor {p q : ℤ} (hq : 0 < q) (hnd : ¬ q.toNat ∣ p.toNat)
    (hp : 0 < p) : Int.gcd p q < q.toNat := by
  have hright : Int.gcd p q ∣ q.toNat := by
    apply Int.natCast_dvd_natCast.mp
    exact (Int.toNat_of_nonneg hq.le).symm ▸ Int.gcd_dvd_right p q
  have hleft : Int.gcd p q ∣ p.toNat := by
    apply Int.natCast_dvd_natCast.mp
    exact (Int.toNat_of_nonneg hp.le).symm ▸ Int.gcd_dvd_left p q
  have hq' : 0 < q.toNat := by omega
  refine lt_of_le_of_ne (Nat.le_of_dvd hq' hright) ?_
  intro he
  exact hnd (he ▸ hleft)

private theorem mixed_unequal_fold_d {χ ψ : Chart} (hχ : χ.IsProperLegal)
    (hψ : ψ.IsProperLegal) (hψE : ψ.IsChartOf χ.ω.E) (hcase : ψ.ω.case = .d)
    (hband₀ : ψ.period ≤ χ.ω.widthZ) (hband₁ : χ.ω.widthZ ≤ 2 * ψ.period - 2)
    (hnd : ¬ ψ.period.toNat ∣ χ.period.toNat)
    (hab : Xw ψ.D 1 ≠ Xw ψ.D ((SkewGluing.span ψ.D : ℤ) - 1)) :
    ∃ κ : Chart, κ.IsProperLegal ∧ κ.IsChartOf ψ.ω.E ∧ κ.ω.W.Nonempty ∧
      κ.period ∣ ψ.period ∧ κ.period ∣ χ.period := by
  let ω := χ.ω
  let η := ψ.ω
  let p := ω.period
  let q := η.period
  let d := ω.widthZ - q
  let g := Int.gcd p q
  have hω := hχ.2.2.2
  have hη := hψ.2.2.2
  have hA := hψ.1
  have hM : (2 : ℤ) ≤ SkewGluing.span ψ.D := by
    exact_mod_cast two_le_span_of_two_le_card hA hψ.2.1
  have hq : 2 ≤ q := by
    have H := hψ.two_le_period
    have hcast := hψ.period_toNat
    change (ψ.period.toNat : ℤ) = q at hcast
    omega
  have hp := hω.period_pos
  have hkw : q ≤ ω.widthZ := hband₀
  have hpos : 0 < ω.widthZ := by omega
  have hnω : ω.IsLegalNonempty := by
    refine ⟨hω, Finset.nonempty_iff_ne_empty.mpr ?_⟩
    intro h
    have hZ := (show ω.IsLegalEmpty from ⟨hω, h⟩).width_zero
    omega
  have hnη : η.IsLegalNonempty := by
    refine ⟨hη, Finset.nonempty_iff_ne_empty.mpr ?_⟩
    intro h
    have hZ := (show η.IsLegalEmpty from ⟨hη, h⟩).case_a
    change η.case = .d at hcase
    rw [hcase] at hZ
    cases hZ
  obtain ⟨s, t, hst⟩ := hnη.exists_phases
  obtain ⟨S, T, hST⟩ := hnω.exists_phases
  have hs : 0 ≤ s ∧ s ≤ η.widthZ := ⟨by have := hst.1; omega, hst.2.1⟩
  have ht : 0 ≤ t ∧ t ≤ η.widthZ := ⟨hst.2.2.1, hst.2.2.2.1.le⟩
  have hlt := hnη.phases_lt (Or.inr hcase) hst
  have hph : η.HasPhases s t := Or.inr ⟨hnη.2, hst⟩
  obtain ⟨v, hv⟩ := show ∃ v, χ.ω.E = SkewGluing.translate v ψ.parent from hψE
  have hE : ω.E = SkewGluing.translate v (η.compose ψ.D) := hv
  have hHeads := two_period_outer_heads hω hη hA hM hE hband₀ hband₁ hnd
  let a := Xw ψ.D 1
  let b := Xw ψ.D ((SkewGluing.span ψ.D : ℤ) - 1)
  change a ≠ b at hab
  have hwu : η.widthZ < d := by
    have hneq : d ≠ η.widthZ := by
      intro he
      have hN : (SkewGluing.span ω.E : ℤ) = p + ω.widthZ := hω.1.span_eq
      rw [hE, span_translate, MarkedInner.span_compose_Z hη hA] at hN
      have hwn : ω.widthZ = q + η.widthZ := by dsimp [d] at he; omega
      rw [hwn] at hN
      have hd : p = q * ((SkewGluing.span ψ.D : ℤ) - 1) := by
        change (SkewGluing.span ψ.D : ℤ) * q + η.widthZ = p + (q + η.widthZ) at hN
        rw [show q * ((SkewGluing.span ψ.D : ℤ) - 1) =
          (SkewGluing.span ψ.D : ℤ) * q - q by ring]
        omega
      apply hnd
      change q.toNat ∣ p.toNat
      have hg : p.toNat = q.toNat * (SkewGluing.span ψ.D - 1) := by
        rw [hd, Int.toNat_mul (by omega) (by omega)]
        congr 1
        omega
      exact ⟨_, hg⟩
    by_contra! he
    have hzero := hHeads.2 (show d < η.widthZ by omega)
    exact hab (hzero.1.trans hzero.2.2.1.symm)
  have ha : a = 0 ∨ a = 1 := Xw_bit hA (by omega) (by omega)
  have hb : b = 0 ∨ b = 1 := Xw_bit hA (by omega) (by omega)
  have hbits : (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) := by omega
  have hw : ω.widthZ = q + d := by dsimp [d]; omega
  have hd' : d ≤ η.period - 2 := by
    change ω.widthZ ≤ 2 * η.period - 2 at hband₁
    change ω.widthZ - η.period ≤ η.period - 2
    omega
  obtain ⟨hupper, hcontact⟩ := actual_mixed_unequal_contacts_d hnω hη hcase hA hM hE hph hST
    hs ht hlt hw hwu hd' ⟨rfl, hHeads.1.1.symm⟩ ⟨rfl, hHeads.1.2.symm⟩ hbits
  have hres : S % (g : ℤ) = T % (g : ℤ) := by
    apply PeriodWords.emod_eq_of_dvd_sub
    have he : S - T = q + (d - η.widthZ) := by
      rcases hcontact with ⟨hT, hS⟩ | ⟨hT, hS⟩
      · change S = q + (s + (d - η.widthZ)) at hS
        omega
      · change S = q + (t + (d - η.widthZ)) at hS
        omega
    rw [he]
    exact marks_width_remainder hω hη hA hE hw
  have hrow {x y : ℤ} (hx : 0 ≤ x ∧ x < q) (hy : 0 ≤ y ∧ y < q)
      (he : x % (g : ℤ) = y % (g : ℤ)) : Xw η.E x = Xw η.E y := by
    apply native_row_const_on_undisturbed_class hnω hη hA hq hkw hE hph hST hx hy he
    · simp [holesB, hcase]
    · simp [upperRowChange, hupper]
  have hcol {x y : ℤ} (hx : 0 ≤ x ∧ x < q) (hy : 0 ≤ y ∧ y < q)
      (he : x % (g : ℤ) = y % (g : ℤ))
      (hxS : x % (g : ℤ) ≠ s % (g : ℤ)) (hxT : x % (g : ℤ) ≠ t % (g : ℤ)) :
      Yw η.E x = Yw η.E y := by
    apply native_col_const_on_undisturbed_class hnω hη hA hq hkw hE hph hST hx hy he
    · intro z hz
      simp only [hcase, holesA, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hxT.symm
      · exact hxS.symm
    · intro z hz
      have hT : T % (g : ℤ) ≠ x % (g : ℤ) := by
        rcases hcontact with ⟨hT, _⟩ | ⟨hT, _⟩
        · rw [hT]; exact hxS.symm
        · rw [hT]; exact hxT.symm
      have hneqT : z ≠ T := fun he => hT (he ▸ hz)
      have hneqS : z ≠ S := fun he => hT (hres.symm.trans (he ▸ hz))
      simp [upperColChange, hupper, seat, hneqT, hneqS]
  have hg₂ : 2 ≤ g := by
    have gq := Int.gcd_pos_of_ne_zero_right p (show q ≠ 0 by omega)
    by_contra! h
    have hg₁ : g = 1 := by dsimp [g]; omega
    have hu : 1 ≤ η.widthZ := hnη.width_pos
    have huq := hnη.width_lt_period
    have hr := hrow (x := 0) (y := η.widthZ) ⟨by omega, by omega⟩ ⟨by omega, huq⟩
      (by simp [hg₁])
    have hspan : (SkewGluing.span η.E : ℤ) = q + η.widthZ := hη.1.span_eq
    rw [Xw_zero, Xw_of_mem hu (by omega)] at hr
    have hhi := (d_caps hnη hcase).1.2.1
    change 0 = wordB η.E η.widthZ at hr
    unfold wordB bitB at hr
    unfold hi at hhi
    rw [show minContent η.E + η.widthZ - 1 = minContent η.E + (η.widthZ - 1) by ring] at hr
    omega
  have hgq' : (g : ℤ) ∣ q := Int.gcd_dvd_right p q
  have hgp' : (g : ℤ) ∣ p := Int.gcd_dvd_left p q
  have hgq : g ∣ q.toNat := by
    rw [← Int.toNat_of_nonneg (show 0 ≤ q by omega)] at hgq'
    exact_mod_cast hgq'
  have hglt := gcd_proper_divisor (q := q) (p := p) (by omega) hnd hp
  have hspan : (SkewGluing.span η.E : ℤ) = q + η.widthZ := hη.1.span_eq
  have hxword (k : ℕ) (hk : k < q.toNat) :
      k ∈ FoldSupplied.mixRowSet η.E q.toNat ↔ Xw η.E (k : ℤ) = 1 := by
    rcases Nat.eq_zero_or_pos k with rfl | hk₀
    · simp [FoldSupplied.mixRowSet, Xw_zero]
    · rw [Xw_of_mem (by omega) (by omega)]
      simp [FoldSupplied.mixRowSet, hk, Nat.one_le_iff_ne_zero.mpr hk₀.ne']
  have hyword (k : ℕ) (hk : k < q.toNat) (hkt : k ≠ t.toNat) :
      k ∈ FoldSupplied.mixColSet η.E q.toNat t.toNat ↔ Yw η.E (k : ℤ) = 1 := by
    rcases Nat.eq_zero_or_pos k with rfl | hk₀
    · simp [FoldSupplied.mixColSet, FoldSupplied.nativeColSet, Yw_zero, hk, hkt]
    · rw [Yw_of_mem (by omega) (by omega)]
      simp [FoldSupplied.mixColSet, FoldSupplied.nativeColSet, hk, hkt, hk₀.ne',
        Nat.one_le_iff_ne_zero.mpr hk₀.ne']
  have hRF : FoldSupplied.FullOrEmptyAll (FoldSupplied.mixRowSet η.E q.toNat) g q.toNat := by
    intro ρ hρ
    apply fill_class_of_same_membership hgq hρ
    intro x y hx hy hxρ hyρ
    have hxy : (x : ℤ) % (g : ℤ) = (y : ℤ) % (g : ℤ) := by
      rw [← Int.natCast_mod, ← Int.natCast_mod, hxρ, hyρ]
    rw [hxword x hx, hxword y hy,
      hrow (x := x) (y := y) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hxy]
  have hCF : FoldSupplied.FullOrEmptyOff2 (FoldSupplied.mixColSet η.E q.toNat t.toNat)
      g q.toNat t.toNat s.toNat := by
    intro ρ hρ hρt hρs
    apply fill_class_of_same_membership hgq hρ
    intro x y hx hy hxρ hyρ
    have hxt : x ≠ t.toNat := by
      intro he
      apply hρt
      simpa only [he] using hxρ.symm
    have hyt : y ≠ t.toNat := by
      intro he
      apply hρt
      simpa only [he] using hyρ.symm
    have hxs' : (x : ℤ) % (g : ℤ) ≠ s % (g : ℤ) := by
      rw [← Int.natCast_mod, hxρ, ← cast_nonnegative_mod hs.1]
      exact_mod_cast hρs
    have hxt' : (x : ℤ) % (g : ℤ) ≠ t % (g : ℤ) := by
      rw [← Int.natCast_mod, hxρ, ← cast_nonnegative_mod ht.1]
      exact_mod_cast hρt
    have hxy : (x : ℤ) % (g : ℤ) = (y : ℤ) % (g : ℤ) := by
      rw [← Int.natCast_mod, ← Int.natCast_mod, hxρ, hyρ]
    rw [hyword x hx hxt, hyword y hy hyt,
      hcol ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hxy hxs' hxt']
  obtain ⟨κ, hκ, hκE, hper, hκcase, _⟩ :=
    FoldSupplied.mixed_fold hη hnη.2 hcase hst hg₂ hgq hglt hRF hCF
  have hκW : κ.ω.W.Nonempty := by
    refine Finset.nonempty_iff_ne_empty.mpr ?_
    intro hempty
    have he := (show κ.ω.IsLegalEmpty from ⟨hκ.2.2.2, hempty⟩).case_a
    rw [hκcase] at he
    cases he
  exact ⟨κ, hκ, hκE, hκW, by rw [hper]; exact hgq', by rw [hper]; exact hgp'⟩

private theorem residue_step (a n p q : ℤ) :
    (p + (a + n * p) % q) % q = (a + (n + 1) * p) % q := by
  apply PeriodWords.emod_eq_of_dvd_sub
  rw [show p + (a + n * p) % q - (a + (n + 1) * p) =
    (a + n * p) % q - (a + n * p) by ring]
  exact dvd_sub_comm.mp ⟨(a + n * p) / q, by
    have := Int.mul_ediv_add_emod (a + n * p) q
    omega⟩

private theorem deleted_port_path (f : ℤ → ℤ) {a p q : ℤ}
    (hq : 0 < q) (_hp : 0 < p) (ha : 0 ≤ a ∧ a < q) (hnd : ¬ q ∣ p)
    (h : ∀ x, 0 ≤ x → x < q → x ≠ a → (p + x) % q ≠ a →
      f x = f ((p + x) % q)) :
    f ((p + a) % q) = f ((a - p) % q) := by
  let g : ℕ := Int.gcd p q
  let k : ℕ := q.toNat / g
  have hgZ : (0 : ℤ) < g := by exact_mod_cast Int.gcd_pos_of_ne_zero_right p hq.ne'
  have hqg : (g : ℤ) ∣ q := Int.gcd_dvd_right p q
  have hpg : (g : ℤ) ∣ p := Int.gcd_dvd_left p q
  have hqgNat : g ∣ q.toNat := by
    apply Int.natCast_dvd_natCast.mp
    rw [Int.toNat_of_nonneg hq.le]
    exact hqg
  have hqEq : q = (g : ℤ) * k := by
    have he : g * k = q.toNat := Nat.mul_div_cancel' hqgNat
    exact (Int.toNat_of_nonneg hq.le).symm.trans (by exact_mod_cast he.symm)
  have hk : 2 ≤ k := by
    by_contra! he
    rcases Nat.eq_zero_or_pos k with hk₀ | hk₁
    · exact hq.ne' (hqEq.trans (by rw [hk₀, Nat.cast_zero, mul_zero]))
    · have hk₁' : k = 1 := Nat.le_antisymm (Nat.le_of_lt_succ he) hk₁
      have he' : q = (g : ℤ) := hqEq.trans (by rw [hk₁', Nat.cast_one, mul_one])
      exact hnd (by rw [he']; exact hpg)
  have hg : (g : ℤ) = p * Int.gcdA p q + q * Int.gcdB p q := Int.gcd_eq_gcd_ab p q
  let R (j : ℤ) := (a + j * p) % q
  have haway (j : ℕ) (hj : 1 ≤ j) (hjk : j < k) : R j ≠ a := by
    intro he
    have hz : q ∣ (j : ℤ) * p := by
      have hm := PeriodWords.dvd_sub_of_emod_eq
        (he.trans (Int.emod_eq_of_lt ha.1 ha.2).symm)
      rwa [show a + (j : ℤ) * p - a = (j : ℤ) * p by ring] at hm
    have hzg : q ∣ (g : ℤ) * (j : ℤ) := by
      rw [hg, add_mul]
      refine dvd_add ?_ ?_
      · rw [show p * Int.gcdA p q * (j : ℤ) = (j : ℤ) * p * Int.gcdA p q by ring]
        exact dvd_mul_of_dvd_left hz _
      · rw [mul_assoc]
        exact dvd_mul_right _ _
    rw [hqEq] at hzg
    have hkj : (k : ℤ) ∣ (j : ℤ) := (mul_dvd_mul_iff_left hgZ.ne').mp hzg
    have := Int.le_of_dvd (show (0 : ℤ) < j by omega) hkj
    omega
  have hpath : ∀ j : ℕ, 1 ≤ j → j < k → f (R 1) = f (R j) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => intro _; rfl
    | succ j hj ih =>
      intro hjk
      have hv := h (R j) (Int.emod_nonneg _ hq.ne') (Int.emod_lt_of_pos _ hq)
        (haway j hj (by omega))
      have he : (p + R j) % q = R (j + 1 : ℕ) := by
        simpa only [R, Nat.cast_succ] using residue_step a (j : ℤ) p q
      rw [he] at hv
      exact (ih (by omega)).trans (hv (haway (j + 1) (by omega) hjk))
  obtain ⟨c, hc⟩ := hpg
  have hlast : R (k - 1 : ℕ) = (a - p) % q := by
    apply PeriodWords.emod_eq_of_dvd_sub
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    refine ⟨c, ?_⟩
    rw [hqEq, hc]
    ring
  have hfirst : R 1 = (p + a) % q := by simp only [R, one_mul, add_comm]
  simpa only [hfirst, hlast] using hpath (k - 1) (by omega) (by omega)

private theorem reversed_port_impossible (f full outer : ℤ → ℤ) {p q M u d a : ℤ}
    (hq : 2 ≤ q) (hp : 0 < p) (hM : 2 ≤ M) (ha : 0 ≤ a ∧ a ≤ u)
    (hdu : u < d) (hd : d ≤ q - 2) (hN : p + (q + d) = M * q + u) (hnd : ¬ q ∣ p)
    (hfree : ∀ x, 0 ≤ x → x < q → full (p + x) = full x)
    (hport : ∀ j, 0 ≤ j → j ≤ M → full (j * q + a) = outer j)
    (hseat : ∀ j x, 0 ≤ j → j ≤ M → 0 ≤ x → x < q → x ≠ a →
      j * q + x ≤ M * q + u → full (j * q + x) = f x)
    (hbits : outer 0 ≠ outer (M - 1)) : False := by
  let v := d - u
  let b := a + v
  have hp' : p = (M - 1) * q - v := by
    rw [show (M - 1) * q = M * q - q by ring]
    dsimp [v]; omega
  have hab : 0 ≤ b ∧ b < q := by dsimp [b, v]; omega
  have hba : b ≠ a := by dsimp [b, v]; omega
  have hright : p + b = (M - 1) * q + a := by rw [hp']; dsimp [b]; ring
  have hq' : 0 < q := by omega
  have hleft (x : ℤ) (hx : 0 ≤ x ∧ x < q) (hn : x ≠ a) : full x = f x := by
    have hmul := mul_le_mul_of_nonneg_right (show (2 : ℤ) ≤ M from hM) hq'.le
    have ht := hseat 0 x (by omega) (by omega) hx.1 hx.2 hn (by nlinarith)
    simpa only [zero_mul, zero_add] using ht
  have hrightNative (x : ℤ) (hx : 0 ≤ x ∧ x < q) (hn : (p + x) % q ≠ a) :
      full (p + x) = f ((p + x) % q) := by
    let j := (p + x) / q
    let r := (p + x) % q
    have hR : p + x = j * q + r := by
      dsimp only [j, r]
      simpa only [mul_comm] using (Int.mul_ediv_add_emod (p + x) q).symm
    have hj : j ≤ M := by
      by_contra! hgt
      have hm := mul_le_mul_of_nonneg_right (show M + 1 ≤ j by omega) hq'.le
      have hr := Int.emod_nonneg (p + x) hq'.ne'
      rw [show (M + 1) * q = M * q + q by ring] at hm
      change 0 ≤ r at hr
      omega
    calc
      full (p + x) = full (j * q + r) := congrArg full hR
      _ = f ((p + x) % q) := hseat j r (Int.ediv_nonneg (by omega) hq'.le) hj
        (Int.emod_nonneg _ hq'.ne') (Int.emod_lt_of_pos _ hq') hn (by omega)
  have ha' : 0 ≤ a ∧ a < q := ⟨ha.1, by omega⟩
  have hfirst : (p + a) % q ≠ a := by
    intro he
    have hh := PeriodWords.dvd_sub_of_emod_eq (he.trans (Int.emod_eq_of_lt ha'.1 ha'.2).symm)
    rw [add_sub_cancel_right] at hh
    exact hnd hh
  have hb : (a - p) % q = b := by
    rw [← Int.emod_eq_of_lt hab.1 hab.2]
    apply PeriodWords.emod_eq_of_dvd_sub
    refine ⟨-(M - 1), ?_⟩
    rw [hp']
    dsimp [b]
    ring
  have hcycle := deleted_port_path f hq' hp ha' hnd
    (fun x hx hxq hn hn' =>
      (hleft x ⟨hx, hxq⟩ hn).symm.trans
        ((hfree x hx hxq).symm.trans (hrightNative x ⟨hx, hxq⟩ hn')))
  rw [hb] at hcycle
  have haPort := hport 0 (by omega) (by omega)
  simp only [zero_mul, zero_add] at haPort
  have hInit : f ((p + a) % q) = outer 0 :=
    (hrightNative a ha' hfirst).symm.trans ((hfree a ha'.1 ha'.2).trans haPort)
  have hTerm : f b = outer (M - 1) := by
    rw [← hleft b hab hba, ← hfree b hab.1 hab.2, hright]
    exact hport _ (by omega) (by omega)
  exact hbits (hInit.symm.trans (hcycle.trans hTerm))

private theorem ordinary_unequal_impossible_a {ω η : MarkedInner}
    (hω : ω.IsLegalNonempty) (hη : η.IsLegal) (hc : η.case = .a)
    {A : Diagram} (hA : IsConnectedSkew A) (hM : (2 : ℤ) ≤ SkewGluing.span A)
    {v : ℤ × ℤ} (hE : ω.E = SkewGluing.translate v (η.compose A))
    {s t S T d l r : ℤ} (hph : η.HasPhases s t) (hphω : ω.IsPhases S T)
    (hs : 0 ≤ s ∧ s ≤ η.widthZ) (ht : 0 ≤ t ∧ t ≤ η.widthZ)
    (hw : ω.widthZ = η.period + d) (hu : η.widthZ < d) (hd : d ≤ η.period - 2)
    (hL : Xw A 1 = l ∧ Yw A 1 = l)
    (hR : Xw A ((SkewGluing.span A : ℤ) - 1) = r ∧
      Yw A ((SkewGluing.span A : ℤ) - 1) = r)
    (hbits : (l = 1 ∧ r = 0) ∨ (l = 0 ∧ r = 1)) (hnd : ¬ η.period ∣ ω.period) : False := by
  have hspan : (SkewGluing.span (η.compose A) : ℤ) =
      (SkewGluing.span A : ℤ) * η.period + η.widthZ :=
    MarkedInner.span_compose_Z hη hA
  have hN : ω.period + (η.period + d) = (SkewGluing.span A : ℤ) * η.period + η.widthZ := by
    rw [← hw, ← hω.span_eq, hE, span_translate, hspan]
  have hq : 2 ≤ η.period := by omega
  have hp : 0 < ω.period := hω.1.period_pos
  have hcomp := hη.isConnectedSkew_compose hA
  have hh (j x : ℤ) (h₀ : 0 ≤ j) (hx : 0 ≤ x)
      (hk : j * η.period + x ≤ (SkewGluing.span A : ℤ) * η.period + η.widthZ) :
      Xw ω.E (j * η.period + x) = Xw (η.compose A) (j * η.period + x) ∧
      Yw ω.E (j * η.period + x) = Yw (η.compose A) (j * η.period + x) := by
    rw [hE]
    exact closed_words_translate hcomp v (by
      have := mul_nonneg h₀ (show 0 ≤ η.period by omega)
      omega) (by rwa [hspan])
  have hport (j : ℤ) (hj₀ : 0 ≤ j) (hj₁ : j ≤ (SkewGluing.span A : ℤ)) :
      Xw ω.E (j * η.period + s) = Xw A j ∧ Yw ω.E (j * η.period + t) = Yw A j := by
    have h := hη.compose_ports hph hA j hj₀ hj₁
    simp only [portDecode, hc, Prod.mk.injEq] at h
    have hj := mul_le_mul_of_nonneg_right hj₁ (show 0 ≤ η.period by omega)
    exact ⟨(hh j s hj₀ hs.1 (by omega)).1.trans h.1, (hh j t hj₀ ht.1 (by omega)).2.trans h.2⟩
  have hseat (j x : ℤ) (hj₀ : 0 ≤ j) (hj₁ : j ≤ (SkewGluing.span A : ℤ))
      (hx₀ : 0 ≤ x) (hx₁ : x < η.period)
      (hhorizon : j * η.period + x ≤ (SkewGluing.span A : ℤ) * η.period + η.widthZ) :
      (x ≠ s → Xw ω.E (j * η.period + x) = Xw η.E x) ∧
      (x ≠ t → Yw ω.E (j * η.period + x) = Yw η.E x) := by
    have hs' := nonport_closed_words hη hA hq hph ⟨hj₀, hj₁⟩ ⟨hx₀, hx₁⟩
      (by rwa [hspan])
    have ht' := hh j x hj₀ hx₀ hhorizon
    exact ⟨fun hn => ht'.1.trans (hs'.1 (by simp [holesB, hc, hn])),
      fun hn => ht'.2.trans (hs'.2 (by simp [holesA, hc, hn]))⟩
  have hform (x : ℤ) (hx : 0 ≤ x ∧ x ≤ d) :=
    actual_ordinary_spike_formula hω.1 hη hc hA hM hE hph hs ht hw hu hd hL hR hx
  rcases hbits with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · let b := s + (d - η.widthZ)
    have hb : 0 ≤ b ∧ b ≤ d := by dsimp [b]; omega
    have hne : s ≠ b := by dsimp [b]; omega
    have ha := (hform s ⟨hs.1, by omega⟩).1
    have ha' := (hform b hb).1
    change _ = (1 - r) * seat b s - l * seat s s at ha
    change _ = (1 - r) * seat b b - l * seat s b at ha'
    have hcase := (upper_row_spike_forces_contacts hω hphω (q := η.period) (d := d)
      (a := s) (b := b) (by omega) hw.ge ⟨hs.1, by omega⟩ hb hne
      (by simpa [hl, hr, seat, hne] using ha) (by simpa [hl, hr, seat, hne.symm] using ha')).1
    apply reversed_port_impossible (Yw η.E) (Yw ω.E) (Yw A) hq hp hM ht hu hd hN hnd
    · intro x hx hxq
      have he := (actual_mark_comparison hω hphω hx (by omega)).2
      rw [hcase, upperColChange] at he
      exact sub_eq_zero.mp he
    · exact fun j hj hj' => (hport j hj hj').2
    · exact fun j x hj hj' hx hx' he hhor => (hseat j x hj hj' hx hx' hhor).2 he
    · rw [Yw_zero, hR.2, hr]
      exact one_ne_zero
  · let b := t + (d - η.widthZ)
    have hb : 0 ≤ b ∧ b ≤ d := by dsimp [b]; omega
    have hne : t ≠ b := by dsimp [b]; omega
    have ha := (hform t ⟨ht.1, by omega⟩).2
    have ha' := (hform b hb).2
    change _ = (1 - l) * seat t t - r * seat b t at ha
    change _ = (1 - l) * seat t b - r * seat b b at ha'
    have hcase := (upper_col_spike_forces_contacts hω hphω (q := η.period) (d := d)
      (a := t) (b := b) (by omega) hw.ge ⟨ht.1, by omega⟩ hb hne
      (by simpa [hl, hr, seat, hne] using ha) (by simpa [hl, hr, seat, hne.symm] using ha')).1
    apply reversed_port_impossible (Xw η.E) (Xw ω.E) (Xw A) hq hp hM hs hu hd hN hnd
    · intro x hx hxq
      have he := (actual_mark_comparison hω hphω hx (by omega)).1
      rw [hcase, upperRowChange] at he
      exact sub_eq_zero.mp he
    · exact fun j hj hj' => (hport j hj hj').1
    · exact fun j x hj hj' hx hx' he hhor => (hseat j x hj hj' hx hx' hhor).1 he
    · rw [Xw_zero, hR.1, hr]
      exact zero_ne_one

private theorem isChartOf_antitranspose {ψ : Chart} {G : Diagram}
    (hψ : ψ.IsProperLegal) (hG : ψ.IsChartOf G) : ψ.at.IsChartOf (antitranspose G) := by
  obtain ⟨v, hv⟩ := hG
  refine ⟨atVec v, ?_⟩
  rw [hv, antitranspose_translate]
  change SkewGluing.translate (atVec v) (antitranspose (ψ.ω.compose ψ.D)) =
    SkewGluing.translate (atVec v) (ψ.ω.anti.compose ψ.D)
  rw [antitranspose_compose_of_isLegal hψ.2.2.2 hψ.1]

private theorem legal_nonempty_of_not_a {η : MarkedInner}
    (hη : η.IsLegal) (hc : η.case ≠ .a) : η.IsLegalNonempty := by
  refine ⟨hη, Finset.nonempty_iff_ne_empty.mpr ?_⟩
  intro h
  exact hc (show η.IsLegalEmpty from ⟨hη, h⟩).case_a

private theorem ordinary_unequal_exit_a {ω η : MarkedInner} (hω : ω.IsLegalNonempty)
    (hη : η.IsLegal) (hc : η.case = .a) {A : Diagram}
    (hA : IsConnectedSkew A) (hM : (2 : ℤ) ≤ SkewGluing.span A)
    {v : ℤ × ℤ} (hE : ω.E = SkewGluing.translate v (η.compose A))
    {d l r : ℤ} (hw : ω.widthZ = η.period + d) (hu : η.widthZ < d)
    (hd : d ≤ η.period - 2) (hnd : ¬ η.period ∣ ω.period)
    (hL : Xw A 1 = l ∧ Yw A 1 = l)
    (hR : Xw A ((SkewGluing.span A : ℤ) - 1) = r ∧
      Yw A ((SkewGluing.span A : ℤ) - 1) = r)
    (hbits : (l = 1 ∧ r = 0) ∨ (l = 0 ∧ r = 1)) : False := by
  obtain ⟨S, T, hST⟩ := hω.exists_phases
  by_cases hW : η.W = ∅
  · have hu₀ : η.widthZ = 0 := (show η.IsLegalEmpty from ⟨hη, hW⟩).width_zero
    exact ordinary_unequal_impossible_a hω hη hc hA hM hE
      (s := 0) (t := 0) (Or.inl ⟨hW, rfl, rfl⟩) hST
      ⟨le_rfl, by omega⟩ ⟨le_rfl, by omega⟩ hw hu hd hL hR hbits hnd
  · have hη' : η.IsLegalNonempty := ⟨hη, Finset.nonempty_iff_ne_empty.mpr hW⟩
    obtain ⟨s, t, hph⟩ := hη'.exists_phases
    exact ordinary_unequal_impossible_a hω hη hc hA hM hE (Or.inr ⟨hη'.2, hph⟩) hST
      ⟨by have := hph.1; omega, hph.2.1⟩ ⟨hph.2.2.1, hph.2.2.2.1.le⟩ hw hu hd
      hL hR hbits hnd

/-- The two actual lower-outer head bits must balance throughout the original
two-period band (`a26admit:unequal-exit`). The ordinary and EMPTY branches use
the fixed word's cycle with just its one actual lower port removed. In the
mixed branch the actual lower fold is carried back through its original
orientation before the source minimum is applied. -/
theorem unequal_mark_exit {F : Diagram} {χ ψ : Chart} (hχ : χ.IsSourceMinimal F)
    (hψ : ψ.IsProperLegal) (hψE : ψ.IsChartOf χ.ω.E)
    (hband₀ : ψ.period ≤ χ.ω.widthZ) (hband₁ : χ.ω.widthZ ≤ 2 * ψ.period - 2)
    (hnd : ¬ ψ.period.toNat ∣ χ.period.toNat) :
    Xw ψ.D 1 = Xw ψ.D ((SkewGluing.span ψ.D : ℤ) - 1) := by
  by_contra hne
  let ω := χ.ω
  let η := ψ.ω
  let q := ψ.period
  let p := χ.period
  let d := ω.widthZ - q
  have hω := hχ.1.2.2.2
  have hη := hψ.2.2.2
  have hA := hψ.1
  have hp : 0 < p := hω.period_pos
  have hq : 0 < q := hη.period_pos
  have hM : (2 : ℤ) ≤ SkewGluing.span ψ.D := by
    exact_mod_cast two_le_span_of_two_le_card hA hψ.2.1
  change q ≤ ω.widthZ at hband₀
  change ω.widthZ ≤ 2 * q - 2 at hband₁
  have hnd' : ¬ q ∣ p := by
    intro hdiv
    apply hnd
    change q.toNat ∣ p.toNat
    apply Int.natCast_dvd_natCast.mp
    rw [Int.toNat_of_nonneg hq.le, Int.toNat_of_nonneg hp.le]
    exact hdiv
  have hω' : ω.IsLegalNonempty := by
    refine ⟨hω, Finset.nonempty_iff_ne_empty.mpr ?_⟩
    intro h
    have hz := (show ω.IsLegalEmpty from ⟨hω, h⟩).width_zero
    omega
  obtain ⟨v, hv⟩ := show ∃ v, χ.ω.E = SkewGluing.translate v ψ.parent from hψE
  have hE : ω.E = SkewGluing.translate v (η.compose ψ.D) := hv
  have hheads := two_period_outer_heads hω hη hA hM hE hband₀ hband₁ hnd
  have hw : ω.widthZ = q + d := by dsimp [d]; omega
  have hd : d ≤ q - 2 := by dsimp [d]; omega
  have hdu : η.widthZ < d := by
    have hneq : d ≠ η.widthZ := by
      intro he
      have hN : (SkewGluing.span ω.E : ℤ) = p + ω.widthZ := hω.1.span_eq
      rw [hE, span_translate, MarkedInner.span_compose_Z hη hA] at hN
      change (SkewGluing.span ψ.D : ℤ) * q + η.widthZ = p + ω.widthZ at hN
      apply hnd'
      refine ⟨(SkewGluing.span ψ.D : ℤ) - 1, ?_⟩
      rw [show q * ((SkewGluing.span ψ.D : ℤ) - 1) =
        (SkewGluing.span ψ.D : ℤ) * q - q by ring]
      omega
    by_contra! h
    have hh := hheads.2 (show d < η.widthZ by omega)
    exact hne (hh.1.trans hh.2.2.1.symm)
  let l := Xw ψ.D 1
  let r := Xw ψ.D ((SkewGluing.span ψ.D : ℤ) - 1)
  have hl : l = 0 ∨ l = 1 := Xw_bit hA (by omega) (by omega)
  have hr : r = 0 ∨ r = 1 := Xw_bit hA (by omega) (by omega)
  change l ≠ r at hne
  have hbits : (l = 1 ∧ r = 0) ∨ (l = 0 ∧ r = 1) := by omega
  have hL : Xw ψ.D 1 = l ∧ Yw ψ.D 1 = l := ⟨rfl, hheads.1.1.symm⟩
  have hR : Xw ψ.D ((SkewGluing.span ψ.D : ℤ) - 1) = r ∧
      Yw ψ.D ((SkewGluing.span ψ.D : ℤ) - 1) = r := ⟨rfl, hheads.1.2.symm⟩
  have hωat : ω.anti.IsLegalNonempty :=
    ⟨isLegal_anti hω hω'.2, antitranspose_nonempty_iff.mpr hω'.2⟩
  have hEat : ω.anti.E = SkewGluing.translate (atVec v) (η.anti.compose ψ.D) := by
    rw [anti_E, hE, antitranspose_translate, antitranspose_compose_of_isLegal hη hA]
  cases hcase : η.case with
  | a =>
    exact ordinary_unequal_exit_a hω' hη hcase hA hM hE hw hdu hd hnd' hL hR hbits
  | b =>
    have hnη : η.IsLegalNonempty := legal_nonempty_of_not_a hη (by simp [hcase])
    have hc : η.anti.case = .a := by simp [MarkedInner.anti, AttachCase.anti, hcase]
    apply ordinary_unequal_exit_a hωat (isLegal_anti hη hnη.2) hc hA hM hEat
      (by rw [widthZ_anti, period_anti]; exact hw) (by rw [widthZ_anti]; exact hdu)
      (by rw [period_anti]; exact hd)
      (by rw [period_anti η, period_anti ω]; change ¬ q ∣ p; exact hnd') hL hR hbits
  | c =>
    have hnη : η.IsLegalNonempty := legal_nonempty_of_not_a hη (by simp [hcase])
    have hcat : ψ.at.ω.case = .d := by
      change η.anti.case = .d
      simp [MarkedInner.anti, AttachCase.anti, hcase]
    have hc₀ : ψ.at.period ≤ χ.at.ω.widthZ := by
      change η.anti.period ≤ ω.anti.widthZ
      rw [period_anti, widthZ_anti]; exact hband₀
    have hc₁ : χ.at.ω.widthZ ≤ 2 * ψ.at.period - 2 := by
      change ω.anti.widthZ ≤ 2 * η.anti.period - 2
      rw [period_anti, widthZ_anti]; exact hband₁
    obtain ⟨κ, hκ, hκE, hκW, hκq, hκp⟩ := mixed_unequal_fold_d
      (hχ.1.at hω'.2) (hψ.at hnη.2) (isChartOf_antitranspose hψ hψE) hcat hc₀ hc₁
      (by simpa only [Chart.at_period] using hnd) hne
    have hκE' := isChartOf_antitranspose hκ hκE
    change κ.at.IsChartOf (antitranspose (antitranspose η.E)) at hκE'
    rw [antitranspose_antitranspose] at hκE'
    exact common_divisor_fold_contradicts_source_minimum hχ hψ hψE (hκ.at hκW) hκE'
      (by simpa only [Chart.at_period] using hκq) (by simpa only [Chart.at_period] using hκp)
  | d =>
    obtain ⟨κ, hκ, hκE, _, hκq, hκp⟩ :=
      mixed_unequal_fold_d hχ.1 hψ hψE hcase hband₀ hband₁ hnd hne
    exact common_divisor_fold_contradicts_source_minimum hχ hψ hψE hκ hκE hκq hκp

end SkewRestorationBash
