/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED from SkewRestorationBash/TerminalNativeDictionary.lean (private `terminal_close_translate`, `terminal_turned_lower_mark`, `terminal_dual_mark_words`)
import SkewRestorationBash.TerminalNativeDictionary
import SkewRestorationBash.Exit.StraightHeadBandWordsBC

/-!
# Straight-column marks: phases and band words

For a mark whose overlap `W` has the words of a straight column (rows `1, …, w`, columns
`0, …, w - 1`) in case `(V,V)`, the ordinary phases are `s = w`, `t = 0`, and the head band reads the
outer's coarse bits through the complemented ports.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction MarkedInner

theorem terminal_close_translate' {D : Diagram} (hD : IsConnectedSkew D)
    (v : ℤ × ℤ) {x : ℤ} (hx : 0 ≤ x) (hx' : x ≤ (span D : ℤ)) :
    Xw (translate v D) x = Xw D x ∧ Yw (translate v D) x = Yw D x := by
  have ht : span (translate v D) = span D := span_translate _
  rcases eq_or_lt_of_le hx with ho | ho
  · subst x
    simp [Xw_zero, Yw_zero]
  rcases eq_or_lt_of_le hx' with h | h
  · subst x
    rw [← ht, Xw_span (span_pos (isConnectedSkew_translate v hD)),
      Yw_span (span_pos (isConnectedSkew_translate v hD)), ht,
      Xw_span (span_pos hD), Yw_span (span_pos hD)]
    exact ⟨rfl, rfl⟩
  rw [Xw_of_mem (P := translate v D) (by omega) (by omega),
    Yw_of_mem (P := translate v D) (by omega) (by omega),
    Xw_of_mem (P := D) (by omega) h, Yw_of_mem (P := D) (by omega) h]
  exact ⟨wordB_translate hD v (by omega) h, wordA_translate hD v (by omega) h⟩

theorem terminal_turned_lower_mark' {ω : MarkedInner} (h : ω.IsLegalNonempty)
    {x : ℤ} (hx : 0 ≤ x) (hx' : x ≤ ω.widthZ) :
    Xw ω.rotate.W (ω.widthZ - x) = Yw ω.W x ∧
      Yw ω.rotate.W (ω.widthZ - x) = Xw ω.W x := by
  have hW := h.nonemptyMark.2.1
  have hr := terminal_closed_words_rotate (isConnectedSkew_translate ω.v hW) hx
    (by rw [span_translate]; exact hx')
  rw [span_translate] at hr
  have ht := terminal_close_translate' hW ω.v hx hx'
  exact ⟨hr.1.trans ht.2, hr.2.trans ht.1⟩

theorem terminal_dual_mark_words' {ω : MarkedInner} (h : ω.IsLegalNonempty)
    {s t x : ℤ} (hphase : ω.IsPhases s t) (hx : 0 ≤ x) (hw : x ≤ ω.widthZ) :
    let V := ω.case = .b ∨ ω.case = .c
    (Xw ω.W x = Xw ω.E (ω.period + x) - (if V ∧ x = t then 1 else 0) ∧
      Yw ω.W x = Yw ω.E (ω.period + x) + (if ¬ V ∧ x = t then 1 else 0)) ∧
    (Xw ω.W x = Xw ω.E x + (if ω.case = .a ∨ ω.case = .c then
      if x = s then 1 else 0 else 0) ∧
      Yw ω.W x = Yw ω.E x - (if ω.case = .b ∨ ω.case = .d then
        if x = s then 1 else 0 else 0)) := by
  intro V
  refine ⟨native_upper_mark_words h hphase hx hw, ?_⟩
  have hs : (span ω.E : ℤ) = ω.period + ω.widthZ := h.1.1.span_eq
  have hE := terminal_closed_words_rotate h.isConnectedSkew_E hx
    (by rw [hs]; have := h.1.period_pos; omega)
  rw [hs] at hE
  have hW := terminal_turned_lower_mark' h hx hw
  have hR := native_upper_mark_words h.rotate (h.isPhases_rotate hphase)
    (k := ω.widthZ - x) (by omega) (by rw [MarkedInner.widthZ_rotate]; omega)
  dsimp only at hR
  rw [MarkedInner.period_rotate, MarkedInner.rotate_E,
    show ω.period + (ω.widthZ - x) = ω.period + ω.widthZ - x by ring,
    hW.1, hW.2, hE.1, hE.2] at hR
  have hEq : ω.widthZ - x = ω.widthZ - s ↔ x = s := by omega
  cases hc : ω.case <;>
    simp only [hc, MarkedInner.rotate_case, AttachCase.rotate, hEq, reduceCtorEq, or_false,
      or_true, or_self, false_and, true_and, not_false_eq_true, not_true_eq_false,
      ite_true, ite_false, add_zero, sub_zero] at hR ⊢ <;>
    (constructor <;> split_ifs at * <;> omega)

theorem col_phases {ω : MarkedInner} (h : ω.IsLegalNonempty) (hb : ω.case = .b) {w : ℕ}
    (hwid : ω.widthZ = w) (hwpos : 1 ≤ w)
    (hWx : ∀ x : ℤ, 0 ≤ x → x ≤ w → Xw ω.W x = (if 1 ≤ x then 1 else 0))
    (hWy : ∀ x : ℤ, 0 ≤ x → x ≤ w → Yw ω.W x = (if x ≤ (w : ℤ) - 1 then 1 else 0))
    {s t : ℤ} (hph : ω.IsPhases s t) : s = w ∧ t = 0 := by
  have h1 := hph.1
  have h2 := hph.2.1
  have h3 := hph.2.2.1
  have h4 := hph.2.2.2.1
  rw [hwid] at h2 h4
  have hE := h.isConnectedSkew_E
  have hs : (span ω.E : ℤ) = ω.period + ω.widthZ := h.1.1.span_eq
  have hp := h.1.period_pos
  have dt := terminal_dual_mark_words' h hph (x := t) h3 (by omega)
  have ds := terminal_dual_mark_words' h hph (x := s) (by omega) (by omega)
  have hV : (ω.case = .b ∨ ω.case = .c) := Or.inl hb
  have hVd : (ω.case = .b ∨ ω.case = .d) := Or.inl hb
  have hna : ¬ (ω.case = .a ∨ ω.case = .c) := by rw [hb]; simp
  have xt := dt.1.1
  have ys := ds.2.2
  simp only [hV, true_and, if_true, hVd, ite_true] at xt ys
  have bX := Xw_bit hE (show 0 ≤ ω.period + t by omega) (by omega)
  have bY := Yw_bit hE (show 0 ≤ s by omega) (by omega)
  have wt := hWx t h3 (by omega)
  have ws := hWy s (by omega) (by omega)
  refine ⟨?_, ?_⟩
  · by_contra hne
    have : s ≤ (w : ℤ) - 1 := by omega
    rw [if_pos this] at ws
    omega
  · by_contra hne
    have : 1 ≤ t := by omega
    rw [if_pos this] at wt
    omega

theorem col_band_words {ω : MarkedInner} (h : ω.IsLegalNonempty) (hb : ω.case = .b)
    (hf : 2 ≤ ω.period) {A : Diagram} (hA : IsConnectedSkew A) {w : ℕ}
    (hwid : ω.widthZ = w) (hwpos : 1 ≤ w)
    (hWx : ∀ x : ℤ, 0 ≤ x → x ≤ w → Xw ω.W x = (if 1 ≤ x then 1 else 0))
    (hWy : ∀ x : ℤ, 0 ≤ x → x ≤ w → Yw ω.W x = (if x ≤ (w : ℤ) - 1 then 1 else 0))
    {j x : ℤ} (hj : 0 ≤ j) (hjm : j ≤ (span A : ℤ)) (hx : 0 ≤ x) (hxw : x ≤ w) :
    Xw (ω.compose A) (j * ω.period + x) = (if x = 0 then 1 - Yw A j else 1) ∧
      Yw (ω.compose A) (j * ω.period + x) = (if x = w then 1 - Xw A j else 1) := by
  obtain ⟨s, t, hph⟩ := h.exists_phases
  obtain ⟨hs, ht⟩ := col_phases h hb hwid hwpos hWx hWy hph
  have := terminal_vertical_native_band_words h hb hph hf hA hj hjm hx (by rw [hwid]; exact hxw)
  rw [hs, ht] at this
  rw [hWx x hx hxw, hWy x hx hxw] at this
  refine ⟨?_, ?_⟩
  · rw [this.1]
    by_cases hx0 : x = 0
    · simp [hx0]
    · have : 1 ≤ x := by omega
      simp [hx0, this]
  · rw [this.2]
    by_cases hxe : x = w
    · simp [hxe]
    · have : x ≤ (w : ℤ) - 1 := by omega
      simp [hxe, this]

end SkewRestorationBash
