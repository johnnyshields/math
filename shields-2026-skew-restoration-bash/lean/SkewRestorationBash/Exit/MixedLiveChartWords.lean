/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedSourceCutsLive
import SkewRestorationBash.Exit.MixedMarkContacts
import SkewRestorationBash.Exit.AllEastSeparation
import SkewRestorationBash.Exit.TwoTailSplitSourceResidue

/-!
# The words of the source of an all-live mixed chart at a live pin, and at the caps

At a live interior pin of a case-(c) source the window carries the words of the mark `W` in the
forward reading and those of its half-turn in the turned reading.  The first cap omits the row at
the upper contact, and the turned cap is read from the terminal window.  These are the word
facts that `tts_source_window_tensor` takes: the words of the window, cap row to window row and
window column to cap column.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction

section LiveWords

variable {χ : Chart} {F : Diagram}

/-- Two integers in `{0, 1}`: see `tts_bit_eq`. -/
private theorem live_bit_eq {u v : ℤ} (hu : u = 0 ∨ u = 1) (hv : v = 0 ∨ v = 1)
    (h : u = 1 ↔ v = 1) : u = v := tts_bit_eq hu hv h

/-- **The window of the forward source at a live pin is the mark.** -/
theorem mixed_live_window_words (hχ : χ.IsSourceMinimal F) (hW : χ.ω.W.Nonempty)
    (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅) {s t : ℤ}
    (hph : χ.ω.IsPhases s t) (hF : IsConnectedSkew F)
    (hspF : span F = span χ.D * χ.ω.period.toNat + χ.ω.width)
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hbit : ordinarySourceLiveBit χ.D j = true) {k : ℕ} (hk : k ≤ χ.ω.width) :
    Xw F ((j * χ.ω.period.toNat + k : ℕ) : ℤ) = Xw χ.ω.W k ∧
      Yw F ((j * χ.ω.period.toNat + k : ℕ) : ℤ) = Yw χ.ω.W k := by
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hWc : IsConnectedSkew χ.ω.W := hω.nonemptyMark.2.1
  obtain ⟨h1, h2⟩ := mixed_c_source_pin_flags_live hχ hW hc hI hph hj hjM hbit hk
  have hle : ((j * χ.ω.period.toNat + k : ℕ) : ℤ) ≤ (span F : ℤ) := by
    rw [hspF]
    have : (j + 1) * χ.ω.period.toNat ≤ span χ.D * χ.ω.period.toNat :=
      Nat.mul_le_mul_right _ hjM
    have hpw : χ.ω.width < χ.ω.period.toNat := by
      have h := hχ.1.2.2.2.2.2.1.2
      have hpZ : (χ.ω.period.toNat : ℤ) = χ.ω.period := hω.1.period_toNat_cast
      change (χ.ω.width : ℤ) < χ.ω.period at h
      rw [← hpZ] at h
      exact_mod_cast h
    rw [Nat.add_mul, one_mul] at this
    push_cast
    omega
  have hkW : (k : ℤ) ≤ (span χ.ω.W : ℤ) := by
    have : (span χ.ω.W : ℤ) = (χ.ω.width : ℤ) := rfl
    omega
  exact ⟨live_bit_eq (Xw_bit hF (by positivity) hle) (Xw_bit hWc (by positivity) hkW) h1,
    live_bit_eq (Yw_bit hF (by positivity) hle) (Yw_bit hWc (by positivity) hkW) h2⟩


/-- The column word of the forward source at any pin is that of the mark. -/
theorem mixed_live_pin_words_all (hχ : χ.IsSourceMinimal F) (hW : χ.ω.W.Nonempty)
    (hc : χ.ω.case = .c) {s t : ℤ} (hph : χ.ω.IsPhases s t) (hFd : F = χ.ω.compose χ.D)
    {j : ℕ} (hjM : j ≤ span χ.D) {k : ℕ} (hk : k ≤ χ.ω.width) :
    (Xw F ((j * χ.ω.period.toNat + k : ℕ) : ℤ) =
      (if (k : ℤ) = s then Xw χ.D j else if (k : ℤ) = t then 1 - Yw χ.D j
        else Xw χ.ω.W k)) ∧
    Yw F ((j * χ.ω.period.toNat + k : ℕ) : ℤ) = Yw χ.ω.W k := by
  subst hFd
  exact mixed_c_source_pin_words hχ hW hc hph hjM hk

/-- **The first cap of the forward source: the mark without its row at the upper contact.** -/
theorem mixed_live_cap_words (hχ : χ.IsSourceMinimal F) (hW : χ.ω.W.Nonempty)
    (hc : χ.ω.case = .c) {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (hFd : F = χ.ω.compose χ.D) {k : ℕ} (hk : k ≤ χ.ω.width) :
    Xw F (k : ℤ) = Xw χ.ω.W k - (if (k : ℤ) = s then 1 else 0) ∧
      Yw F (k : ℤ) = Yw χ.ω.W k := by
  subst hFd
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  obtain ⟨hXs, hXt⟩ := mixed_c_mark_contacts hω hc hph
  obtain ⟨h1, h2⟩ := mixed_c_source_pin_words hχ hW hc hph (j := 0) (Nat.zero_le _) hk
  rw [Nat.zero_mul, Nat.zero_add] at h1 h2
  refine ⟨?_, h2⟩
  rw [h1, Nat.cast_zero, Xw_zero, Yw_zero]
  by_cases hs : (k : ℤ) = s
  · rw [ite_eq_left hs, ite_eq_left hs, hs, hXs]; ring
  · by_cases ht : (k : ℤ) = t
    · rw [ite_eq_right hs, ite_eq_left ht, ite_eq_right hs, ht, hXt]; ring
    · rw [ite_eq_right hs, ite_eq_right ht, ite_eq_right hs]; ring

/-- **The window of the turned source at a live pin is the half-turn of the mark.** -/
theorem mixed_live_turned_window_words (hχ : χ.IsSourceMinimal F) (hW : χ.ω.W.Nonempty)
    (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅) {s t : ℤ}
    (hph : χ.ω.IsPhases s t) (hF : IsConnectedSkew F)
    (hspF : span F = span χ.D * χ.ω.period.toNat + χ.ω.width)
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hbit' : ordinarySourceLiveBit χ.D (span χ.D - j : ℕ) = true) {k : ℕ}
    (hk : k ≤ χ.ω.width) :
    Xw (rotate F) ((j * χ.ω.period.toNat + k : ℕ) : ℤ) = Xw (rotate χ.ω.W) k ∧
      Yw (rotate F) ((j * χ.ω.period.toNat + k : ℕ) : ℤ) = Yw (rotate χ.ω.W) k := by
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hWc : IsConnectedSkew χ.ω.W := hω.nonemptyMark.2.1
  have hrf := reflect_pin_words hF hspF (j := span χ.D - j) (j' := j) (x := k) (by omega) hk
  have hjw := mixed_live_window_words hχ hW hc hI hph hF hspF (j := span χ.D - j) (by omega)
    (by omega) hbit' (k := χ.ω.width - k) (by omega)
  have hw' : (((χ.ω.width - k : ℕ)) : ℤ) = (χ.ω.width : ℤ) - k := by omega
  have hspW : (span χ.ω.W : ℤ) = (χ.ω.width : ℤ) := rfl
  have ht := terminal_closed_words_rotate hWc (x := (χ.ω.width : ℤ) - k) (by omega)
    (by omega)
  have e : (span χ.ω.W : ℤ) - ((χ.ω.width : ℤ) - k) = k := by omega
  rw [e] at ht
  rw [hrf.1, hrf.2, hjw.1, hjw.2, hw', ht.1, ht.2]
  exact ⟨rfl, rfl⟩

/-- **A row of the turned cap is a row of the turned window at a pin.** -/
theorem mixed_live_turned_capX (hχ : χ.IsSourceMinimal F) (hW : χ.ω.W.Nonempty)
    (hc : χ.ω.case = .c) {s t : ℤ} (hph : χ.ω.IsPhases s t) (hF : IsConnectedSkew F)
    (hFd : F = χ.ω.compose χ.D)
    (hspF : span F = span χ.D * χ.ω.period.toNat + χ.ω.width)
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D) {x : ℕ} (hx : x ≤ χ.ω.width)
    (h : Xw (rotate F) (x : ℤ) = 1) :
    Xw (rotate F) ((j * χ.ω.period.toNat + x : ℕ) : ℤ) = 1 := by
  have h0 := reflect_pin_words hF hspF (j := span χ.D) (j' := 0) (x := x) (by omega) hx
  have h1 := reflect_pin_words hF hspF (j := span χ.D - j) (j' := j) (x := x) (by omega) hx
  have hp0 := (mixed_live_pin_words_all hχ hW hc hph hFd (j := span χ.D) le_rfl
    (k := χ.ω.width - x) (by omega)).2
  have hp1 := (mixed_live_pin_words_all hχ hW hc hph hFd (j := span χ.D - j) (by omega)
    (k := χ.ω.width - x) (by omega)).2
  rw [Nat.zero_mul, Nat.zero_add] at h0
  rw [h0.1, hp0] at h
  rw [h1.1, hp1]
  exact h

/-- **A column of the turned window at a live pin is a column of the turned cap.** -/
theorem mixed_live_turned_capY (hχ : χ.IsSourceMinimal F) (hW : χ.ω.W.Nonempty)
    (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅) {s t : ℤ}
    (hph : χ.ω.IsPhases s t) (hF : IsConnectedSkew F) (hFd : F = χ.ω.compose χ.D)
    (hspF : span F = span χ.D * χ.ω.period.toNat + χ.ω.width)
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hbit' : ordinarySourceLiveBit χ.D (span χ.D - j : ℕ) = true) {y : ℕ}
    (hy : y ≤ χ.ω.width)
    (h : Yw (rotate F) ((j * χ.ω.period.toNat + y : ℕ) : ℤ) = 1) :
    Yw (rotate F) (y : ℤ) = 1 := by
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  obtain ⟨hXs, hXt⟩ := mixed_c_mark_contacts hω hc hph
  have hD : IsConnectedSkew χ.D := hχ.1.1
  have h0 := reflect_pin_words hF hspF (j := span χ.D) (j' := 0) (x := y) (by omega) hy
  have h1 := reflect_pin_words hF hspF (j := span χ.D - j) (j' := j) (x := y) (by omega) hy
  have hw' : (((χ.ω.width - y : ℕ)) : ℤ) = (χ.ω.width : ℤ) - y := by omega
  have hjw := mixed_live_window_words hχ hW hc hI hph hF hspF (j := span χ.D - j) (by omega)
    (by omega) hbit' (k := χ.ω.width - y) (by omega)
  have hp0 := (mixed_live_pin_words_all hχ hW hc hph hFd (j := span χ.D) le_rfl
    (k := χ.ω.width - y) (by omega)).1
  rw [h1.2, hjw.1] at h
  rw [Nat.zero_mul, Nat.zero_add] at h0
  rw [h0.2, hp0, hw']
  rw [hw'] at h
  by_cases hs : (χ.ω.width : ℤ) - y = s
  · rw [ite_eq_left hs]
    exact Xw_span (span_pos hD)
  · by_cases ht : (χ.ω.width : ℤ) - y = t
    · rw [ht, hXt] at h
      omega
    · rw [ite_eq_right hs, ite_eq_right ht]
      exact h

end LiveWords

end SkewRestorationBash
