/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedSpanningNativeChart
import SkewRestorationBash.Exit.MixedSpanningBalanced
import SkewRestorationBash.Exit.MixedLiveChartWords
import SkewRestorationBash.Exit.MixedSourceBands
import SkewRestorationBash.Exit.ZeroCapPinWords
import SkewRestorationBash.Exit.BothLiveSecondPole
import SkewRestorationBash.Exit.WindowShape
import SkewRestorationBash.Exit.MixedLiveCapsAtPin
import SkewRestorationBash.Exit.MixedLivePinChart
import SkewRestorationBash.Exit.MixedAllLivePinData

/-!
# The pin-level data of an all-east mixed (c) chart with a connected spanning zero board

`mixed_spanning_pin_data` discharges `MixedSpanningPinData`.  The zero board of the mark, with the
flags `(insert t (betaX W \ {s}), betaY W)`, is the connected diagram `ZD` of span `w` and area
`area W - (s - t)` (`mixed_zero_board`, from the word diagram of two bit lists of positive height).
At a pin whose step bit and mirror step bit are false, the windows of the forward source are the
words of `ZD` and those of the turned source the words of its half-turn
(`mixed_zero_window_words`, `mixed_turned_window_of_forward`); the cap inclusions follow from
the cap words (`mixed_zero_capX`, `mixed_zero_capY`, `mixed_zero_turned_capY`).  The corner of each
source window is then the root of the monic of `ZD`, the mate has the same corners, each mate
window carries an occupied tensor, and its head is a connected board of span `w` with the Schur
function of `ZD` and the words of the window (`mixed_zero_mate_windows`).  The cap assembly of
`mixed_live_cap_assembly_two`, with the source caps of ranks `r` and `r + 1` and `r` the rank of
the mark (the rank of `ZD` is the same), returns the shapes of the two mate caps
(`mixed_zero_pin_caps`).

Sorry-free.
-/

open scoped BigOperators Matrix Polynomial
open Polynomial

namespace SkewRestorationBash

open SkewGluing MarkedInner SkewAreaInduction SkewRibbonPeriod

/-- The cardinality of the beta set of a diagram is its rank plus one. -/
theorem card_betaX_profile (W : Diagram) : (betaX W).card = (cellProfile W).1 + 1 := by
  unfold SkewRibbonPeriod.betaX
  rw [Finset.card_image_of_injective _ (cellProfile W).2.xi_strictAnti.injective]
  simp

theorem card_betaY_profile (W : Diagram) : (betaY W).card = (cellProfile W).1 + 1 := by
  unfold SkewRibbonPeriod.betaY
  rw [Finset.card_image_of_injective _ (cellProfile W).2.zeta_strictAnti.injective]
  simp

/-- A set of integers in `[0, w]` is the set of integer images of a set of naturals with the
same sum. -/
theorem exists_nat_flags {w : ℕ} (T : Finset ℤ) (hT : ∀ z ∈ T, 0 ≤ z ∧ z ≤ w) :
    ∃ S : Finset ℕ, (∀ x : ℕ, x ∈ S ↔ (x : ℤ) ∈ T) ∧ ∑ x ∈ S, (x : ℤ) = ∑ z ∈ T, z := by
  classical
  refine ⟨(Finset.range (w + 1)).filter (fun x => (x : ℤ) ∈ T), fun x => ?_, ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨by have := (hT _ h).2; omega, h⟩
  · have h : castFlags ((Finset.range (w + 1)).filter (fun x => (x : ℤ) ∈ T)) = T :=
      castFlags_eq_of_nonneg (fun z hz => (hT z hz).1) (fun x => by
        simp only [Finset.mem_filter, Finset.mem_range]
        constructor
        · exact fun h => h.2
        · intro h
          exact ⟨by have := (hT _ h).2; omega, h⟩)
    rw [← sum_castFlags, h]

/-- **The zero board of a mixed (c) mark.**  The flags `(insert t (betaX W \ {s}), betaY W)` of the
mark with the upper contact `s` moved to the lower contact `t`, positive height on `[0, w)`, are the
flags of a connected diagram of span `w` and area `area W - (s - t)`. -/
theorem mixed_zero_board {W : Diagram} {w : ℕ} (hWc : IsConnectedSkew W) (hw : span W = w)
    {s t : ℤ} (hs : s ∈ betaX W) (hsw : s ≤ w) (hts : t < s) (ht : t ∉ betaX W) (ht0 : 0 < t)
    (hpos : ∀ k : ℤ, 0 ≤ k → k < w →
      0 < SkewRibbonPeriod.height (insert t ((betaX W).erase s)) (betaY W) k) :
    ∃ ZD : Diagram, IsConnectedSkew ZD ∧ span ZD = w ∧
      betaX ZD = insert t ((betaX W).erase s) ∧ betaY ZD = betaY W ∧
      (ZD.card : ℤ) = (W.card : ℤ) - (s - t) ∧ (cellProfile ZD).1 = (cellProfile W).1 := by
  classical
  set X' : Finset ℤ := insert t ((betaX W).erase s) with hX'
  have hspW : (span W : ℤ) = w := by exact_mod_cast hw
  have hw1 : 1 ≤ w := by
    have := span_pos hWc
    omega
  have htn : t ∉ (betaX W).erase s := fun h => ht (Finset.mem_of_mem_erase h)
  have hXc : X'.card = (cellProfile W).1 + 1 := by
    rw [hX', Finset.card_insert_of_notMem htn, Finset.card_erase_of_mem hs, card_betaX_profile]
    have : 0 < (betaX W).card := Finset.card_pos.mpr ⟨s, hs⟩
    omega
  have hYc := card_betaY_profile W
  have hY0 : (0 : ℤ) ∈ betaY W := by
    rw [mem_betaY_iff_Yw hWc]
    exact ⟨le_rfl, by have := span_pos hWc; exact_mod_cast this, Yw_zero W⟩
  have hwW : (w : ℤ) ∈ betaX W := by
    rw [mem_betaX_iff_Xw hWc]
    refine ⟨by exact_mod_cast hw1, hspW.ge, ?_⟩
    rw [← hspW]
    exact Xw_span (by have := span_pos hWc; exact_mod_cast this)
  have hXle : ∀ x ∈ X', x ≤ w := by
    intro x hx
    rcases Finset.mem_insert.mp hx with h | h
    · omega
    · have := (mem_betaX_le W hWc (Finset.mem_of_mem_erase h)).2
      omega
  have hXpos : ∀ x ∈ X', 0 < x := by
    intro x hx
    rcases Finset.mem_insert.mp hx with h | h
    · omega
    · have := ((mem_betaX_iff_Xw hWc x).mp (Finset.mem_of_mem_erase h)).1
      omega
  have hwX : (w : ℤ) ∈ X' := by
    by_contra hn
    have hws : (w : ℤ) = s := by
      by_contra hne
      exact hn (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, hwW⟩))
    have h1 := hpos ((w : ℤ) - 1) (by omega) (by omega)
    unfold SkewRibbonPeriod.height at h1
    have hX : X'.filter (· ≤ (w : ℤ) - 1) = X' :=
      Finset.filter_true_of_mem (fun x hx => by
        have := hXle x hx
        have hne : x ≠ w := fun h => hn (h ▸ hx)
        omega)
    have hY : (betaY W).filter (· ≤ (w : ℤ) - 1) = betaY W :=
      Finset.filter_true_of_mem (fun y hy => by
        have := (mem_betaY_le W hWc hy).2
        omega)
    rw [hX, hY, hXc, hYc] at h1
    simp at h1
  obtain ⟨V, hV, hVs, hVw⟩ := exists_word_diagram (X := X') (Y := betaY W) (n := (cellProfile W).1)
    hXc hYc hY0 (fun y hy => (mem_betaY_le W hWc hy).1)
    (fun y hy => by have := (mem_betaY_le W hWc hy).2; omega) hXpos hwX hXle hpos
  have hbX : betaX V = X' := by
    ext z
    rw [mem_betaX_iff_Xw hV z]
    constructor
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ z)
      have := (hVw k (by rw [hVs] at h2; exact_mod_cast h2)).1
      rw [h3] at this
      by_contra hz
      rw [ite_eq_right hz] at this
      omega
    · intro hz
      obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (hXpos z hz).le
      subst hk
      have hkw : k ≤ w := by have := hXle _ hz; omega
      refine ⟨by have := hXpos _ hz; omega, by rw [hVs]; exact_mod_cast hkw, ?_⟩
      rw [(hVw k hkw).1, ite_eq_left hz]
  have hbY : betaY V = betaY W := by
    ext z
    rw [mem_betaY_iff_Yw hV z]
    constructor
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h1
      have := (hVw k (by rw [hVs] at h2; exact_mod_cast h2.le)).2
      rw [h3] at this
      by_contra hz
      rw [ite_eq_right hz] at this
      omega
    · intro hz
      obtain ⟨h1, h2⟩ := mem_betaY_le W hWc hz
      obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h1
      refine ⟨h1, by rw [hVs]; omega, ?_⟩
      rw [(hVw k (by omega)).2, ite_eq_left hz]
  refine ⟨V, hV, hVs, hbX, hbY, ?_, ?_⟩
  · obtain ⟨SX, hSX, hSXs⟩ := exists_nat_flags (w := w) (betaX W)
      (fun z hz => by have := mem_betaX_le W hWc hz; omega)
    obtain ⟨SY, hSY, hSYs⟩ := exists_nat_flags (w := w) (betaY W)
      (fun z hz => by have := mem_betaY_le W hWc hz; omega)
    obtain ⟨TX, hTX, hTXs⟩ := exists_nat_flags (w := w) X'
      (fun z hz => ⟨(hXpos z hz).le, hXle z hz⟩)
    have a1 := mixed_closed_flags_area hWc hw SX SY hSX hSY
    have a2 := mixed_closed_flags_area hV hVs TX SY (fun x => (hTX x).trans (by rw [hbX]))
      (fun y => (hSY y).trans (by rw [hbY]))
    rw [hSXs, hSYs] at a1
    rw [hTXs, hSYs] at a2
    have hsum : ∑ z ∈ X', z = t + (∑ z ∈ betaX W, z - s) := by
      rw [hX', Finset.sum_insert htn, Finset.sum_erase_eq_sub hs]
    rw [hsum] at a2
    omega
  · have h1 : (betaX V).card = (cellProfile V).1 + 1 := card_betaX_profile V
    rw [hbX, hXc] at h1
    omega


section ZeroWords

variable {χ : Chart} {F : Diagram}

/-- **The words of a diagram with the flags of a zero board.** -/
theorem zero_board_words {W Z : Diagram} {w : ℕ} {s t : ℤ} (hWc : IsConnectedSkew W)
    (hw : span W = w) (hZc : IsConnectedSkew Z) (hZs : span Z = w) (hts : t < s)
    (hbX : betaX Z = insert t ((betaX W).erase s)) (hbY : betaY Z = betaY W)
    {k : ℕ} (hk : k ≤ w) :
    Xw Z (k : ℤ) = (if (k : ℤ) = s then 0 else if (k : ℤ) = t then 1 else Xw W (k : ℤ)) ∧
      Yw Z (k : ℤ) = Yw W (k : ℤ) := by
  have hkZ : k ≤ span Z := by omega
  have hkW : k ≤ span W := by omega
  have hZ := mixed_words_iff_closed_flags hZc hkZ
  have hW := mixed_words_iff_closed_flags hWc hkW
  have bZ : Xw Z (k : ℤ) = 0 ∨ Xw Z (k : ℤ) = 1 :=
    Xw_bit hZc (by positivity) (by exact_mod_cast hkZ)
  have bW : Xw W (k : ℤ) = 0 ∨ Xw W (k : ℤ) = 1 :=
    Xw_bit hWc (by positivity) (by exact_mod_cast hkW)
  have cZ : Yw Z (k : ℤ) = 0 ∨ Yw Z (k : ℤ) = 1 :=
    Yw_bit hZc (by positivity) (by exact_mod_cast hkZ)
  have cW : Yw W (k : ℤ) = 0 ∨ Yw W (k : ℤ) = 1 :=
    Yw_bit hWc (by positivity) (by exact_mod_cast hkW)
  refine ⟨?_, ?_⟩
  · by_cases h1 : (k : ℤ) = s
    · rw [ite_eq_left h1]
      have : ¬ ((k : ℤ) ∈ betaX Z) := by
        rw [hbX]
        intro h
        rcases Finset.mem_insert.mp h with h | h
        · omega
        · exact (Finset.notMem_erase _ _) (h1 ▸ h)
      rcases bZ with h | h
      · exact h
      · exact absurd (hZ.1.mp h) this
    · by_cases h2 : (k : ℤ) = t
      · rw [ite_eq_right h1, ite_eq_left h2]
        exact hZ.1.mpr (by rw [hbX, h2]; exact Finset.mem_insert_self _ _)
      · rw [ite_eq_right h1, ite_eq_right h2]
        have : (k : ℤ) ∈ betaX Z ↔ (k : ℤ) ∈ betaX W := by
          rw [hbX, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (h | ⟨_, h⟩)
            · exact absurd h h2
            · exact h
          · exact fun h => Or.inr ⟨h1, h⟩
        rcases bZ with h | h <;> rcases bW with h' | h'
        · rw [h, h']
        · exact absurd (hW.1.mp h') (fun hm => by
            have := (hZ.1.mpr ((this.mpr hm))); omega)
        · exact absurd (hW.1.mpr (this.mp (hZ.1.mp h))) (by omega)
        · rw [h, h']
  · rcases cZ with h | h <;> rcases cW with h' | h'
    · rw [h, h']
    · exact absurd (hZ.2.mpr (by rw [hbY]; exact hW.2.mp h')) (by omega)
    · exact absurd (hW.2.mpr (by rw [← hbY]; exact hZ.2.mp h)) (by omega)
    · rw [h, h']


/-- **The window of the forward source at a pin with a false step bit is the zero board.** -/
theorem mixed_zero_window_words (hχ : χ.IsSourceMinimal F) (hW : χ.ω.W.Nonempty)
    (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅) {s t : ℤ}
    (hph : χ.ω.IsPhases s t) (hFd : F = χ.ω.compose χ.D) {Z : Diagram}
    (hZc : IsConnectedSkew Z) (hZs : span Z = χ.ω.width) (hts : t < s)
    (hbX : betaX Z = insert t ((betaX χ.ω.W).erase s)) (hbY : betaY Z = betaY χ.ω.W)
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hbit : ordinarySourceLiveBit χ.D j = false) {k : ℕ} (hk : k ≤ χ.ω.width) :
    Xw F ((j * χ.ω.period.toNat + k : ℕ) : ℤ) = Xw Z (k : ℤ) ∧
      Yw F ((j * χ.ω.period.toNat + k : ℕ) : ℤ) = Yw Z (k : ℤ) := by
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hWc : IsConnectedSkew χ.ω.W := hω.nonemptyMark.2.1
  have hD := hχ.1.1
  have hZW := zero_board_words (W := χ.ω.W) (s := s) hWc rfl hZc hZs hts hbX hbY hk
  have hp := mixed_live_pin_words_all hχ hW hc hph hFd (j := j) hjM.le hk
  have hx0 : Xw χ.D (j : ℤ) = 0 := by
    have hb := Xw_bit hD (by positivity : (0 : ℤ) ≤ j) (by exact_mod_cast hjM.le)
    unfold ordinarySourceLiveBit at hbit
    rcases hb with h | h
    · exact h
    · simp [h] at hbit
  have hy0 : Yw χ.D (j : ℤ) = 0 := by rw [ribbon_Yw_eq_Xw hD hI hj hjM, hx0]
  rw [hp.1, hp.2, hZW.1, hZW.2, hx0, hy0]
  refine ⟨?_, rfl⟩
  by_cases h1 : (k : ℤ) = s
  · rw [ite_eq_left h1, ite_eq_left h1]
  · by_cases h2 : (k : ℤ) = t
    · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1, ite_eq_left h2]; norm_num
    · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1, ite_eq_right h2]

/-- **The window of the turned source at a pin whose mirror pin has a zero window.**  If the
forward windows at the pin `span D - j` carry the words of the connected diagram `Z` of span `w`,
the window of the turned source at `j` carries those of the half-turn of `Z`. -/
theorem mixed_turned_window_of_forward {Z : Diagram} {w : ℕ} (hF : IsConnectedSkew F)
    (hspF : span F = span χ.D * χ.ω.period.toNat + χ.ω.width) (hwid : χ.ω.width = w)
    (hZc : IsConnectedSkew Z) (hZs : span Z = w)
    {j : ℕ} (hjM : j < span χ.D)
    (hfw : ∀ k : ℕ, k ≤ w →
      Xw F (((span χ.D - j) * χ.ω.period.toNat + k : ℕ) : ℤ) = Xw Z (k : ℤ) ∧
        Yw F (((span χ.D - j) * χ.ω.period.toNat + k : ℕ) : ℤ) = Yw Z (k : ℤ))
    {k : ℕ} (hk : k ≤ w) :
    Xw (rotate F) ((j * χ.ω.period.toNat + k : ℕ) : ℤ) = Xw (rotate Z) (k : ℤ) ∧
      Yw (rotate F) ((j * χ.ω.period.toNat + k : ℕ) : ℤ) = Yw (rotate Z) (k : ℤ) := by
  have hrf := reflect_pin_words hF hspF (j := span χ.D - j) (j' := j) (x := k) (by omega)
    (by omega)
  have hjw := hfw (w - k) (by omega)
  have hw' : (((w - k : ℕ)) : ℤ) = (w : ℤ) - k := by omega
  have ht := terminal_closed_words_rotate hZc (x := (w : ℤ) - k) (by omega) (by rw [hZs]; omega)
  have e : (span Z : ℤ) - ((w : ℤ) - k) = k := by rw [hZs]; omega
  rw [e] at ht
  rw [hwid] at hrf
  rw [hrf.1, hrf.2, hjw.1, hjw.2, hw', ht.1, ht.2]
  exact ⟨rfl, rfl⟩


/-- **A row of the first cap of the forward source is a row of the window at a zero pin.** -/
theorem mixed_zero_capX (hχ : χ.IsSourceMinimal F) (hW : χ.ω.W.Nonempty)
    (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅) {s t : ℤ}
    (hph : χ.ω.IsPhases s t) (hFd : F = χ.ω.compose χ.D) {Z : Diagram}
    (hZc : IsConnectedSkew Z) (hZs : span Z = χ.ω.width) (hts : t < s)
    (hbX : betaX Z = insert t ((betaX χ.ω.W).erase s)) (hbY : betaY Z = betaY χ.ω.W)
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hbit : ordinarySourceLiveBit χ.D j = false) {x : ℕ} (hx : x ≤ χ.ω.width)
    (h : Xw F (x : ℤ) = 1) :
    Xw F ((j * χ.ω.period.toNat + x : ℕ) : ℤ) = 1 := by
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hWc : IsConnectedSkew χ.ω.W := hω.nonemptyMark.2.1
  have hcw := (mixed_live_cap_words hχ hW hc hph hFd hx).1
  have hww := mixed_zero_window_words hχ hW hc hI hph hFd hZc hZs hts hbX hbY hj hjM hbit hx
  have hZW := zero_board_words (W := χ.ω.W) (s := s) hWc rfl hZc hZs hts hbX hbY hx
  rw [hww.1, hZW.1]
  rw [hcw] at h
  have hb : Xw χ.ω.W (x : ℤ) = 0 ∨ Xw χ.ω.W (x : ℤ) = 1 :=
    Xw_bit hWc (by positivity) (by have : (span χ.ω.W : ℤ) = χ.ω.width := rfl; omega)
  by_cases h1 : (x : ℤ) = s
  · rw [ite_eq_left h1] at h
    omega
  · rw [ite_eq_right h1] at h
    rw [ite_eq_right h1]
    by_cases h2 : (x : ℤ) = t
    · rw [ite_eq_left h2]
    · rw [ite_eq_right h2]
      omega

/-- **A column of the window of the forward source at any pin is a column of the first cap.** -/
theorem mixed_zero_capY (hχ : χ.IsSourceMinimal F) (hW : χ.ω.W.Nonempty)
    (hc : χ.ω.case = .c) {s t : ℤ} (hph : χ.ω.IsPhases s t) (hFd : F = χ.ω.compose χ.D)
    {j : ℕ} (hjM : j ≤ span χ.D) {y : ℕ} (hy : y ≤ χ.ω.width)
    (h : Yw F ((j * χ.ω.period.toNat + y : ℕ) : ℤ) = 1) :
    Yw F (y : ℤ) = 1 := by
  have hp := (mixed_live_pin_words_all hχ hW hc hph hFd hjM hy).2
  have hcw := (mixed_live_cap_words hχ hW hc hph hFd hy).2
  rw [hp] at h
  rw [hcw]
  exact h

/-- **A column of the turned window at a zero pin is a column of the turned cap.** -/
theorem mixed_zero_turned_capY (hχ : χ.IsSourceMinimal F) (hW : χ.ω.W.Nonempty)
    (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅) {s t : ℤ}
    (hph : χ.ω.IsPhases s t) (hF : IsConnectedSkew F) (hFd : F = χ.ω.compose χ.D)
    (hspF : span F = span χ.D * χ.ω.period.toNat + χ.ω.width) {Z : Diagram}
    (hZc : IsConnectedSkew Z) (hZs : span Z = χ.ω.width) (hts : t < s)
    (hbX : betaX Z = insert t ((betaX χ.ω.W).erase s)) (hbY : betaY Z = betaY χ.ω.W)
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hbit' : ordinarySourceLiveBit χ.D (span χ.D - j : ℕ) = false) {y : ℕ}
    (hy : y ≤ χ.ω.width)
    (h : Yw (rotate F) ((j * χ.ω.period.toNat + y : ℕ) : ℤ) = 1) :
    Yw (rotate F) (y : ℤ) = 1 := by
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hWc : IsConnectedSkew χ.ω.W := hω.nonemptyMark.2.1
  have hD : IsConnectedSkew χ.D := hχ.1.1
  have h0 := reflect_pin_words hF hspF (j := span χ.D) (j' := 0) (x := y) (by omega) hy
  have h1 := reflect_pin_words hF hspF (j := span χ.D - j) (j' := j) (x := y) (by omega) hy
  have hw' : (((χ.ω.width - y : ℕ)) : ℤ) = (χ.ω.width : ℤ) - y := by omega
  have hjw := mixed_zero_window_words hχ hW hc hI hph hFd hZc hZs hts hbX hbY (j := span χ.D - j)
    (by omega) (by omega) hbit' (k := χ.ω.width - y) (by omega)
  have hZW := zero_board_words (W := χ.ω.W) (w := χ.ω.width) (s := s) hWc rfl hZc hZs hts hbX hbY
    (k := χ.ω.width - y) (by omega)
  have hp0 := (mixed_live_pin_words_all hχ hW hc hph hFd (j := span χ.D) le_rfl
    (k := χ.ω.width - y) (by omega)).1
  rw [h1.2, hjw.1, hZW.1] at h
  rw [Nat.zero_mul, Nat.zero_add] at h0
  rw [h0.2, hp0, hw']
  rw [hw'] at h hZW
  have hspD : 1 ≤ (span χ.D : ℤ) := by have := span_pos hD; exact_mod_cast this
  have hxs : Xw χ.D (span χ.D : ℤ) = 1 := Xw_span hspD
  have hys : Yw χ.D (span χ.D : ℤ) = 0 := Yw_span hspD
  by_cases hs : (χ.ω.width : ℤ) - y = s
  · rw [ite_eq_left hs]
    exact hxs
  · by_cases ht : (χ.ω.width : ℤ) - y = t
    · rw [ite_eq_right hs, ite_eq_left ht, hys]; norm_num
    · rw [ite_eq_right hs, ite_eq_right ht]
      rw [ite_eq_right hs, ite_eq_right ht] at h
      exact h

end ZeroWords

section ZeroMate

/-- **The windows of the mate at a pin whose source windows are the zero board.**  The corner of
each reading of the source at the pin is the root of the monic of the zero board `Z`, so is
the corner of each reading of the mate; each mate window then carries an occupied tensor, and its
head is a connected board of span `w` with the Schur function of `Z` whose words are those of the
window. -/
theorem mixed_zero_mate_windows {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) {Z : Diagram} (hZc : IsConnectedSkew Z) (hZs : span Z = χ.ω.width)
    (hts : t < s) (hbX : betaX Z = insert t ((betaX χ.ω.W).erase s))
    (hbY : betaY Z = betaY χ.ω.W) {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hbit : ordinarySourceLiveBit χ.D (j : ℤ) = false)
    (hbit' : ordinarySourceLiveBit χ.D ((span χ.D - j : ℕ) : ℤ) = false) :
    ∃ U' : Bool → Diagram, (∀ σ, IsConnectedSkew (U' σ)) ∧ (∀ σ, span (U' σ) = χ.ω.width) ∧
      (∀ σ, cellSchur (U' σ) = cellSchur Z) ∧
      ∀ σ (k : ℕ), k ≤ χ.ω.width →
        Xw (if σ then rotate H else H) ((j * χ.ω.period.toNat + k : ℕ) : ℤ) = Xw (U' σ) (k : ℤ) ∧
          Yw (if σ then rotate H else H) ((j * χ.ω.period.toNat + k : ℕ) : ℤ) =
            Yw (U' σ) (k : ℤ) := by
  classical
  obtain ⟨hM, hw0, hpw, hSF, hSH, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hspF : span (χ.ω.compose χ.D) = span χ.D * χ.ω.period.toNat + χ.ω.width := hSF
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hspF
  have hN' : span χ.D * χ.ω.period.toNat ≤ N + 1 := by omega
  have hωLN : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hWc : IsConnectedSkew χ.ω.W := hωLN.nonemptyMark.2.1
  have hD : IsConnectedSkew χ.D := hχ.1.1
  have hp2 : 2 ≤ χ.ω.period := by
    rw [← hωLN.1.period_toNat_cast]
    exact_mod_cast hχ.1.two_le_period
  have hJ : j * χ.ω.period.toNat + (χ.ω.width + 1) ≤ N + 1 := tts_band_bound hN' hpw hjM
  have hQ : (cellProfile Z).2.xi 0 = (χ.ω.width : ℤ) := by
    rw [← SkewRibbonPeriod.span_eq_xi_zero hZc, hZs]
  obtain ⟨α, hα⟩ : ∃ α : markedCapLowerField χ.ω.width,
      noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile Z).2 :=
    ⟨_, (ordinary_no_tail_intrinsic_anchor (cellProfile Z).2 hQ hw0).2⟩
  have hZr : IsConnectedSkew (rotate Z) := isConnectedSkew_rotate hZc
  have hcapF : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cF.2 0 (by omega)
  have hcapFr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cFr.2 0 (by omega)
  have hcapH : HasPhysicalSquareCutBefore H (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cH.2 0 (by omega)
  have hcapHr : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cHr.2 0 (by omega)
  have hjc : ∀ (G : Diagram) (cG : OrdinaryRibbonGridCuts G (span χ.D) χ.ω.period.toNat χ.ω.width)
      (hc0 : HasPhysicalSquareCutBefore G (χ.ω.width + 1)),
      TtsPinCuts G χ.ω.period.toNat χ.ω.width j := fun G cG hc0 =>
    ⟨hc0, cG.1 j hj hjM.le, by simpa only [Nat.add_assoc] using cG.2 j hjM⟩
  have hDsC : ∀ σ : Bool, IsConnectedSkew (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF σ).diagram
    | false => hF
    | true => isConnectedSkew_rotate hF
  have hDC : ∀ σ : Bool, IsConnectedSkew (oneTailOriginalRead H hH hNH σ).diagram
    | false => hH
    | true => isConnectedSkew_rotate hH
  have cutsS : ∀ σ : Bool,
      TtsPinCuts (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF σ).diagram χ.ω.period.toNat
        χ.ω.width j
    | false => hjc _ cF hcapF
    | true => hjc _ cFr hcapFr
  have cuts : ∀ σ : Bool,
      TtsPinCuts (oneTailOriginalRead H hH hNH σ).diagram χ.ω.period.toNat χ.ω.width j
    | false => hjc _ cH hcapH
    | true => hjc _ cHr hcapHr
  let capS : ∀ σ : Bool, OneTailActualCap
      (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF σ).diagram χ.ω.width
    | false => OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcapF
    | true => OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcapFr
  let US : Bool → Diagram := fun σ => if σ then rotate Z else Z
  have hUS : ∀ σ, IsConnectedSkew (US σ)
    | false => hZc
    | true => hZr
  have hspUS : ∀ σ, span (US σ) = χ.ω.width
    | false => hZs
    | true => span_rotate.trans hZs
  have hSS : ∀ σ, cellSchur (US σ) = cellSchur Z
    | false => rfl
    | true => cellSchur_rotate _
  have hwordS : ∀ σ (k : ℕ), k ≤ χ.ω.width →
      Xw (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF σ).diagram
          ((j * χ.ω.period.toNat + k : ℕ) : ℤ) = Xw (US σ) k ∧
        Yw (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF σ).diagram
          ((j * χ.ω.period.toNat + k : ℕ) : ℤ) = Yw (US σ) k
    | false, k, hk => mixed_zero_window_words hχ hW hc hI hph rfl hZc hZs hts hbX hbY hj hjM hbit hk
    | true, k, hk => mixed_turned_window_of_forward hF hspF rfl hZc hZs hjM
        (fun k' hk' => mixed_zero_window_words hχ hW hc hI hph rfl hZc hZs hts hbX hbY
          (j := span χ.D - j) (by omega) (by omega) hbit' hk') hk
  have hcapX : ∀ σ (x : ℕ), 1 ≤ x → x ≤ χ.ω.width →
      Xw (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF σ).diagram (x : ℤ) = 1 →
      Xw (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF σ).diagram
        ((j * χ.ω.period.toNat + x : ℕ) : ℤ) = 1
    | false, x, h1, h2, h =>
      mixed_zero_capX hχ hW hc hI hph rfl hZc hZs hts hbX hbY hj hjM hbit h2 h
    | true, x, h1, h2, h => mixed_live_turned_capX hχ hW hc hph hF rfl hspF hj hjM h2 h
  have hcapY : ∀ σ (y : ℕ), 1 ≤ y → y ≤ χ.ω.width →
      Yw (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF σ).diagram
        ((j * χ.ω.period.toNat + y : ℕ) : ℤ) = 1 →
      Yw (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF σ).diagram (y : ℤ) = 1
    | false, y, h1, h2, h => mixed_zero_capY hχ hW hc hph rfl hjM.le h2 h
    | true, y, h1, h2, h => mixed_zero_turned_capY hχ hW hc hI hph hF rfl hspF hZc hZs hts hbX hbY
        hj hjM hbit' h2 h
  have hband := ordinary_one_tail_original_band_pair hF hH hs hNF hNH hN hpw hjM
  -- the source corners
  have hmonS : ∀ σ, noTailPanelMonic (cellProfile (US σ)).2 = noTailPanelMonic (cellProfile Z).2 :=
    fun σ => ordinary_one_tail_monic_of_whole (hUS σ) hZc (hSS σ)
  have hcorS : ∀ σ : Bool, oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF σ)
      χ.ω.period.toNat χ.ω.width j 0 (Fin.last χ.ω.width) =
      -(noTailTopEval χ.ω.width (X - C α))⁻¹ := by
    intro σ
    rw [hα, ← hmonS σ, tts_band_eq _ hJ]
    have hc₁ : HasPhysicalSquareCutBefore
        (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF σ).diagram
        (j * χ.ω.period.toNat + (χ.ω.width + 1)) := by
      simpa only [Nat.add_assoc] using (cutsS σ).2.2
    exact tts_window_corner (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF σ) (hDsC σ)
      (Nat.mul_pos hj (by omega)) hJ (cutsS σ).2.1 hc₁ (hUS σ) (hspUS σ) (hwordS σ)
  -- the mate corners
  have hi := ordinary_one_tail_original_top_inventory hF hH hs hNF hNH hN hw0 hpw cF cFr cH cHr
    hj hjM
  have hcorH : ∀ τ : Bool, oneTailBand (oneTailOriginalRead H hH hNH τ) χ.ω.period.toNat
      χ.ω.width j 0 (Fin.last χ.ω.width) = -(noTailTopEval χ.ω.width (X - C α))⁻¹ := by
    intro τ
    change (_ = _ ∧ _ = _) ∨ (_ = _ ∧ _ = _) at hi
    rcases hi with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · cases τ
      · exact h0.trans (hcorS false)
      · exact h1.trans (hcorS true)
    · cases τ
      · exact h0.trans (hcorS true)
      · exact h1.trans (hcorS false)
  -- the series of the source pair
  obtain ⟨S₀, Fpair, hS0, -, -⟩ := mixed_live_source_pair
    (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF) (oneTailOriginalRead H hH hNH)
    hDsC hN' hw0 hpw hj hjM cutsS capS hUS hZc hspUS hZs hSS hwordS hcapX hcapY α hα hband
  -- the occupied tensors of the mate
  have cutsH : ∀ τ, OrdinaryRibbonGridCuts (oneTailOriginalRead H hH hNH τ).diagram
      (span χ.D) χ.ω.period.toNat χ.ω.width := by
    intro τ; cases τ
    · exact cH
    · exact cHr
  let AH : ∀ τ, OneTailActualCap (oneTailOriginalRead H hH hNH τ).diagram χ.ω.width := fun τ => by
    cases τ
    · exact OneTailActualCap.ofCut H χ.ω.width hcapH
    · exact OneTailActualCap.ofCut (rotate H) χ.ω.width hcapHr
  obtain ⟨Qf, rf, lf, hQf, hclf, hcolf, hrowf⟩ := both_live_occupied_tensors
    (oneTailOriginalRead H hH hNH) hN hw0 hpw cutsH hj hjM hJ AH α hcorH false
  obtain ⟨Qt, rt, lt, hQt, hclt, hcolt, hrowt⟩ := both_live_occupied_tensors
    (oneTailOriginalRead H hH hNH) hN hw0 hpw cutsH hj hjM hJ AH α hcorH true
  obtain ⟨m₀, U₀, Rs₀, q₀, hU₀, hs₀, hq₀, hprod₀, hres₀, hR₀, hL₀, hwd₀⟩ :=
    window_head_c2 hωLN hp2 hD hI hH hs hNH hN α hj hjM hcapH
      (by rw [hcorH false]; exact bl_live_corner_ne_zero hw0 α) Qf hQf _
      (bl_cleared_tensor_ne_zero _ _ hcolf hrowf) hclf hZc hZs hα S₀ hS0
  obtain ⟨m₁, U₁, Rs₁, q₁, hU₁, hs₁, hq₁, hprod₁, hres₁, hR₁, hL₁, hwd₁⟩ :=
    window_head_c2_turned hωLN hp2 hD hI hH hs hNH hN α hj hjM hcapHr
      (by rw [hcorH true]; exact bl_live_corner_ne_zero hw0 α) Qt hQt _
      (bl_cleared_tensor_ne_zero _ _ hcolt hrowt) hclt hZc hZs hα S₀ hS0
  have hwh₀ := window_shape_and_whole U₀ hU₀ hs₀ Z hZc hZs Rs₀ _ S₀
    (fun i => hR₀ i.val (by omega)) (fun i => hL₀ i.val (by omega)) hprod₀ hS0
  have hwh₁ := window_shape_and_whole U₁ hU₁ hs₁ Z hZc hZs Rs₁ _ S₀
    (fun i => hR₁ i.val (by omega)) (fun i => hL₁ i.val (by omega)) hprod₁ hS0
  refine ⟨fun σ => if σ then betaRealize U₁ hU₁ else betaRealize U₀ hU₀, ?_, ?_, ?_, ?_⟩
  · intro σ; cases σ
    · exact hwh₀.1
    · exact hwh₁.1
  · intro σ; cases σ
    · exact hwh₀.2.1
    · exact hwh₁.2.1
  · intro σ; cases σ
    · exact hwh₀.2.2
    · exact hwh₁.2.2
  · intro σ k hk; cases σ
    · exact hwd₀ k hk
    · exact hwd₁ k hk


/-- **The pin-level conclusion at a pin whose source windows are the zero board.**  With `ZD` in
the role of the mark, the heads of the mate at the pin and the shape of its two caps are those of
`MixedLivePinCaps ZD`. -/
theorem mixed_zero_pin_caps {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) {Z : Diagram} (hZc : IsConnectedSkew Z) (hZs : span Z = χ.ω.width)
    (hts : t < s) (hbX : betaX Z = insert t ((betaX χ.ω.W).erase s))
    (hbY : betaY Z = betaY χ.ω.W) (hZr : (cellProfile Z).1 = (cellProfile χ.ω.W).1)
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hbit : ordinarySourceLiveBit χ.D (j : ℤ) = false)
    (hbit' : ordinarySourceLiveBit χ.D ((span χ.D - j : ℕ) : ℤ) = false) :
    MixedLivePinCaps Z H χ.ω.width χ.ω.period.toNat
      (fun σ => mixedCapCols (mixedCalibratedRead H σ) χ.ω.width)
      (fun σ => mixedCapRows (mixedCalibratedRead H σ) χ.ω.width) j := by
  classical
  obtain ⟨U', hU'c, hU'sp, hU'S, hU'w⟩ := mixed_zero_mate_windows hχ hW hc hI hph hF hNF hH hs hNH
    hZc hZs hts hbX hbY hj hjM hbit hbit'
  obtain ⟨hM, hw0, hpw, hSF, hSH, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hspF : span (χ.ω.compose χ.D) = span χ.D * χ.ω.period.toNat + χ.ω.width := hSF
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hspF
  have hN' : span χ.D * χ.ω.period.toNat ≤ N + 1 := by omega
  have hωLN : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hWc : IsConnectedSkew χ.ω.W := hωLN.nonemptyMark.2.1
  have hQ : (cellProfile Z).2.xi 0 = (χ.ω.width : ℤ) := by
    rw [← SkewRibbonPeriod.span_eq_xi_zero hZc, hZs]
  obtain ⟨α, hα⟩ : ∃ α : markedCapLowerField χ.ω.width,
      noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile Z).2 :=
    ⟨_, (ordinary_no_tail_intrinsic_anchor (cellProfile Z).2 hQ hw0).2⟩
  have hZrc : IsConnectedSkew (rotate Z) := isConnectedSkew_rotate hZc
  have hcapF : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cF.2 0 (by omega)
  have hcapFr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cFr.2 0 (by omega)
  have hcapH : HasPhysicalSquareCutBefore H (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cH.2 0 (by omega)
  have hcapHr : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cHr.2 0 (by omega)
  have hjc : ∀ (G : Diagram) (cG : OrdinaryRibbonGridCuts G (span χ.D) χ.ω.period.toNat χ.ω.width)
      (hc0 : HasPhysicalSquareCutBefore G (χ.ω.width + 1)),
      TtsPinCuts G χ.ω.period.toNat χ.ω.width j := fun G cG hc0 =>
    ⟨hc0, cG.1 j hj hjM.le, by simpa only [Nat.add_assoc] using cG.2 j hjM⟩
  have hDsC : ∀ σ : Bool, IsConnectedSkew (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF σ).diagram
    | false => hF
    | true => isConnectedSkew_rotate hF
  have hDC : ∀ σ : Bool, IsConnectedSkew (oneTailOriginalRead H hH hNH σ).diagram
    | false => hH
    | true => isConnectedSkew_rotate hH
  have cutsS : ∀ σ : Bool,
      TtsPinCuts (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF σ).diagram χ.ω.period.toNat
        χ.ω.width j
    | false => hjc _ cF hcapF
    | true => hjc _ cFr hcapFr
  have cuts : ∀ σ : Bool,
      TtsPinCuts (oneTailOriginalRead H hH hNH σ).diagram χ.ω.period.toNat χ.ω.width j
    | false => hjc _ cH hcapH
    | true => hjc _ cHr hcapHr
  let capS : ∀ σ : Bool, OneTailActualCap
      (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF σ).diagram χ.ω.width
    | false => OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcapF
    | true => OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcapFr
  let US : Bool → Diagram := fun σ => if σ then rotate Z else Z
  have hUS : ∀ σ, IsConnectedSkew (US σ)
    | false => hZc
    | true => hZrc
  have hspUS : ∀ σ, span (US σ) = χ.ω.width
    | false => hZs
    | true => span_rotate.trans hZs
  have hSS : ∀ σ, cellSchur (US σ) = cellSchur Z
    | false => rfl
    | true => cellSchur_rotate _
  have hwordS : ∀ σ (k : ℕ), k ≤ χ.ω.width →
      Xw (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF σ).diagram
          ((j * χ.ω.period.toNat + k : ℕ) : ℤ) = Xw (US σ) k ∧
        Yw (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF σ).diagram
          ((j * χ.ω.period.toNat + k : ℕ) : ℤ) = Yw (US σ) k
    | false, k, hk => mixed_zero_window_words hχ hW hc hI hph rfl hZc hZs hts hbX hbY hj hjM hbit hk
    | true, k, hk => mixed_turned_window_of_forward hF hspF rfl hZc hZs hjM
        (fun k' hk' => mixed_zero_window_words hχ hW hc hI hph rfl hZc hZs hts hbX hbY
          (j := span χ.D - j) (by omega) (by omega) hbit' hk') hk
  have hcapX : ∀ σ (x : ℕ), 1 ≤ x → x ≤ χ.ω.width →
      Xw (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF σ).diagram (x : ℤ) = 1 →
      Xw (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF σ).diagram
        ((j * χ.ω.period.toNat + x : ℕ) : ℤ) = 1
    | false, x, h1, h2, h =>
      mixed_zero_capX hχ hW hc hI hph rfl hZc hZs hts hbX hbY hj hjM hbit h2 h
    | true, x, h1, h2, h => mixed_live_turned_capX hχ hW hc hph hF rfl hspF hj hjM h2 h
  have hcapY : ∀ σ (y : ℕ), 1 ≤ y → y ≤ χ.ω.width →
      Yw (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF σ).diagram
        ((j * χ.ω.period.toNat + y : ℕ) : ℤ) = 1 →
      Yw (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF σ).diagram (y : ℤ) = 1
    | false, y, h1, h2, h => mixed_zero_capY hχ hW hc hph rfl hjM.le h2 h
    | true, y, h1, h2, h => mixed_zero_turned_capY hχ hW hc hI hph hF rfl hspF hZc hZs hts hbX hbY
        hj hjM hbit' h2 h
  have hband := ordinary_one_tail_original_band_pair hF hH hs hNF hNH hN hpw hjM
  have hDg : ∀ σ : Bool, (oneTailOriginalRead H hH hNH σ).diagram = if σ then rotate H else H :=
    fun σ => by cases σ <;> rfl
  have hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    xi_zero_of_span hF hNF
  have hHT : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ) := xi_zero_of_span hH hNH
  have hHrT : (cellProfile (rotate H)).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    xi_zero_of_span (isConnectedSkew_rotate hH) (span_rotate.trans hNH)
  have hwN : χ.ω.width < N + 1 := by
    have := Nat.mul_le_mul_right χ.ω.period.toNat (show 1 ≤ span χ.D by omega)
    omega
  let A : ∀ σ : Bool, OneTailActualCap (if σ then rotate H else H) χ.ω.width
    | false => OneTailActualCap.ofCut H χ.ω.width hcapH
    | true => OneTailActualCap.ofCut (rotate H) χ.ω.width hcapHr
  have hword' : ∀ σ (k : ℕ), k ≤ χ.ω.width →
      Xw (oneTailOriginalRead H hH hNH σ).diagram ((j * χ.ω.period.toNat + k : ℕ) : ℤ) =
          Xw (U' σ) k ∧
        Yw (oneTailOriginalRead H hH hNH σ).diagram ((j * χ.ω.period.toNat + k : ℕ) : ℤ) =
          Yw (U' σ) k := by
    intro σ k hk
    have := hU'w σ k hk
    cases σ <;> exact this
  obtain ⟨S, E, R, Fpair, Hhead, v, hE, hEw, hS1, hCoe, hPair, hF2, hh, hv, hprod, hdict⟩ :=
    mixed_live_pin_branch_data_flags (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF)
      (oneTailOriginalRead H hH hNH) hDsC hDC hN' hw0 hpw hj hjM cutsS cuts capS
      (Dg := fun σ => if σ then rotate H else H) hDg A hUS hU'c hZc hspUS hU'sp hZs hSS hU'S
      hwordS hword' hcapX hcapY α hα hband
  -- the trace of the source caps
  have hm := ordinary_one_tail_original_true_cap_pair hF hH hs hNF hNH hN hpw hM cF cFr cH cHr
    (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcapF)
    (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcapFr) (A false) (A true)
  obtain ⟨hcA, hcB⟩ := mixed_c_source_cap_cols_card hχ hW hc hph hF hNF hFTop hwN hcapF hcapFr
  let source : ∀ σ : Bool, OneTailActualCap (if σ then rotate (χ.ω.compose χ.D)
      else χ.ω.compose χ.D) χ.ω.width :=
    fun σ => Bool.rec (motive := fun σ => OneTailActualCap (if σ then rotate (χ.ω.compose χ.D)
      else χ.ω.compose χ.D) χ.ω.width)
      (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcapF)
      (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcapFr) σ
  have hTrace := trace_paired_live_caps (fun τ => (source τ).physicalBoard.inverse)
    (fun τ => (source τ).no_zero) (fun τ => (source τ).physicalBoard.inverse_mul_raw)
  change -Matrix.trace ((liveCapNormalized (source false).physicalBoard.inverse
      (source false).no_zero + liveCapNormalized (source true).physicalBoard.inverse
      (source true).no_zero) * rawBeforePole χ.ω.width) =
    (((source false).cols.card + (source true).cols.card : ℕ) : PhysicalCoframeField) at hTrace
  have hRank : (source false).cols.card + (source true).cols.card =
      (cellProfile Z).1 + ((cellProfile Z).1 + 1) := by
    change (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcapF).cols.card +
      (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcapFr).cols.card = _
    rw [hcA, hcB, hZr]
  rw [← hm, hRank] at hTrace
  have hcaps := mixed_live_cap_assembly_two hw0 E hE hEw α (fun τ => (A τ).rows)
    (fun τ => (A τ).cols) (fun τ => (A τ).lowerInverse) (fun τ => (A τ).no_zero)
    (fun τ => (A τ).lower_inverse_laws.1) (fun τ => (A τ).lower_inverse_laws.2)
    R S hS1 hCoe Fpair Hhead hPair (v false) (v true) hF2 (hh false) (hh true)
    (hv false) (hv true) (hprod false) (hprod true) hTrace
  have hfl : ∀ σ : Bool, (A σ).rows.map Fin.valEmbedding =
        mixedCapRows (mixedCalibratedRead H σ) χ.ω.width ∧
      (A σ).cols.map Fin.valEmbedding = mixedCapCols (mixedCalibratedRead H σ) χ.ω.width
    | false => mixed_cap_map_flags hH hHT hwN hcapH
    | true => mixed_cap_map_flags (isConnectedSkew_rotate hH) hHrT hwN hcapHr
  obtain ⟨τ, hτ1, hτ2⟩ := hcaps
  refine ⟨E, U', hU'c, hU'sp, hU'S, hU'w, hE, hEw, hdict, τ, ?_, ?_⟩
  · obtain ⟨hc1, a, ha, hna, hr⟩ := hτ1
    beta_reduce
    refine ⟨by rw [← (hfl τ).2]; exact hc1, a, ha, by rw [← (hfl τ).1]; exact hna, ?_⟩
    rw [← (hfl τ).1]; exact hr
  · obtain ⟨u, hu, hc2, hr2⟩ := hτ2
    beta_reduce
    refine ⟨u, hu, by rw [← (hfl (!τ)).2]; exact hc2, ?_⟩
    rw [← (hfl (!τ)).1]; exact hr2


/-- **The pin-level data of an all-east mixed (c) chart with a connected spanning zero board.** -/
theorem mixed_spanning_pin_data : MixedSpanningPinData := by
  classical
  intro H χ N hχ hW hc hI s t hph hF hNF hH hs hNH hAE hM2 hSZ
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hWc : IsConnectedSkew χ.ω.W := hω.nonemptyMark.2.1
  have hts : t < s := hω.phases_lt (Or.inl hc) hph
  obtain ⟨hXs, hXt⟩ := mixed_c_mark_contacts hω hc hph
  obtain ⟨ht0, hpos⟩ := hSZ hph
  have hspW : (span χ.ω.W : ℤ) = χ.ω.width := rfl
  have hs1 : 1 ≤ s := hph.1
  have hsw : s ≤ χ.ω.width := hph.2.1
  have hsm : s ∈ betaX χ.ω.W := by
    rw [mem_betaX_iff_Xw hWc]
    exact ⟨hs1, by omega, hXs⟩
  have htm : t ∉ betaX χ.ω.W := by
    intro h
    have := ((mem_betaX_iff_Xw hWc t).mp h).2.2
    omega
  obtain ⟨ZD, hZc, hZs, hbX, hbY, hcard, hrk⟩ := mixed_zero_board hWc rfl hsm hsw hts htm ht0 hpos
  refine ⟨ZD, hZc, hZs, hcard, fun j hj hjM => ?_⟩
  exact mixed_zero_pin_caps hχ hW hc hI hph hF hNF hH hs hNH hZc hZs hts hbX hbY hrk hj hjM
    (hAE j hj hjM) (hAE (span χ.D - j) (by omega) (by omega))

end ZeroMate

/-- **The literal native data of the all-east mate with a connected spanning zero board.** -/
theorem mixed_spanning_native_data : MixedSpanningNative :=
  mixed_spanning_native_of_pin_data mixed_spanning_pin_data

/-- **The marked return on the spanning shape.** -/
theorem mixed_spanning_return_data : MixedShapeReturn MixedSpanningShape :=
  mixed_spanning_return_of_native mixed_spanning_native_data

/-- **The chart exit of the spanning shape from the band decomposition and the unit exclusion.** -/
theorem mixedSpanningExit_of_data (hD : MixedSpanningDecomposition)
    (hunit : MixedSpanningUnitExcluded)
    {F H : Diagram} {χ : Chart} (hχ : χ.IsSourceMinimal F) (hH : IsConnectedSkew H)
    (hs : cellSchur F = cellSchur H) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    (hmix : RibbonMixedCase χ) (hP : MixedSpanningShape χ) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H :=
  mixedSpanningExit_of_decomposition mixed_spanning_pin_data hD hunit hχ hH hs hI hmix hP

end SkewRestorationBash
