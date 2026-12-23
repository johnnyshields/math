/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TwoTailSplitSource
import SkewRestorationBash.Exit.AllEastInteriorWords
import SkewRestorationBash.Exit.TwoTailZeroPinPackage
import SkewRestorationBash.Exit.SplitZeroGeometry

/-!
# The word package of the split-zero sector from its flag moves

In the all-east two-tail sector with a nonspanning native zero board and every interior pin zero
in both readings, the flag moves of both readings (equal row lists of cap and first pin, one
column replaced by `0`) and the stationarity of the interior bands give the word package of a
zero-pin sector: a connected overlap whose first window deletes a row slot and whose last window
deletes a column slot, with every interior pin the overlap with the slot pair deleted.  The
replaced columns satisfy \(t_F+t_T+s=w+t\), and \(t<s\) by the split geometry, so the extra
column precedes the extra row.

The paper (`subsec:uniform-entering-edge-e46`): "Form the actual connected candidate mark \(U\) by
adjoining column \(t'\) and row \(s'\) to the actual \(Z\)."

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- **The deleted column of a split native zero board precedes the deleted row.** -/
theorem tts_split_t_lt_s {χ : Chart} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hph : χ.ω.IsPhases s t) (ht0 : 0 < t)
    (hs0 : s < χ.ω.widthZ) (hnon : ¬ OrdinaryZeroSpans χ.ω.W s t) : t < s := by
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hD : IsConnectedSkew χ.D := hχ.1.1
  have hp2 : 2 ≤ χ.ω.period := by
    rw [← hω.1.period_toNat_cast]
    exact_mod_cast hχ.1.two_le_period
  have hWc : IsConnectedSkew χ.ω.W := hω.nonemptyMark.2.1
  have hContacts := ordinary_source_hh_live_contacts hω hD hHH hp2 hph
  have hsW : s ∈ SkewRibbonPeriod.betaX χ.ω.W := by
    rw [SkewRibbonPeriod.mem_betaX_iff_Xw hWc]
    exact ⟨hph.1, by change s ≤ (χ.ω.width : ℤ); exact hph.2.1, hContacts.1⟩
  have htW : t ∈ SkewRibbonPeriod.betaY χ.ω.W := by
    rw [SkewRibbonPeriod.mem_betaY_iff_Yw hWc]
    exact ⟨hph.2.2.1, hph.2.2.2.1, hContacts.2⟩
  have e1 : SkewRibbonPeriod.betaX χ.ω.W = ordinaryFullRows χ.ω.W := by
    ext i
    simp only [SkewRibbonPeriod.betaX, SkewRibbonPeriod.mem_xi_iff_word hWc, ordinaryFullRows,
      Finset.mem_insert, SkewRibbonPeriod.Response.mem_flagI]
  have e2 : SkewRibbonPeriod.betaY χ.ω.W = ordinaryFullCols χ.ω.W := by
    ext i
    simp only [SkewRibbonPeriod.betaY, SkewRibbonPeriod.mem_zeta_iff_word hWc, ordinaryFullCols,
      Finset.mem_insert, SkewRibbonPeriod.Response.mem_flagC]
  have hsI : s ∈ SkewRibbonPeriod.Response.flagI χ.ω.W := by
    rw [e1] at hsW
    rcases Finset.mem_insert.mp hsW with h | h
    · exfalso
      have : s < (span χ.ω.W : ℤ) := hs0
      omega
    · exact h
  have htC : t ∈ SkewRibbonPeriod.Response.flagC χ.ω.W := by
    rw [e2] at htW
    rcases Finset.mem_insert.mp htW with h | h
    · omega
    · exact h
  exact (ordinary_split_zero_components hWc hsI htC hnon).1

set_option maxHeartbeats 6400000 in
-- The assembly runs through the exported board and window data.
/-- **The word package of the split-zero sector, from the flag moves and the stationarity of the
interior bands.** -/
theorem tts_split_package_of_flags {H : Diagram} {χ : Chart} {N : ℕ} {s₀ t₀ : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H) (hph : χ.ω.IsPhases s₀ t₀)
    (hTT : TwoTailSector χ.ω s₀ t₀)
    (hNF : span (χ.ω.compose χ.D) = N + 1) (hNH : span H = N + 1)
    (hz0 : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    (hFlags : AllEastFlagMoves H χ hH hNH)
    (hMark : ∀ (σ : Bool) (j k : ℕ), 0 < j → j < span χ.D → 0 < k → k < span χ.D →
      ∀ x y : Fin (χ.ω.width + 1), x ≤ y →
        oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width j x y =
          oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width k x y) :
    tts_ZeroPinPackage H χ := by
  classical
  have hF : IsConnectedSkew (χ.ω.compose χ.D) := isConnectedSkew_of_isSourceMinimal hχ
  obtain ⟨hs0, ht0, hnon⟩ := hTT
  obtain ⟨t, t', htF, htT, hsep⟩ := tts_split_separation_of_flags hχ hW hHH hI hph ht0 hF hNF hH hs
    hNH hz0 hFlags hMark
  have hs1 : 1 ≤ s₀ := hph.1
  have hts : t₀ < s₀ := tts_split_t_lt_s hχ hW hHH hph ht0 hs0 hnon
  have hrowsA := hFlags.1
  obtain ⟨hM, hw0, hwp, hFspan, -, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  set p := χ.ω.period.toNat with hp
  set w := χ.ω.width with hw'
  set M := span χ.D with hMdef
  have hN : N + 1 = M * p + w := hNF.symm.trans hFspan
  have hspH : span H = M * p + w := by rw [hNH]; exact hN
  have hspZ : (span H : ℤ) = ((M * p + w : ℕ) : ℤ) := by rw [hspH]
  have hHr : IsConnectedSkew (rotate H) := isConnectedSkew_rotate hH
  have ht : t ≤ w := by omega
  have ht' : t' < w := by omega
  have hle : ∀ j k : ℕ, j ≤ M → k ≤ w → j * p + k ≤ span H := by
    intro j k hj hk
    have := Nat.mul_le_mul_right p hj
    omega
  have hbX : ∀ n : ℕ, n ≤ span H → Xw H (n : ℤ) = 0 ∨ Xw H (n : ℤ) = 1 :=
    fun n hn => Xw_bit hH (by positivity) (by exact_mod_cast hn)
  have hbY : ∀ n : ℕ, n ≤ span H → Yw H (n : ℤ) = 0 ∨ Yw H (n : ℤ) = 1 :=
    fun n hn => Yw_bit hH (by positivity) (by exact_mod_cast hn)
  -- the pin words
  have hpin : ∀ j : ℕ, 0 < j → j < M → ∀ x : ℕ, x ≤ w →
      Xw H ((j * p + x : ℕ) : ℤ) = Xw H ((1 * p + x : ℕ) : ℤ) ∧
        Yw H ((j * p + x : ℕ) : ℤ) = Yw H ((1 * p + x : ℕ) : ℤ) := by
    intro j hj hjM
    exact one_tail_pin_words_eq_of_upper hH (oneTailOriginalRead H hH hNH false).top hN hwp cH hj
      hjM one_pos (by omega)
      (fun x y hxy => hMark false j 1 hj hjM one_pos (by omega) x y hxy)
  -- the window relations of both readings
  obtain ⟨hXF0, hYF0, hY0F0⟩ := window_relations (hrowsA false) htF
  have hXF : ∀ x : ℕ, x ≤ w →
      (Xw H (x : ℤ) = 1 ↔ Xw H ((1 * p + x : ℕ) : ℤ) = 1) := hXF0
  have hYF : ∀ x : ℕ, x ≤ w →
      (Yw H (x : ℤ) = 1 ↔ (Yw H ((1 * p + x : ℕ) : ℤ) = 1 ∨ x = t)) := hYF0
  have hY0F : Yw H ((1 * p + t : ℕ) : ℤ) ≠ 1 := hY0F0
  obtain ⟨hXT0, hYT0, hY0T0⟩ := window_relations (hrowsA true) htT
  have hXT : ∀ x : ℕ, x ≤ w →
      (Xw (rotate H) (x : ℤ) = 1 ↔ Xw (rotate H) ((1 * p + x : ℕ) : ℤ) = 1) := hXT0
  have hYT : ∀ x : ℕ, x ≤ w →
      (Yw (rotate H) (x : ℤ) = 1 ↔ (Yw (rotate H) ((1 * p + x : ℕ) : ℤ) = 1 ∨ x = t')) := hYT0
  have hY0T : Yw (rotate H) ((1 * p + t' : ℕ) : ℤ) ≠ 1 := hY0T0
  -- the first pin and its lists
  obtain ⟨hgf, Bf, Cf, hBf, hCf, -, -⟩ := read_boards hH
    (hT := (oneTailOriginalRead H hH hNH false).top) hN hwp cH (j := 1) one_pos (by omega)
  let SX : Finset ℤ := Bf.rows.image (fun i : Fin (w + 1) => (i.val : ℤ))
  let SY : Finset ℤ := Bf.cols.image (fun i : Fin (w + 1) => (i.val : ℤ))
  have hinj : Function.Injective (fun i : Fin (w + 1) => (i.val : ℤ)) :=
    fun a b (h : (a.val : ℤ) = b.val) => Fin.ext (by exact_mod_cast h)
  have hSXm : ∀ k : ℕ, k ≤ w → ((k : ℤ) ∈ SX ↔ Xw H ((1 * p + k : ℕ) : ℤ) = 1) := by
    intro k hk
    rw [mem_image_val]
    constructor
    · rintro ⟨h, hm⟩
      exact (hBf ⟨k, h⟩).1.mp hm
    · intro h
      exact ⟨by omega, (hBf ⟨k, by omega⟩).1.mpr h⟩
  have hSYm : ∀ k : ℕ, k ≤ w → ((k : ℤ) ∈ SY ↔ Yw H ((1 * p + k : ℕ) : ℤ) = 1) := by
    intro k hk
    rw [mem_image_val]
    constructor
    · rintro ⟨h, hm⟩
      exact (hBf ⟨k, h⟩).2.mp hm
    · intro h
      exact ⟨by omega, (hBf ⟨k, by omega⟩).2.mpr h⟩
  have hcard : SX.card = SY.card := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_image_of_injective _ hinj]
    exact Bf.card_rows_eq_card_cols
  have hSXb : ∀ x ∈ SX, 0 ≤ x ∧ x ≤ w := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    have := i.isLt
    exact ⟨by positivity, by omega⟩
  have hSYb : ∀ y ∈ SY, 0 ≤ y ∧ y ≤ w := by
    intro y hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
    have := i.isLt
    exact ⟨by positivity, by omega⟩
  -- the lists of the first window and the pins
  have hH1 : ∀ k : ℕ, k ≤ w →
      Xw H (k : ℤ) = (if (k : ℤ) ∈ SX then 1 else 0) ∧
      Yw H (k : ℤ) = (if ((k : ℤ) ∈ SY ∨ k = t) then 1 else 0) := by
    intro k hk
    refine ⟨word_ite (hbX k (by omega)) ?_, word_ite (hbY k (by omega)) ?_⟩
    · rw [hSXm k hk]; exact hXF k hk
    · rw [hSYm k hk]; exact hYF k hk
  have hH3 : ∀ j : ℕ, 0 < j → j < M → ∀ k : ℕ, k ≤ w →
      Xw H ((j * p + k : ℕ) : ℤ) = (if (k : ℤ) ∈ SX then 1 else 0) ∧
      Yw H ((j * p + k : ℕ) : ℤ) = (if (k : ℤ) ∈ SY then 1 else 0) := by
    intro j hj hjM k hk
    have hv := hle j k hjM.le hk
    obtain ⟨e1, e2⟩ := hpin j hj hjM k hk
    refine ⟨word_ite (hbX _ hv) ?_, word_ite (hbY _ hv) ?_⟩
    · rw [e1, hSXm k hk]
    · rw [e2, hSYm k hk]
  -- the lists of the last window, through the turned reading
  have hlast : ∀ k : ℕ, k ≤ w →
      Xw H ((M * p + k : ℕ) : ℤ) = (if ((k : ℤ) ∈ SX ∨ k = w - t') then 1 else 0) ∧
      Yw H ((M * p + k : ℕ) : ℤ) = (if (k : ℤ) ∈ SY then 1 else 0) := by
    intro k hk
    have hv : M * p + k ≤ span H := by omega
    have hrot := terminal_closed_words_rotate hH (x := ((M * p + k : ℕ) : ℤ)) (by positivity)
      (by exact_mod_cast hv)
    have hpos : (span H : ℤ) - ((M * p + k : ℕ) : ℤ) = ((w - k : ℕ) : ℤ) := by
      rw [hspZ]
      push_cast [Nat.cast_sub hk]
      ring
    rw [hpos] at hrot
    have hrefl := reflect_pin_words hH hspH (j := M - 1) (j' := 1) (by omega) (x := w - k)
      (by omega)
    have hq : w - (w - k) = k := by omega
    rw [hq] at hrefl
    obtain ⟨e1, e2⟩ := hpin (M - 1) (by omega) (by omega) k hk
    refine ⟨word_ite (hbX _ hv) ?_, word_ite (hbY _ hv) ?_⟩
    · rw [← hrot.2, hYT (w - k) (by omega), hrefl.2, e1, hSXm k hk]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (by omega)
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (by omega)
    · rw [← hrot.1, hXT (w - k) (by omega), hrefl.1, e2, hSYm k hk]
  -- the extra positions are absent from the pin lists
  have hsxn : ((w - t' : ℕ) : ℤ) ∉ SX := by
    rw [hSXm _ (by omega)]
    have hrefl := reflect_pin_words hH hspH (j := M - 1) (j' := 1) (by omega) (x := t')
      (by omega)
    obtain ⟨e1, -⟩ := hpin (M - 1) (by omega) (by omega) (w - t') (by omega)
    rw [← e1, ← hrefl.2]
    exact hY0T
  have htxn : (t : ℤ) ∉ SY := by
    rw [hSYm t ht]
    exact hY0F
  obtain ⟨⟨U, x, y, hU, hUs, hx0, hxw, hy0, hyw, hcal⟩, hall⟩ :=
    chart_words_of_lists_right (M := M) (p := p) (w := w) (sx := w - t') (tx := t) (SX := SX)
      (SY := SY) hH hspH hw0 hSXb hSYb hcard (by omega) (by omega) (by omega) hsxn htxn hH1
      (fun k hk => hlast k hk) hH3
  refine ⟨U, x, y, hU, hUs, hx0, hxw, hy0, hyw, hcal, ?_⟩
  intro j hj hjM c hc
  have := hall U x y hU hUs hcal (j : ℤ) (by exact_mod_cast hj) (by exact_mod_cast hjM) (c : ℤ)
    (by positivity) (by exact_mod_cast hc)
  push_cast
  exact this

end SkewRestorationBash
