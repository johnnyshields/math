/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpZeroPinFlags
import SkewRestorationBash.Exit.RibbonOrdinaryAsymFlagWords
import SkewRestorationBash.Exit.RibbonOrdinaryNoTailStationary

/-!
# The words of the mate at a pin that is zero in both readings

At such a pin the window of the mate has the row word of the first window and the column word of
the last window.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction

section ZeroPinWords

variable {w : ℕ}

/-- A row of the whole proper board inside a window with a positive coordinate is an `Xw` one. -/
theorem tts_window_row_iff_Xw (D : Diagram) (hD : IsConnectedSkew D) {n a : ℕ}
    (hN : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (h : a + (w + 1) ≤ n + 1)
    (x : Fin (w + 1)) (h1 : 1 ≤ a + x.val) :
    strideWindow h x ∈ Set.range (wholeProperRows (cellProfile D).2 hN) ↔
      Xw D ((a + x.val : ℕ) : ℤ) = 1 :=
  proper_row_mem_iff_Xw D hD hN h1 (by have := x.isLt; omega) _

/-- A column of the whole proper board inside a window with a positive coordinate is a `Yw` one. -/
theorem tts_window_col_iff_Yw (D : Diagram) (hD : IsConnectedSkew D) {n a : ℕ}
    (hN : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (h : a + (w + 1) ≤ n + 1)
    (x : Fin (w + 1)) (h1 : 1 ≤ a + x.val) :
    strideWindow h x ∈ Set.range (wholeProperCols (cellProfile D).2 hN) ↔
      Yw D ((a + x.val : ℕ) : ℤ) = 1 :=
  proper_col_mem_iff_Yw D hD hN h1 (by have := x.isLt; omega) _

/-- The zero coordinate is no row of the whole proper board. -/
theorem tts_window_row_zero {D : Diagram} {n : ℕ}
    (hN : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (h : 0 + (w + 1) ≤ n + 1) :
    strideWindow h (0 : Fin (w + 1)) ∉ Set.range (wholeProperRows (cellProfile D).2 hN) := by
  rintro ⟨i, hi⟩
  exact whole_proper_rows_ne_zero _ hN i (hi.trans (Fin.ext rfl))

end ZeroPinWords

/-- **The words of the mate at a double-zero pin.**  The row word of the window is that of the
first window and the column word that of the last window. -/
theorem tts_zero_zero_pin_words {H : Diagram} {χ : Chart} {N : ℕ} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H) (hph : χ.ω.IsPhases s t)
    (hTT : TwoTailSectorSp χ.ω s t)
    (hNF : span (χ.ω.compose χ.D) = N + 1) (hNH : span H = N + 1)
    (hna : ∀ j, 0 < j → j < span χ.D →
      ordinarySourceLiveBit χ.D j = ordinarySourceLiveBit (rotate χ.D) j)
    {j₀ : ℕ} (hj₀ : 0 < j₀) (hj₀M : j₀ < span χ.D)
    (hlf : ordinarySourceLiveBit χ.D j₀ = true)
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hbf : ordinarySourceLiveBit χ.D j = false) :
    ∀ c : ℤ, 0 ≤ c → c ≤ χ.ω.width →
      Xw H ((j : ℤ) * χ.ω.period.toNat + c) = Xw H c ∧
      Yw H ((j : ℤ) * χ.ω.period.toNat + c) =
        Yw H ((span χ.D : ℤ) * χ.ω.period.toNat + c) := by
  classical
  intro c hc0 hcw
  have hHr : IsConnectedSkew (rotate H) := isConnectedSkew_rotate hH
  obtain ⟨hM, hw0, hpw, hSF, hSH, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := by rw [← hNF]; exact hSF
  have hd₀ : HasPhysicalSquareCutBefore H (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cH.2 0 (by omega)
  have hd₁ : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cHr.2 0 (by omega)
  have hJ : j * χ.ω.period.toNat + (χ.ω.width + 1) ≤ N + 1 := by
    have hMul := Nat.mul_le_mul_right χ.ω.period.toNat (show j + 1 ≤ span χ.D by omega)
    rw [Nat.add_mul, one_mul] at hMul
    omega
  have ha0 : 0 + (χ.ω.width + 1) ≤ N + 1 := by omega
  have hjp : 0 < j * χ.ω.period.toNat := Nat.mul_pos hj (by omega)
  lift c to ℕ using hc0
  have hcw'' : c ≤ χ.ω.width := by exact_mod_cast hcw
  have hcw' : c < χ.ω.width + 1 := by omega
  let x : Fin (χ.ω.width + 1) := ⟨c, hcw'⟩
  have hfl := tts_zero_zero_pin_flags hχ hW hHH hI hH hs hph hTT hNF hNH hna hj₀ hj₀M hlf hj hjM
    hbf hd₀ hd₁ hJ x
  have hTopH : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (SkewRibbonPeriod.span_eq_xi_zero hH).symm.trans (by exact_mod_cast hNH)
  have hTopR : (cellProfile (rotate H)).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (SkewRibbonPeriod.span_eq_xi_zero hHr).symm.trans (by rw [span_rotate]; exact_mod_cast hNH)
  have hcap0 := one_tail_original_cap_flag_ranges (oneTailOriginalRead H hH hNH false)
    (OneTailActualCap.ofCut H χ.ω.width hd₀) hd₀ ha0 x
  have hcap1 := one_tail_original_cap_flag_ranges (oneTailOriginalRead H hH hNH true)
    (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁) hd₁ ha0 x.rev
  have hspH : (span H : ℤ) = ((span χ.D * χ.ω.period.toNat + χ.ω.width : ℕ) : ℤ) := by
    rw [hNH]; exact_mod_cast hN
  constructor
  · -- the row word
    have e1 : Xw H ((j : ℤ) * χ.ω.period.toNat + c) = 1 ↔
        strideWindow ha0 x ∈ Set.range (wholeProperRows (cellProfile H).2 hTopH) := by
      have e0 := tts_window_row_iff_Xw H hH hTopH hJ x (by simp only [x]; omega)
      have e0' : Xw H (((j * χ.ω.period.toNat + c : ℕ)) : ℤ) = 1 ↔
          strideWindow ha0 x ∈ Set.range (wholeProperRows (cellProfile H).2 hTopH) :=
        e0.symm.trans (hfl.1.trans hcap0.1.symm)
      push_cast at e0'
      exact e0'
    rcases eq_or_lt_of_le (Nat.zero_le c) with h0 | h0
    · -- the zero coordinate
      have hc : c = 0 := h0.symm
      have hn : ¬ Xw H ((j : ℤ) * χ.ω.period.toNat + c) = 1 := by
        rw [e1]
        have : x = 0 := Fin.ext hc
        rw [this]
        exact tts_window_row_zero hTopH ha0
      rcases Xw_bit hH (show 0 ≤ (j : ℤ) * χ.ω.period.toNat + c by positivity)
        (show (j : ℤ) * χ.ω.period.toNat + c ≤ span H by
          rw [hspH]; push_cast; have := Nat.mul_le_mul_right χ.ω.period.toNat
            (show j + 1 ≤ span χ.D by omega)
          rw [Nat.add_mul, one_mul] at this
          have h2 : (((j * χ.ω.period.toNat + χ.ω.period.toNat : ℕ)) : ℤ) ≤ ((span χ.D *
            χ.ω.period.toNat : ℕ) : ℤ) := by exact_mod_cast this
          push_cast at h2; omega) with h | h
      · rw [h]; subst hc; simp [Xw_zero]
      · exact absurd h hn
    · -- a positive coordinate
      have e2 := tts_window_row_iff_Xw H hH hTopH ha0 x (by simp only [x]; omega)
      rw [zero_add] at e2
      have e3 : Xw H (c : ℤ) = 1 ↔ Xw H ((j : ℤ) * χ.ω.period.toNat + c) = 1 := by
        rw [e1, e2]
      rcases Xw_bit hH (show 0 ≤ (c : ℤ) by positivity)
          (show (c : ℤ) ≤ span H by rw [hspH]; push_cast; omega) with a | a <;>
        rcases Xw_bit hH (show 0 ≤ (j : ℤ) * χ.ω.period.toNat + c by positivity)
          (show (j : ℤ) * χ.ω.period.toNat + c ≤ span H by
            rw [hspH]; push_cast
            have := Nat.mul_le_mul_right χ.ω.period.toNat (show j + 1 ≤ span χ.D by omega)
            rw [Nat.add_mul, one_mul] at this
            have h2 : (((j * χ.ω.period.toNat + χ.ω.period.toNat : ℕ)) : ℤ) ≤ ((span χ.D *
              χ.ω.period.toNat : ℕ) : ℤ) := by exact_mod_cast this
            push_cast at h2; omega) with b | b
      · rw [a, b]
      · exfalso; have := e3.mpr b; omega
      · exfalso; have := e3.mp a; omega
      · rw [a, b]
  · -- the column word
    have hxr : (x.rev : Fin (χ.ω.width + 1)).val = χ.ω.width - c := by
      simp only [Fin.val_rev, x]; omega
    have f1 : Yw H ((j : ℤ) * χ.ω.period.toNat + c) = 1 ↔
        strideWindow ha0 x.rev ∈ Set.range (wholeProperRows (cellProfile (rotate H)).2 hTopR) := by
      have e0 := tts_window_col_iff_Yw H hH hTopH hJ x (by simp only [x]; omega)
      have e0' : Yw H (((j * χ.ω.period.toNat + c : ℕ)) : ℤ) = 1 ↔
          strideWindow ha0 x.rev ∈ Set.range (wholeProperRows (cellProfile (rotate H)).2 hTopR) :=
        e0.symm.trans (hfl.2.trans hcap1.1.symm)
      push_cast at e0'
      exact e0'
    have hbitJ : Yw H ((j : ℤ) * χ.ω.period.toNat + c) = 0 ∨
        Yw H ((j : ℤ) * χ.ω.period.toNat + c) = 1 := by
      apply Yw_bit hH (by positivity)
      rw [hspH]; push_cast
      have := Nat.mul_le_mul_right χ.ω.period.toNat (show j + 1 ≤ span χ.D by omega)
      rw [Nat.add_mul, one_mul] at this
      have h2 : (((j * χ.ω.period.toNat + χ.ω.period.toNat : ℕ)) : ℤ) ≤ ((span χ.D *
        χ.ω.period.toNat : ℕ) : ℤ) := by exact_mod_cast this
      push_cast at h2; omega
    have hMp : ((span χ.D : ℤ) * χ.ω.period.toNat + c) =
        (span H : ℤ) - ((χ.ω.width - c : ℕ) : ℤ) := by
      rw [hspH]; push_cast
      rw [Nat.cast_sub hcw'']; ring
    rcases Nat.eq_or_lt_of_le hcw'' with hcw0 | hclt
    · -- the last coordinate
      have hn : ¬ Yw H ((j : ℤ) * χ.ω.period.toNat + c) = 1 := by
        rw [f1]
        have : x.rev = 0 := Fin.ext (by rw [hxr, Fin.val_zero]; omega)
        rw [this]
        exact tts_window_row_zero hTopR ha0
      have hy0 : Yw H ((j : ℤ) * χ.ω.period.toNat + c) = 0 := by
        rcases hbitJ with h | h
        · exact h
        · exact absurd h hn
      rw [hy0, hMp, hcw0]
      simp only [Nat.sub_self, Nat.cast_zero, sub_zero]
      exact (Yw_span (span_pos hH)).symm
    · have e2 := tts_window_row_iff_Xw (rotate H) hHr hTopR ha0 x.rev
        (by rw [hxr]; omega)
      have e3 : Yw H ((j : ℤ) * χ.ω.period.toNat + c) = 1 ↔
          Yw H ((span χ.D : ℤ) * χ.ω.period.toNat + c) = 1 := by
        rw [f1, e2, hMp, zero_add, hxr]
        rw [Xw_rotate_eq hH (by positivity) (by rw [hspH]; push_cast; omega)]
      have hbitM : Yw H ((span χ.D : ℤ) * χ.ω.period.toNat + c) = 0 ∨
          Yw H ((span χ.D : ℤ) * χ.ω.period.toNat + c) = 1 := by
        apply Yw_bit hH (by positivity)
        rw [hspH]; push_cast; omega
      rcases hbitJ with a | a <;> rcases hbitM with b | b
      · rw [a, b]
      · exfalso; have := e3.mpr b; omega
      · exfalso; have := e3.mp a; omega
      · rw [a, b]

end SkewRestorationBash
