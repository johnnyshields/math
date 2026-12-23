/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.OrdinaryNoTailsPanels

/-!
# Reading the actual connected panel at a nonzero upper corner

The upper entry crosses every intermediate cut. A nonzero observation forces
at least two cells in the original diagonals inside its interval, while the
paid exterior cuts have height one. Subtracting that baseline gives the
connected local board directly from its actual closed words.
-/

open scoped Matrix

namespace SkewRestorationClock

open SkewGluing

/-- A genuinely occupied full corner on a real internal marked window gives a
connected local diagram with precisely the actual original flags, including
its first column and last row. No assumption on the mate's local chart or
on a hypothetical connected representative is used. -/
theorem ordinary_no_tail_read_live_panel {n a w : ℕ} (D : NoTailRead n)
    (hD : IsConnectedSkew D.diagram) (ha : 0 < a) (hw : 0 < w)
    (h : a + (w + 1) ≤ n + 1)
    (c₀ : HasPhysicalSquareCutBefore D.diagram a)
    (c₁ : HasPhysicalSquareCutBefore D.diagram (a + w + 1))
    (hLive : D.Q (strideWindow h 0) (strideWindow h (Fin.last w)) ≠ 0) :
    ∃ U : Diagram, IsConnectedSkew U ∧ span U = w ∧
      ∀ k : ℕ, k ≤ w →
        Xw D.diagram ((a + k : ℕ) : ℤ) = Xw U k ∧
          Yw D.diagram ((a + k : ℕ) : ℤ) = Yw U k := by
  let H := D.diagram
  let b := a + w
  have hTop : span H = n + 1 := by
    have hI := (SkewRibbonPeriod.span_eq_xi_zero hD).trans D.top
    exact_mod_cast hI
  have hb : b < span H := by rw [hTop]; change a + w < _; omega
  have hHigh : ∀ i < w, 2 ≤ hwd H ((a + i : ℕ) : ℤ) := by
    intro i hi
    have hK : a + i < span H := by
      change a + w < span H at hb
      omega
    have hpos := hwd_pos hD (by positivity : (0 : ℤ) ≤ ((a + i : ℕ) : ℤ))
      (by exact_mod_cast hK)
    change 0 < hwd H ((a + i : ℕ) : ℤ) at hpos
    have hne : hwd H ((a + i : ℕ) : ℤ) ≠ 1 := by
      intro he
      have hc := (physical_square_cut_after_iff_word_height hD hK).mpr he
      apply hLive
      exact no_tail_normalized_cut D.diagram D.top hc _ _
        (by change a + 0 < a + i + 1; omega)
        (by change a + i + 1 ≤ a + w; omega)
    omega
  have haN : a < span H := by change a + w < span H at hb; omega
  have hPrev₀ : a - 1 < span H := by omega
  have hPrev : hwd H ((a : ℤ) - 1) = 1 := by
    have he := (physical_square_cut_after_iff_word_height hD hPrev₀).mp
      (by rw [show a - 1 + 1 = a by omega]; exact c₀)
    rwa [Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_one] at he
  have hAt₀ : hwd H (a : ℤ) = 1 + (Yw H a - Xw H a) := by
    have hs := hwd_succ H (k := (a : ℤ) - 1) (by omega)
    rwa [sub_add_cancel, hPrev] at hs
  have hAt₂ : hwd H (a : ℤ) = 2 ∧ Xw H a = 0 ∧ Yw H a = 1 := by
    have hs := hHigh 0 hw
    simp only [add_zero] at hs
    have hbound : (a : ℤ) ≤ span H := by exact_mod_cast haN.le
    have hx := Xw_bit hD (by positivity : (0 : ℤ) ≤ a) hbound
    have hy := Yw_bit hD (by positivity : (0 : ℤ) ≤ a) hbound
    change Xw H (a : ℤ) = 0 ∨ Xw H (a : ℤ) = 1 at hx
    change Yw H (a : ℤ) = 0 ∨ Yw H (a : ℤ) = 1 at hy
    omega
  have hEnd₀ : hwd H (b : ℤ) = 1 :=
    (physical_square_cut_after_iff_word_height hD hb).mp c₁
  have hEndhigh : 2 ≤ hwd H ((b : ℤ) - 1) := by
    have hs := hHigh (w - 1) (by omega)
    have he : (((a + (w - 1) : ℕ)) : ℤ) = (b : ℤ) - 1 := by
      dsimp only [b]
      rw [Nat.cast_add, Nat.cast_sub (show 1 ≤ w by omega), Nat.cast_one, Nat.cast_add]
      ring
    rwa [he] at hs
  have hEndStep : 1 = hwd H ((b : ℤ) - 1) + (Yw H b - Xw H b) := by
    have hb₀ : 0 < b := by dsimp [b]; omega
    have hs := hwd_succ H (k := (b : ℤ) - 1) (by omega)
    rwa [sub_add_cancel, hEnd₀] at hs
  have hEnd₂ : hwd H ((b : ℤ) - 1) = 2 ∧ Xw H b = 1 ∧ Yw H b = 0 := by
    have hbound : (b : ℤ) ≤ span H := by exact_mod_cast hb.le
    have hx := Xw_bit hD (by positivity : (0 : ℤ) ≤ b) hbound
    have hy := Yw_bit hD (by positivity : (0 : ℤ) ≤ b) hbound
    change Xw H (b : ℤ) = 0 ∨ Xw H (b : ℤ) = 1 at hx
    change Yw H (b : ℤ) = 0 ∨ Yw H (b : ℤ) = 1 at hy
    omega
  let A (j : ℕ) := Yw H ((a + j : ℕ) : ℤ)
  let B (j : ℕ) := Xw H ((a + j : ℕ) : ℤ)
  have hheight (j : ℕ) : heightWord A B j + 1 = hwd H ((a + j : ℕ) : ℤ) := by
    induction j with
    | zero =>
      simpa only [heightWord, Finset.range_zero, Finset.sum_empty, add_zero,
        show (1 + 1 : ℤ) = 2 by decide] using hAt₂.1.symm
    | succ j ih =>
      have he : ((a + (j + 1) : ℕ) : ℤ) = ((a + j : ℕ) : ℤ) + 1 := by push_cast; ring
      have hs := hwd_succ H (k := ((a + j : ℕ) : ℤ)) (by positivity)
      rw [← he] at hs
      rw [heightWord_succ, hs]
      change heightWord A B j + (A (j + 1) - B (j + 1)) + 1 =
        hwd H ((a + j : ℕ) : ℤ) + (A (j + 1) - B (j + 1))
      omega
  have hdata : IsBitData w A B := by
    refine ⟨hw, ?_, fun j hj => ?_, ?_⟩
    · intro j _ hj
      have hjN : ((a + j : ℕ) : ℤ) ≤ span H := by
        have : a + j < span H := by change a + w < span H at hb; omega
        exact_mod_cast this.le
      exact ⟨Yw_bit hD (by positivity) hjN, Xw_bit hD (by positivity) hjN⟩
    · have hG := hHigh j hj
      have hE := hheight j
      omega
    · have he : ((a + (w - 1) : ℕ) : ℤ) = (b : ℤ) - 1 := by
        dsimp only [b]
        rw [Nat.cast_add, Nat.cast_sub (show 1 ≤ w by omega), Nat.cast_one, Nat.cast_add]
        ring
      have hh := hheight (w - 1)
      rw [he, hEnd₂.1] at hh
      omega
  let U := fromBits w A B
  have hU : IsConnectedSkew U := isConnectedSkew_fromBits hdata
  have hUspan : span U = w := span_fromBits hdata
  have hUmin : minContent U = 0 := minContent_fromBits hdata
  refine ⟨U, hU, hUspan, ?_⟩
  intro k hk
  by_cases h0 : k = 0
  · subst k
    simpa only [add_zero, Nat.cast_zero, Xw_zero, Yw_zero] using And.intro hAt₂.2.1 hAt₂.2.2
  by_cases he : k = w
  · subst k
    have hU_X : Xw U (w : ℤ) = 1 := by rw [← hUspan]; exact Xw_span (span_pos hU)
    have hU_Y : Yw U (w : ℤ) = 0 := by rw [← hUspan]; exact Yw_span (span_pos hU)
    exact ⟨hEnd₂.2.1.trans hU_X.symm, hEnd₂.2.2.trans hU_Y.symm⟩
  have hlt : k < w := lt_of_le_of_ne hk he
  have h1 : 1 ≤ k := by omega
  have haN : ((a + k : ℕ) : ℤ) < span H := by
    have ht : a + k < span H := by change a + w < span H at hb; omega
    exact_mod_cast ht
  have hU_N : (k : ℤ) < span U := by rw [hUspan]; exact_mod_cast hlt
  have hX := bitB_fromBits hdata h1 hlt
  have hY := bitA_fromBits hdata h1 hlt
  rw [Xw_of_mem (P := U) (by omega) hU_N, Yw_of_mem (P := U) (by omega) hU_N]
  change B k = bitB U (minContent U + k) ∧ A k = bitA U (minContent U + k)
  exact ⟨hX.symm, hY.symm⟩

end SkewRestorationClock
