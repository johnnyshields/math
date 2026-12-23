/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TwoTailSplitMateStationary
import SkewRestorationBash.Exit.MixedMarkedGradient

/-!
# Row `0` of the split-zero mate windows vanishes above the terminal offset

`mixed_pivot_row0_above` and `mixed_pivot_row0_above_sites` for the split-zero source: the forward
window is stationary above the offset `d = max (w - c_f) (w - c_t)`, the source windows are
stationary above it in both readings (`tts_split_source_window_increments_of_caps`), the paired
window sums are conserved and the first rows of the cap windows vanish.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod
open SkewCoframeRigidity.Coframe (CohField)

set_option maxHeartbeats 1600000 in
/-- **Row 0 of `D = Z_f - Z_t` vanishes above the terminal offset.**  The forward window is
stationary above the offset (`mixed_mate_stationary_above_offset`), the source windows are
stationary above it in both readings, the paired window sums are conserved, and the first rows of
the pin-0 windows vanish. -/
theorem tts_split_pivot_row0_above {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t) (ht0 : 0 < t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    (hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
    (hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1))
    {cf ct : Fin (χ.ω.width + 1)}
    (hcf : BlockCorner.ReaderStart (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut) cf)
    (hct : BlockCorner.ReaderStart
      (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr) ct)
    (htf : t < (cf.val : ℤ)) (hst : (χ.ω.width : ℤ) - s < ct.val)
    (hs₁ : (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        x.val < χ.ω.width + 1 - ct.val ∧
          Xw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)).card =
      (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        x.val < χ.ω.width + 1 - ct.val ∧
          Yw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)).card)
    (hs₂ : (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        x.val < χ.ω.width + 1 - cf.val ∧
          Xw (rotate (χ.ω.compose χ.D)) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)).card =
      (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        x.val < χ.ω.width + 1 - cf.val ∧
          Yw (rotate (χ.ω.compose χ.D)) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)).card) :
    ∀ b : Fin (χ.ω.width + 1), max (χ.ω.width - cf.val) (χ.ω.width - ct.val) < b.val →
      oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 1 0 b = 0 ∧
      oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width 1 0 b = 0 := by
  classical
  have hGr : (cellProfile (rotate (χ.ω.compose χ.D))).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true).top
  have hstat := tts_split_mate_stationary_above_offset hχ hW hHH hI hph ht0 hF hNF hFTop hH hs hNH hHTop
    hAE hcut hcutr hcf hct htf hst hs₁ hs₂
  obtain ⟨-, -, hinc⟩ := tts_split_source_window_increments_of_caps hχ hW hHH hI hph ht0 hF hNF hFTop hAE
    hs₁ hs₂
  obtain ⟨hM, hw, hwp, hFspan, hHspan, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hFspan
  have hM0 : 0 < span χ.D := by omega
  have hHT := hHTop
  have hSchur : (cellProfile (χ.ω.compose χ.D)).2.schur = (cellProfile H).2.schur :=
    (cellSchur_of_isConnectedSkew hF).symm.trans (hs.trans (cellSchur_of_isConnectedSkew hH))
  have hfit : ∀ i, i < span χ.D → i * χ.ω.period.toNat + (χ.ω.width + 1) ≤ N + 1 := by
    intro i hi
    have := Nat.mul_le_mul_right χ.ω.period.toNat (show i + 1 ≤ span χ.D by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  have hHrT' : (cellProfile (rotate H)).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (oneTailOriginalRead H hH hNH true).top
  have hn0 := padWin_add_eq (a := 0 * χ.ω.period.toNat) (w := χ.ω.width)
    (padded_whole_normalized_pair _ _ hFTop hHTop hSchur)
  have hn1 := padWin_add_eq (a := 1 * χ.ω.period.toNat) (w := χ.ω.width)
    (padded_whole_normalized_pair _ _ hFTop hHTop hSchur)
  have hbf : ∀ j, j < span χ.D →
      padWin (padSource (cellProfile H).2 hHTop false) (j * χ.ω.period.toNat) χ.ω.width =
        oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width j :=
    fun j hj => padWin_eq_band_false hH hNH hHTop (hfit j hj)
  have hbt : ∀ j, j < span χ.D →
      padWin (padSource (cellProfile H).2 hHTop true) (j * χ.ω.period.toNat) χ.ω.width =
        oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width j :=
    fun j hj => padWin_eq_band_true hH hNH hHTop (hfit j hj)
  have r0f := cap_band_row_zero hH hHTop hN hwp hM0 cH
  have r0t := cap_band_row_zero (isConnectedSkew_rotate hH) hHrT' hN hwp hM0 cHr
  intro b hb
  have hb' : max (χ.ω.width - cf.val) (χ.ω.width - ct.val) < b.val := hb
  have a1 := hstat 1 (by omega) 0 b (by simpa using hb')
  have e1 : padWin (padSource (cellProfile H).2 hHTop false) (1 * χ.ω.period.toNat) χ.ω.width 0 b +
      padWin (padSource (cellProfile H).2 hHTop true) (1 * χ.ω.period.toNat) χ.ω.width 0 b =
      padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false)
        (1 * χ.ω.period.toNat) χ.ω.width 0 b +
      padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true)
        (1 * χ.ω.period.toNat) χ.ω.width 0 b := by
    have := congrFun (congrFun hn1 0) b
    rw [Matrix.add_apply, Matrix.add_apply] at this
    exact this
  have e0 : padWin (padSource (cellProfile H).2 hHTop false) (0 * χ.ω.period.toNat) χ.ω.width 0 b +
      padWin (padSource (cellProfile H).2 hHTop true) (0 * χ.ω.period.toNat) χ.ω.width 0 b =
      padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false)
        (0 * χ.ω.period.toNat) χ.ω.width 0 b +
      padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true)
        (0 * χ.ω.period.toNat) χ.ω.width 0 b := by
    have := congrFun (congrFun hn0 0) b
    rw [Matrix.add_apply, Matrix.add_apply] at this
    exact this
  have f := hinc false 0 1 (by omega) 0 b (by simpa using hb')
  have ft := hinc true 0 1 (by omega) 0 b (by simpa using hb')
  have r0f' := r0f b
  have r0t' := r0t b
  have bf0 := hbf 0 hM0
  have bt0 := hbt 0 hM0
  have bf1 := hbf 1 (by omega)
  have bt1 := hbt 1 (by omega)
  have hf0 : padWin (padSource (cellProfile H).2 hHTop false) (0 * χ.ω.period.toNat) χ.ω.width 0 b = 0 := by
    rw [bf0]; exact r0f'
  have ht0' : padWin (padSource (cellProfile H).2 hHTop true) (0 * χ.ω.period.toNat) χ.ω.width 0 b = 0 := by
    rw [bt0]; exact r0t'
  simp only [Matrix.sub_apply, zero_add] at f ft
  rw [← bf1, ← bt1]
  constructor
  · rw [a1]; exact hf0
  · linear_combination e1 - a1 + f + ft + ht0' - e0


set_option maxHeartbeats 3200000 in
/-- **Row 0 of the interior marked windows of the mixed (c) mate vanishes above the terminal
offset**, at every interior site and in both readings.  The offset is
`max (w - c_f) (w - c_t)`, the larger of the two cap offsets. -/
theorem tts_split_pivot_row0_above_sites {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t) (ht0 : 0 < t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    (hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
    (hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1))
    {cf ct : Fin (χ.ω.width + 1)}
    (hcf : BlockCorner.ReaderStart (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut) cf)
    (hct : BlockCorner.ReaderStart
      (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr) ct)
    (htf : t < (cf.val : ℤ)) (hst : (χ.ω.width : ℤ) - s < ct.val)
    (hs₁ : (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        x.val < χ.ω.width + 1 - ct.val ∧
          Xw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)).card =
      (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        x.val < χ.ω.width + 1 - ct.val ∧
          Yw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)).card)
    (hs₂ : (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        x.val < χ.ω.width + 1 - cf.val ∧
          Xw (rotate (χ.ω.compose χ.D)) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)).card =
      (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        x.val < χ.ω.width + 1 - cf.val ∧
          Yw (rotate (χ.ω.compose χ.D)) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)).card) :
    ∀ j, 1 ≤ j → j < span χ.D → ∀ b : Fin (χ.ω.width + 1),
      max (χ.ω.width - cf.val) (χ.ω.width - ct.val) < b.val →
      oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width j 0 b = 0 ∧
      oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width j 0 b = 0 := by
  classical
  have hGr : (cellProfile (rotate (χ.ω.compose χ.D))).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true).top
  have hstat := tts_split_mate_stationary_above_offset hχ hW hHH hI hph ht0 hF hNF hFTop hH hs hNH hHTop
    hAE hcut hcutr hcf hct htf hst hs₁ hs₂
  obtain ⟨-, -, hinc⟩ := tts_split_source_window_increments_of_caps hχ hW hHH hI hph ht0 hF hNF hFTop hAE
    hs₁ hs₂
  obtain ⟨hM, hw, hwp, hFspan, hHspan, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hFspan
  have hM0 : 0 < span χ.D := by omega
  have hHT := hHTop
  have hSchur : (cellProfile (χ.ω.compose χ.D)).2.schur = (cellProfile H).2.schur :=
    (cellSchur_of_isConnectedSkew hF).symm.trans (hs.trans (cellSchur_of_isConnectedSkew hH))
  have hfit : ∀ i, i < span χ.D → i * χ.ω.period.toNat + (χ.ω.width + 1) ≤ N + 1 := by
    intro i hi
    have := Nat.mul_le_mul_right χ.ω.period.toNat (show i + 1 ≤ span χ.D by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  have hHrT' : (cellProfile (rotate H)).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (oneTailOriginalRead H hH hNH true).top
  have hn0 := padWin_add_eq (a := 0 * χ.ω.period.toNat) (w := χ.ω.width)
    (padded_whole_normalized_pair _ _ hFTop hHTop hSchur)
  intro j hj1 hjM
  have hnj := padWin_add_eq (a := j * χ.ω.period.toNat) (w := χ.ω.width)
    (padded_whole_normalized_pair _ _ hFTop hHTop hSchur)
  have hbf : ∀ j, j < span χ.D →
      padWin (padSource (cellProfile H).2 hHTop false) (j * χ.ω.period.toNat) χ.ω.width =
        oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width j :=
    fun j hj => padWin_eq_band_false hH hNH hHTop (hfit j hj)
  have hbt : ∀ j, j < span χ.D →
      padWin (padSource (cellProfile H).2 hHTop true) (j * χ.ω.period.toNat) χ.ω.width =
        oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width j :=
    fun j hj => padWin_eq_band_true hH hNH hHTop (hfit j hj)
  have r0f := cap_band_row_zero hH hHTop hN hwp hM0 cH
  have r0t := cap_band_row_zero (isConnectedSkew_rotate hH) hHrT' hN hwp hM0 cHr
  intro b hb
  have hb' : max (χ.ω.width - cf.val) (χ.ω.width - ct.val) < b.val := hb
  have a1 := hstat j (by omega) 0 b (by simpa using hb')
  have e1 : padWin (padSource (cellProfile H).2 hHTop false) (j * χ.ω.period.toNat) χ.ω.width 0 b +
      padWin (padSource (cellProfile H).2 hHTop true) (j * χ.ω.period.toNat) χ.ω.width 0 b =
      padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false)
        (j * χ.ω.period.toNat) χ.ω.width 0 b +
      padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true)
        (j * χ.ω.period.toNat) χ.ω.width 0 b := by
    have := congrFun (congrFun hnj 0) b
    rw [Matrix.add_apply, Matrix.add_apply] at this
    exact this
  have e0 : padWin (padSource (cellProfile H).2 hHTop false) (0 * χ.ω.period.toNat) χ.ω.width 0 b +
      padWin (padSource (cellProfile H).2 hHTop true) (0 * χ.ω.period.toNat) χ.ω.width 0 b =
      padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false)
        (0 * χ.ω.period.toNat) χ.ω.width 0 b +
      padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true)
        (0 * χ.ω.period.toNat) χ.ω.width 0 b := by
    have := congrFun (congrFun hn0 0) b
    rw [Matrix.add_apply, Matrix.add_apply] at this
    exact this
  have f := hinc false 0 j (by omega) 0 b (by simpa using hb')
  have ft := hinc true 0 j (by omega) 0 b (by simpa using hb')
  have r0f' := r0f b
  have r0t' := r0t b
  have bf0 := hbf 0 hM0
  have bt0 := hbt 0 hM0
  have bf1 := hbf j hjM
  have bt1 := hbt j hjM
  have hf0 : padWin (padSource (cellProfile H).2 hHTop false) (0 * χ.ω.period.toNat) χ.ω.width 0 b =
      0 := by
    rw [bf0]; exact r0f'
  have ht0' : padWin (padSource (cellProfile H).2 hHTop true) (0 * χ.ω.period.toNat) χ.ω.width 0 b =
      0 := by
    rw [bt0]; exact r0t'
  simp only [Matrix.sub_apply, zero_add] at f ft
  rw [← bf1, ← bt1]
  constructor
  · rw [a1]; exact hf0
  · linear_combination e1 - a1 + f + ft + ht0' - e0


/-- Row 0 of `D = Z_f - Z_t` at the first interior band vanishes above the terminal offset. -/
theorem tts_split_pivot_D0hi {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t) (ht0 : 0 < t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    (hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
    (hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1))
    {cf ct : Fin (χ.ω.width + 1)}
    (hcf : BlockCorner.ReaderStart (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut) cf)
    (hct : BlockCorner.ReaderStart
      (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr) ct)
    (htf : t < (cf.val : ℤ)) (hst : (χ.ω.width : ℤ) - s < ct.val)
    (hs₁ : (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        x.val < χ.ω.width + 1 - ct.val ∧
          Xw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)).card =
      (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        x.val < χ.ω.width + 1 - ct.val ∧
          Yw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)).card)
    (hs₂ : (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        x.val < χ.ω.width + 1 - cf.val ∧
          Xw (rotate (χ.ω.compose χ.D)) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)).card =
      (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        x.val < χ.ω.width + 1 - cf.val ∧
          Yw (rotate (χ.ω.compose χ.D)) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)).card) :
    ∀ b : Fin (χ.ω.width + 1), max (χ.ω.width - cf.val) (χ.ω.width - ct.val) < b.val →
      (oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 1 -
        oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width 1) 0 b = 0 := by
  intro b hb
  obtain ⟨h1, h2⟩ := tts_split_pivot_row0_above hχ hW hHH hI hph ht0 hF hNF hFTop hH hs hNH hHTop hAE
    hcut hcutr hcf hct htf hst hs₁ hs₂ b hb
  rw [Matrix.sub_apply, h1, h2, sub_zero]


/-- **The first band and the cap window agree above the owner offset, in both readings.** -/
theorem tts_split_band_stationary_above {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t) (ht0 : 0 < t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    (hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
    (hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1))
    {cf ct : Fin (χ.ω.width + 1)}
    (hcf : BlockCorner.ReaderStart (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut) cf)
    (hct : BlockCorner.ReaderStart
      (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr) ct)
    (htf : t < (cf.val : ℤ)) (hst : (χ.ω.width : ℤ) - s < ct.val)
    (hs₁ : (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        x.val < χ.ω.width + 1 - ct.val ∧
          Xw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)).card =
      (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        x.val < χ.ω.width + 1 - ct.val ∧
          Yw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)).card)
    (hs₂ : (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        x.val < χ.ω.width + 1 - cf.val ∧
          Xw (rotate (χ.ω.compose χ.D)) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)).card =
      (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        x.val < χ.ω.width + 1 - cf.val ∧
          Yw (rotate (χ.ω.compose χ.D)) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)).card) :
    ∀ (τ : Bool) (a b : Fin (χ.ω.width + 1)),
      a.val + max (χ.ω.width - cf.val) (χ.ω.width - ct.val) < b.val →
      oneTailBand (oneTailOriginalRead H hH hNH τ) χ.ω.period.toNat χ.ω.width 1 a b =
        oneTailBand (oneTailOriginalRead H hH hNH τ) χ.ω.period.toNat χ.ω.width 0 a b := by
  classical
  have hGr : (cellProfile (rotate (χ.ω.compose χ.D))).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true).top
  have hstat := tts_split_mate_stationary_above_offset hχ hW hHH hI hph ht0 hF hNF hFTop hH hs hNH hHTop
    hAE hcut hcutr hcf hct htf hst hs₁ hs₂
  obtain ⟨-, -, hinc⟩ := tts_split_source_window_increments_of_caps hχ hW hHH hI hph ht0 hF hNF hFTop hAE
    hs₁ hs₂
  obtain ⟨hM, hw, hwp, hFspan, hHspan, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hFspan
  have hSchur : (cellProfile (χ.ω.compose χ.D)).2.schur = (cellProfile H).2.schur :=
    (cellSchur_of_isConnectedSkew hF).symm.trans (hs.trans (cellSchur_of_isConnectedSkew hH))
  have hfit : ∀ i, i < span χ.D → i * χ.ω.period.toNat + (χ.ω.width + 1) ≤ N + 1 := by
    intro i hi
    have := Nat.mul_le_mul_right χ.ω.period.toNat (show i + 1 ≤ span χ.D by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  have hn0 := padWin_add_eq (a := 0 * χ.ω.period.toNat) (w := χ.ω.width)
    (padded_whole_normalized_pair _ _ hFTop hHTop hSchur)
  have hn1 := padWin_add_eq (a := 1 * χ.ω.period.toNat) (w := χ.ω.width)
    (padded_whole_normalized_pair _ _ hFTop hHTop hSchur)
  have hbf : ∀ j, j < span χ.D →
      padWin (padSource (cellProfile H).2 hHTop false) (j * χ.ω.period.toNat) χ.ω.width =
        oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width j :=
    fun j hj => padWin_eq_band_false hH hNH hHTop (hfit j hj)
  have hbt : ∀ j, j < span χ.D →
      padWin (padSource (cellProfile H).2 hHTop true) (j * χ.ω.period.toNat) χ.ω.width =
        oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width j :=
    fun j hj => padWin_eq_band_true hH hNH hHTop (hfit j hj)
  have sf : ∀ j, j < span χ.D →
      padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false) (j * χ.ω.period.toNat)
          χ.ω.width =
        oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false) χ.ω.period.toNat
          χ.ω.width j :=
    fun j hj => padWin_eq_band_false hF hNF hFTop (hfit j hj)
  have st' : ∀ j, j < span χ.D →
      padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true) (j * χ.ω.period.toNat)
          χ.ω.width =
        oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true) χ.ω.period.toNat
          χ.ω.width j :=
    fun j hj => padWin_eq_band_true hF hNF hFTop (hfit j hj)
  intro τ a b hab
  have hab' : a.val + (χ.ω.width - cf.val) < b.val := by
    have : max (χ.ω.width - cf.val) (χ.ω.width - ct.val) ≥ χ.ω.width - cf.val := le_max_left _ _
    omega
  have hs1 := hstat 1 (by omega) a b hab
  have f1 := hinc false 0 1 (by omega) a b hab
  have t1 := hinc true 0 1 (by omega) a b hab
  simp only [zero_add, Matrix.sub_apply] at f1 t1
  have e1 : padWin (padSource (cellProfile H).2 hHTop false) (1 * χ.ω.period.toNat) χ.ω.width a b +
      padWin (padSource (cellProfile H).2 hHTop true) (1 * χ.ω.period.toNat) χ.ω.width a b =
      padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false) (1 * χ.ω.period.toNat)
        χ.ω.width a b +
      padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true) (1 * χ.ω.period.toNat)
        χ.ω.width a b := by
    have := congrFun (congrFun hn1 a) b
    rw [Matrix.add_apply, Matrix.add_apply] at this
    exact this
  have e0 : padWin (padSource (cellProfile H).2 hHTop false) (0 * χ.ω.period.toNat) χ.ω.width a b +
      padWin (padSource (cellProfile H).2 hHTop true) (0 * χ.ω.period.toNat) χ.ω.width a b =
      padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false) (0 * χ.ω.period.toNat)
        χ.ω.width a b +
      padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true) (0 * χ.ω.period.toNat)
        χ.ω.width a b := by
    have := congrFun (congrFun hn0 a) b
    rw [Matrix.add_apply, Matrix.add_apply] at this
    exact this
  rw [hbf 1 (by omega), hbf 0 (by omega)] at hs1
  rw [hbf 1 (by omega), hbt 1 (by omega), sf 1 (by omega), st' 1 (by omega)] at e1
  rw [hbf 0 (by omega), hbt 0 (by omega), sf 0 (by omega), st' 0 (by omega)] at e0
  rw [sf 1 (by omega), sf 0 (by omega)] at f1
  rw [st' 1 (by omega), st' 0 (by omega)] at t1
  cases τ
  · exact hs1
  · linear_combination e1 - e0 - hs1 + f1 + t1


end SkewRestorationBash
