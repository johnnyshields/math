/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.MixedCalibratedWords
import SkewRestorationBash.ChartReceipt
import SkewRestorationBash.OrdinarySeatGeometry
import SkewGluing.MixedPairs

/-!
# Directed mixed restoration from returned literal flags

The last paragraph of `rs:mixed-private` uses different native caps in the two
readings.  The case-(d) word has an added column at its initial cap and a deleted
column at its terminal cap.  Whole rotation gives the case-(c) row operations.
The decoder acts on the specified parent, and its sampled outer is a ribbon by
the independently transported square cuts.  The prescribed-fiber argument only
uses the decoder after both strict occupied factors are obtained.
-/

namespace SkewRestorationBash

open SkewGluing MarkedInner SkewAreaInduction
open SkewRibbonPeriod (indicator)
open SkewCoframeRigidity.Coframe (rowPos_cast colPos_cast)

/-- Actual native marked words in a case-(d) read: the initial and terminal
windows are not interchangeable.  Interior bits are measured on their full
closed windows, including any true unit at either grid end. -/
structure MixedDMarkedReturn (H : Diagram) (p w M : ℕ) (s t : ℤ)
    (X Y : Finset ℤ) (live : ℤ → Bool) : Prop where
  initial : ∀ r : ℤ, 0 < r → r ≤ w →
    Xw H r = indicator X r ∧ Yw H r = indicator (insert s (Y.erase 0)) r
  terminal : ∀ r : ℤ, 0 ≤ r → r < w →
    Xw H ((M : ℤ) * p + r) = indicator X r ∧
    Yw H ((M : ℤ) * p + r) = indicator (Y.erase t) r
  internal : ∀ j : ℤ, 0 < j → j < M → ∀ r : ℤ, 0 ≤ r → r ≤ w →
    Xw H (j * p + r) = indicator X r ∧
    Yw H (j * p + r) = indicator (if live j then Y else insert s (Y.erase t)) r

/-- The actual flag positions in a closed window, using local physical contents. -/
def mixedPhysicalFlagSlice (W : ℤ → ℤ) (origin lo hi : ℤ) : Finset ℤ :=
  (Finset.Icc lo hi).filter fun r => W (origin + r) = 1

private theorem indicator_of_physical_slice {W : ℤ → ℤ} {origin lo hi r : ℤ}
    (hlo : lo ≤ r) (hhi : r ≤ hi) (hbit : W (origin + r) = 0 ∨ W (origin + r) = 1) :
    indicator (mixedPhysicalFlagSlice W origin lo hi) r = W (origin + r) := by
  rcases hbit with h | h <;> simp [indicator, mixedPhysicalFlagSlice, hlo, hhi, h]

/-- Build the marked-word receipt by reading both actual end-cap slices and
the full calibrated internal head lists. The terminal end uses forward
coordinates on `[0,w)`, so it is the true opposite cap with rows and columns
exchanged and reversed; it is not a second initial cap. -/
theorem mixed_d_return_of_physical_slices {H : Diagram} {p w M : ℕ}
    {s t : ℤ} {X Y : Finset ℤ} {live : ℤ → Bool}
    (hH : IsConnectedSkew H) (hN : (span H : ℤ) = (M : ℤ) * p + w)
    (hIR : mixedPhysicalFlagSlice (Xw H) 0 1 w = X)
    (hIC : mixedPhysicalFlagSlice (Yw H) 0 1 w = insert s (Y.erase 0))
    (hTR : mixedPhysicalFlagSlice (Xw H) ((M : ℤ) * p) 0 ((w : ℤ) - 1) = X.erase w)
    (hTC : mixedPhysicalFlagSlice (Yw H) ((M : ℤ) * p) 0 ((w : ℤ) - 1) = Y.erase t)
    (hHeads : ∀ j : ℤ, 0 < j → j < M →
      mixedPhysicalFlagSlice (Xw H) (j * p) 0 w = X ∧
      mixedPhysicalFlagSlice (Yw H) (j * p) 0 w = if live j then Y else insert s (Y.erase t)) :
    MixedDMarkedReturn H p w M s t X Y live := by
  have hp : (0 : ℤ) ≤ p := by positivity
  have hMp : (0 : ℤ) ≤ (M : ℤ) * p := by positivity
  refine ⟨?_, ?_, ?_⟩
  · intro r hr hrw
    have hrN : r ≤ span H := by omega
    have hx := indicator_of_physical_slice (W := Xw H) (origin := 0) (lo := 1) (hi := w)
      (by omega : 1 ≤ r) hrw (by simpa only [zero_add] using Xw_bit hH hr.le hrN)
    have hy := indicator_of_physical_slice (W := Yw H) (origin := 0) (lo := 1) (hi := w)
      (by omega : 1 ≤ r) hrw (by simpa only [zero_add] using Yw_bit hH hr.le hrN)
    rw [hIR, zero_add] at hx
    rw [hIC, zero_add] at hy
    exact ⟨hx.symm, hy.symm⟩
  · intro r hr hrw
    have hx := indicator_of_physical_slice (W := Xw H) (origin := (M : ℤ) * p)
      (lo := 0) (hi := (w : ℤ) - 1)
      hr (by omega) (Xw_bit hH (by omega : 0 ≤ (M : ℤ) * p + r) (by omega))
    have hy := indicator_of_physical_slice (W := Yw H) (origin := (M : ℤ) * p)
      (lo := 0) (hi := (w : ℤ) - 1)
      hr (by omega) (Yw_bit hH (by omega : 0 ≤ (M : ℤ) * p + r) (by omega))
    have hne : r ≠ (w : ℤ) := by omega
    rw [hTR] at hx
    rw [hTC] at hy
    exact ⟨by simpa [indicator, hne] using hx.symm, hy.symm⟩
  · intro j hj hjM r hr hrw
    have hjp := mul_nonneg hj.le hp
    have hjpM := mul_le_mul_of_nonneg_right hjM.le hp
    obtain ⟨hX, hY⟩ := hHeads j hj hjM
    have hx := indicator_of_physical_slice (W := Xw H) (origin := j * p) (lo := 0) (hi := (w : ℤ))
      hr hrw (Xw_bit hH (by omega : 0 ≤ j * p + r) (by omega))
    have hy := indicator_of_physical_slice (W := Yw H) (origin := j * p) (lo := 0) (hi := (w : ℤ))
      hr hrw (Yw_bit hH (by omega : 0 ≤ j * p + r) (by omega))
    rw [hX] at hx
    rw [hY] at hy
    exact ⟨hx.symm, hy.symm⟩

/-- The private words at the actual open grid windows.  This includes both
flags of each detached unit.  The artificial exterior closure flags do not
belong to these lists. -/
def MixedPrivateWordReturn (H : Diagram) (p w M : ℕ) (U V : Finset ℤ) : Prop :=
  ∀ j : ℤ, 0 ≤ j → j < M → ∀ r : ℤ, (w : ℤ) < r → r < p →
    Xw H (j * p + r) = indicator U (r - w) ∧
    Yw H (j * p + r) = indicator V (r - w)

private theorem indicator_erase_at (Y : Finset ℤ) {r t : ℤ} (ht : t ∈ Y) :
    indicator (Y.erase t) r = indicator Y r - (if r = t then 1 else 0) := by
  by_cases h : r = t <;> simp [indicator, h, ht]

private theorem indicator_insert_erase_zero (Y : Finset ℤ) {s r : ℤ}
    (hs : s ∉ Y) (hr : r ≠ 0) :
    indicator (insert s (Y.erase 0)) r = indicator Y r + (if r = s then 1 else 0) := by
  by_cases h : r = s <;> simp [indicator, h, hs, hr]

private theorem indicator_interior_col (Y : Finset ℤ) {s t r : ℤ} (live : Bool)
    (hs : r ≠ s) (ht : r ≠ t) :
    indicator (if live then Y else insert s (Y.erase t)) r = indicator Y r := by
  cases live <;> simp [indicator, hs, ht]

set_option maxHeartbeats 600000 in
private theorem mixed_d_native_words {H : Diagram} {ω : MarkedInner}
    {p w M : ℕ} {s t : ℤ} {X Y U V : Finset ℤ} {live : ℤ → Bool}
    (hH : IsConnectedSkew H) (hω : ω.IsLegalNonempty) (hd : ω.case = .d)
    (hph : ω.IsPhases s t) (hp : ω.period = p) (hw : ω.width = w) (hm : 2 ≤ M)
    (hN : (span H : ℤ) = (M : ℤ) * p + w)
    (hMark : MixedMarkedFlagProfile X Y w)
    (hPriv : MixedMarkedFlagProfile (insert ((p - w : ℕ) : ℤ) U) (insert 0 V) (p - w : ℕ))
    (hW : ω.W = mixedFlagCells w X Y) {v : ℤ × ℤ} (hv : content v = w)
    (hV : ∀ x, (x ∈ ω.E ∧ (w : ℤ) ≤ content x ∧ content x < p) ↔
      x ∈ translate v (mixedFlagCells (p - w) (insert ((p - w : ℕ) : ℤ) U) (insert 0 V)))
    (hsFresh : s ∉ Y) (htMem : t ∈ Y)
    (hMarks : MixedDMarkedReturn H p w M s t X Y live)
    (hPrivate : MixedPrivateWordReturn H p w M U V) :
    ∀ k : ℤ, 0 ≤ k → k ≤ (span H : ℤ) →
      (k % ω.period ∉ holesB ω.case s t → Xw H k = Xw ω.E (natPos ω.period M k)) ∧
      (k % ω.period ∉ holesA ω.case s t → Yw H k = Yw ω.E (natPos ω.period M k)) := by
  have hwz : ω.widthZ = (w : ℤ) := by unfold widthZ; rw [hw]
  have hw₀ : (0 : ℤ) < w := by have := hω.width_pos; omega
  have hpw : (w : ℤ) < p := by simpa only [hp, hwz] using hω.width_lt_period
  have hp₀ : (0 : ℤ) < p := by omega
  have hspan : (span ω.E : ℤ) = (p : ℤ) + w := by simpa only [hp, hwz] using hω.span_eq
  have ht : 0 ≤ t := hph.2.2.1
  have hs : s ≤ (w : ℤ) := hph.2.1.trans_eq hwz
  have hts : t < s := hω.phases_lt (Or.inr hd) hph
  obtain ⟨hLower, hLowerPin, hMiddle, hUpperPin, hUpper⟩ :=
    mixed_d_inner_word_atlas hω hd hph hp hw hMark hPriv hW hv hV
  have first (r : ℤ) (hr : 0 < r) (hrw : r ≤ w) :
      Xw ω.E r = indicator X r ∧ Yw ω.E r = indicator (insert s (Y.erase 0)) r := by
    rw [indicator_insert_erase_zero _ hsFresh hr.ne']
    rcases lt_or_eq_of_le hrw with h | rfl
    · exact hLower r hr h
    · simpa [indicator, hMark.upper_flags.1, hMark.upper_flags.2, eq_comm] using hLowerPin
  have terminal (r : ℤ) (hr : 0 ≤ r) (hrw : r < w) :
      Xw ω.E ((p : ℤ) + r) = indicator X r ∧
      Yw ω.E ((p : ℤ) + r) = indicator (Y.erase t) r := by
    rcases lt_or_eq_of_le hr with h | rfl
    · rw [indicator_erase_at _ htMem]
      exact hUpper r h hrw
    · rw [add_zero, indicator_erase_at _ htMem]
      rcases lt_or_eq_of_le ht with h | h
      · simpa [indicator, hMark.lower_flags.1, hMark.lower_flags.2, h, h.ne, h.ne'] using hUpperPin
      · subst t
        simpa [indicator, hMark.lower_flags.1, hMark.lower_flags.2] using hUpperPin
  have basePin : Xw ω.E p = indicator X 0 ∧ Yw ω.E p = indicator (Y.erase t) 0 := by
    simpa only [add_zero] using terminal 0 le_rfl hw₀
  have hMmul : (p : ℤ) ≤ (M : ℤ) * p := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ M by omega) hp₀.le
  rw [hp, hd]
  intro k hk hkN
  by_cases hk0 : k = 0
  · subst k
    simp [natPos, Xw_zero, Yw_zero]
  by_cases hkN' : k = (span H : ℤ)
  · subst k
    have hf : ((span H : ℤ) - 1) / p = (M : ℤ) := by
      apply ediv_eq_of_bounds hp₀
      · rw [hN]; omega
      · rw [hN, add_mul, one_mul]; omega
    have hnat : natPos p M (span H : ℤ) = span ω.E := by
      rw [natPos, ite_eq_right (by omega), hf,
        min_eq_right (show (M : ℤ) - 1 ≤ M by omega), hN, hspan]
      ring
    rw [hnat, Xw_span (span_pos hH), Yw_span (span_pos hH),
      Xw_span (span_pos hω.1.1.1), Yw_span (span_pos hω.1.1.1)]
    exact ⟨fun _ => rfl, fun _ => rfl⟩
  let j : ℤ := k / p
  let r : ℤ := k % p
  have hr₀ : 0 ≤ r := Int.emod_nonneg _ hp₀.ne'
  have hrp : r < p := Int.emod_lt_of_pos _ hp₀
  have hj₀ : 0 ≤ j := Int.ediv_nonneg hk hp₀.le
  have hsplit : k = j * p + r := by
    have h : (p : ℤ) * j + r = k := Int.mul_ediv_add_emod k p
    rw [mul_comm] at h
    exact h.symm
  have hjM : j ≤ M := by
    by_contra! h
    have hm' := mul_le_mul_of_nonneg_right (show (M : ℤ) + 1 ≤ j by omega) hp₀.le
    rw [add_mul, one_mul] at hm'
    omega
  have hDiv (hr : 0 < r) : (k - 1) / p = j := by
    apply ediv_eq_of_bounds hp₀
    · omega
    · rw [add_mul, one_mul]; omega
  by_cases hr0 : r = 0
  · have hj : 0 < j := by
      by_contra! h
      have he : j = 0 := by omega
      rw [he, hr0, zero_mul, zero_add] at hsplit
      exact hk0 hsplit
    have hDiv₀ : (k - 1) / p = j - 1 := by
      apply ediv_eq_of_bounds hp₀
      · rw [sub_mul, one_mul]; omega
      · rw [sub_add_cancel]; omega
    have hnat : natPos p M k = p := by
      rw [natPos, ite_eq_right (by omega), hDiv₀, min_eq_left (show j - 1 ≤ (M : ℤ) - 1 by omega)]
      rw [hsplit, hr0]
      ring
    change (r ∉ holesB .d s t → _) ∧ (r ∉ holesA .d s t → _)
    rw [hnat, basePin.1, basePin.2, hr0]
    rcases lt_or_eq_of_le hjM with hj' | hj'
    · obtain ⟨hx, hy⟩ := hMarks.internal j hj hj' 0 le_rfl hw₀.le
      have he : k = j * p + 0 := by omega
      rw [he, hx, hy]
      refine ⟨fun _ => rfl, fun h => ?_⟩
      have h0t : (0 : ℤ) ≠ t := fun e => h (by simp [holesA, e])
      have h0s : (0 : ℤ) ≠ s := by omega
      rw [indicator_interior_col _ _ h0s h0t, indicator_erase_at _ htMem, ite_eq_right h0t, sub_zero]
    · have he : k = (M : ℤ) * p + 0 := by rw [hsplit, hr0, hj']
      rw [he, (hMarks.terminal 0 le_rfl hw₀).1, (hMarks.terminal 0 le_rfl hw₀).2]
      exact ⟨fun _ => rfl, fun _ => rfl⟩
  · have hr : 0 < r := by omega
    rcases lt_or_eq_of_le hjM with hj' | hj'
    · have hnat : natPos p M k = r := by
        rw [natPos, ite_eq_right (by omega), hDiv hr,
          min_eq_left (show j ≤ (M : ℤ) - 1 by omega), hsplit]
        ring
      change (r ∉ holesB .d s t → _) ∧ (r ∉ holesA .d s t → _)
      rw [hnat, hsplit]
      by_cases hrw : r ≤ w
      · obtain ⟨hx, hy⟩ := first r hr hrw
        by_cases hj0 : j = 0
        · rw [hj0, zero_mul, zero_add, (hMarks.initial r hr hrw).1,
            (hMarks.initial r hr hrw).2, hx, hy]
          exact ⟨fun _ => rfl, fun _ => rfl⟩
        · obtain ⟨hX, hY⟩ := hMarks.internal j (by omega) hj' r hr.le hrw
          rw [hX, hY, hx, hy]
          refine ⟨fun _ => rfl, fun h => ?_⟩
          have hst : r ≠ t ∧ r ≠ s := by simpa [holesA, not_or] using h
          rw [indicator_interior_col _ _ hst.2 hst.1,
            indicator_insert_erase_zero _ hsFresh hr.ne', ite_eq_right hst.2, add_zero]
      · obtain ⟨hx, hy⟩ := hPrivate j hj₀ hj' r (by omega) hrp
        obtain ⟨hX, hY⟩ := hMiddle r (by omega) hrp
        rw [hx, hy, hX, hY]
        have hD : r - (w : ℤ) ≠ ((p - w : ℕ) : ℤ) := by omega
        have hV' : r - (w : ℤ) ≠ 0 := by omega
        simp [indicator, hD, hV']
    · have hrw : r < w := by rw [hsplit, hj', hN] at hkN hkN'; omega
      have hnat : natPos p M k = (p : ℤ) + r := by
        rw [natPos, ite_eq_right (by omega), hDiv hr, hj',
          min_eq_right (show (M : ℤ) - 1 ≤ M by omega), hsplit, hj']
        ring
      obtain ⟨hx, hy⟩ := terminal r hr.le hrw
      obtain ⟨hX, hY⟩ := hMarks.terminal r hr.le hrw
      change (r ∉ holesB .d s t → _) ∧ (r ∉ holesA .d s t → _)
      rw [hnat, hsplit, hj', hx, hy, hX, hY]
      exact ⟨fun _ => rfl, fun _ => rfl⟩

private theorem mixed_height_of_physical_cut {H : Diagram} (hH : IsConnectedSkew H)
    {L : ℕ} (hL : 0 < L) (hN : L ≤ span H) (hc : HasPhysicalSquareCutBefore H L) :
    hwd H ((L : ℤ) - 1) = 1 := by
  let P := (cellProfile H).2
  let B := profileBetaDiagram P
  have hs : (span H : ℤ) = P.xi 0 := SkewRibbonPeriod.span_eq_xi_zero hH
  have hlabel := SkewRibbonPeriod.height_one_of_cut P (c := (L : ℤ) - 1) (by omega) (by omega)
    (fun i => by
      have hc' := hc i
      have hr := rowPos_cast B i
      have hy := colPos_cast B i
      change (SkewCoframeRigidity.Coframe.rowPos B i : ℤ) = P.xi i.succ - P.zeta (Fin.last _) at hr
      change (SkewCoframeRigidity.Coframe.colPos B i : ℤ) = P.zeta i.castSucc - P.zeta (Fin.last _) at hy
      rw [P.zeta_last, sub_zero] at hr hy
      change SkewCoframeRigidity.Coframe.rowPos B i < L ↔
        SkewCoframeRigidity.Coframe.colPos B i < L at hc'
      omega)
  have h := SkewRibbonPeriod.height_eq_labels hH (show L - 1 < span H by omega)
  have he : (((L - 1 : ℕ)) : ℤ) = (L : ℤ) - 1 := by omega
  rw [he, ← hwd_eq_height hH (by omega) (by omega)] at h
  exact h.trans hlabel

/-- Decode case (d) from physical cap windows, full marked heads, and the
returned private lists.  No candidate chart or complete native comparison
is an input.  Both strict occupied-area bounds are on the unchanged parent. -/
theorem mixed_calibrated_d_chart {H : Diagram} {p w M : ℕ} {s t : ℤ}
    {X Y U V : Finset ℤ} {live : ℤ → Bool}
    (hH : IsConnectedSkew H) (hpw : w < p) (hm : 2 ≤ M)
    (hN : (span H : ℤ) = (M : ℤ) * p + w)
    (hCuts : OrdinaryRibbonGridCuts H M p w)
    (ht : 0 ≤ t) (hts : t < s) (hs : s ≤ w)
    (hMark : MixedMarkedFlagProfile X Y w) (hsFresh : s ∉ Y) (htMem : t ∈ Y)
    (hSq : U.card = V.card) (hU : ∀ i ∈ U, 0 < i ∧ i < ((p - w : ℕ) : ℤ))
    (hV : ∀ i ∈ V, 0 < i ∧ i < ((p - w : ℕ) : ℤ))
    (hWeak : ∀ k, 0 ≤ SkewRibbonPeriod.height U V k)
    (hMarks : MixedDMarkedReturn H p w M s t X Y live)
    (hPrivate : MixedPrivateWordReturn H p w M U V) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H ∧ ψ.ω.period = p ∧ ψ.ω.width = w ∧
      ψ.ω.case = .d ∧ ψ.ω.IsPhases s t ∧ ψ.ω.W = mixedFlagCells w X Y ∧
      span ψ.D = M ∧ ψ.D.card = M ∧ ψ.D.card < H.card ∧ ψ.ω.E.card < H.card := by
  have hPriv := mixed_private_flag_profile (show 0 < ((p - w : ℕ) : ℤ) by omega) hSq hU hV hWeak
  obtain ⟨ω, hω, hph, hd, hp, hw, hW, v, hv, hV'⟩ :=
    mixed_d_legal_of_flag_profiles hMark hPriv hpw ht hts hs (fun _ => hsFresh) (fun _ => htMem)
  have hwz : ω.widthZ = (w : ℤ) := by unfold widthZ; rw [hw]
  have hp2 : 2 ≤ ω.period := by
    have h0 := hω.width_pos
    omega
  have hf : ω.HasPhases s t := Or.inr ⟨hω.2, hph⟩
  have hn := mixed_d_native_words hH hω hd hph hp hw hm hN hMark hPriv hW hv hV'
    hsFresh htMem hMarks hPrivate
  obtain ⟨A, hA, hspan, hchart, _, hsamp, hsize, _⟩ :=
    MarkedInner.decoder hω.1 hp2 hf hH (show 1 ≤ M by omega)
      (by simpa only [hp, hwz] using hN) hn
  obtain ⟨hAc, hEc, hAlt, hElt⟩ := hsize hm
  have hsum := card_eq_sum_height hA
  have hAll (j : ℕ) (hj : j ∈ Finset.range (span A)) : height A (minContent A + j) = 1 := by
    have hj' : j < M := by simpa only [hspan, Finset.mem_range] using hj
    have hjz : (j : ℤ) < M := by exact_mod_cast hj'
    have hh := (hsamp (j : ℤ) (by positivity) hjz).1
    rw [hp, hwz] at hh
    have hL : j * p + w + 1 ≤ span H := by
      have hm' := Nat.mul_le_mul_right p (show j + 1 ≤ M by omega)
      have hNx : span H = M * p + w := by exact_mod_cast hN
      rw [Nat.add_mul, one_mul] at hm'
      omega
    have hHpin := mixed_height_of_physical_cut hH (by omega) hL (hCuts.2 j hj')
    push_cast at hHpin
    rw [add_sub_cancel_right] at hHpin
    rw [← hwd_eq_height hA (by positivity) (by simpa only [hspan] using hjz), hh, hHpin]
  have hcard : A.card = M := by
    rw [Finset.sum_congr rfl hAll] at hsum
    simpa [hspan] using hsum
  exact ⟨⟨A, ω⟩, ⟨hA, hAc, hEc, hω.1⟩, hchart, hp, hw, hd, hph, hW, hspan, hcard, hAlt, hElt⟩

/-- The opposite directed case uses the actual whole turn of `H`.  Both
supplemental tracks and the exceptional *row* slots of case (c) are obtained
by rotating the complete physical decoder result. -/
theorem mixed_calibrated_c_chart {H : Diagram} {p w M : ℕ} {s t : ℤ}
    {X Y U V : Finset ℤ} {live : ℤ → Bool}
    (hH : IsConnectedSkew H) (hpw : w < p) (hm : 2 ≤ M)
    (hN : (span H : ℤ) = (M : ℤ) * p + w)
    (hCuts : OrdinaryRibbonGridCuts (rotate H) M p w)
    (ht : 0 ≤ t) (hts : t < s) (hs : s ≤ w)
    (hMark : MixedMarkedFlagProfile X Y w) (hsFresh : s ∉ Y) (htMem : t ∈ Y)
    (hSq : U.card = V.card) (hU : ∀ i ∈ U, 0 < i ∧ i < ((p - w : ℕ) : ℤ))
    (hV : ∀ i ∈ V, 0 < i ∧ i < ((p - w : ℕ) : ℤ))
    (hWeak : ∀ k, 0 ≤ SkewRibbonPeriod.height U V k)
    (hMarks : MixedDMarkedReturn (rotate H) p w M s t X Y live)
    (hPrivate : MixedPrivateWordReturn (rotate H) p w M U V) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H ∧ ψ.ω.period = p ∧ ψ.ω.width = w ∧
      ψ.ω.case = .c ∧ ψ.ω.IsPhases ((w : ℤ) - t) ((w : ℤ) - s) ∧
      (∃ z, ψ.ω.W = translate z (rotate (mixedFlagCells w X Y))) ∧
      span ψ.D = M ∧ ψ.D.card = M ∧ ψ.D.card < H.card ∧ ψ.ω.E.card < H.card := by
  obtain ⟨φ, hφ, hchart, hp, hw, hd, hph, hW, hspan, hc, hD, hE⟩ :=
    mixed_calibrated_d_chart (isConnectedSkew_rotate hH) hpw hm
      (by rwa [span_rotate]) hCuts ht hts hs hMark hsFresh htMem hSq hU hV hWeak hMarks hPrivate
  have hne : φ.ω.W.Nonempty := by
    by_contra hn
    have he := Finset.not_nonempty_iff_eq_empty.mp hn
    have hzero := MarkedInner.width_eq_zero_of_eq_empty he
    omega
  have hphr := (show φ.ω.IsLegalNonempty from ⟨hφ.2.2.2, hne⟩).isPhases_rotate hph
  have hwz : φ.ω.widthZ = (w : ℤ) := by unfold widthZ; rw [hw]
  rw [hwz] at hphr
  have hrchart := TwoRoots.chart_rotate hφ hchart
  rw [SkewGluing.rotate_rotate] at hrchart
  have hcase : φ.rotate.ω.case = .c := by change φ.ω.case.rotate = .c; rw [hd]; rfl
  refine ⟨φ.rotate, hφ.rotate, hrchart, ?_, ?_, hcase, hphr, ?_, ?_, ?_, ?_, ?_⟩
  · exact φ.ω.period_rotate.trans hp
  · exact φ.ω.width_rotate.trans hw
  · refine ⟨-φ.ω.v, ?_⟩
    change rotate (translate φ.ω.v φ.ω.W) = _
    rw [rotate_translate_eq, hW]
  · change span (rotate φ.D) = M
    rwa [span_rotate]
  · change (rotate φ.D).card = M
    simpa only [Chart.card_rotate] using hc
  · change (rotate φ.D).card < H.card
    simpa only [Chart.card_rotate] using hD
  · change (rotate φ.ω.E).card < H.card
    simpa only [Chart.card_rotate] using hE

/-- Geometry of the original specified mate: the same strict source outer
supplies both grids, and the original whole equality transports each square
cut to the same physical seat in `H` and in its actual opposite reading. -/
theorem mixed_calibrated_original_grid {F H : Diagram} {χ : Chart}
    (hχ : χ.IsSourceMinimal F) (hRibbon : SkewRibbonPeriod.interior χ.D = ∅)
    (hp : 2 ≤ χ.ω.period) (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H) :
    let M := span χ.D
    let p := χ.ω.period.toNat
    let w := χ.ω.width
    (span H : ℤ) = (M : ℤ) * p + w ∧
      OrdinaryRibbonGridCuts H M p w ∧ OrdinaryRibbonGridCuts (rotate H) M p w := by
  intro M p w
  have hF := hχ.1.2.2.2.isConnectedSkew_compose hχ.1.1
  have hs : cellSchur (χ.ω.compose χ.D) = cellSchur H := by
    obtain ⟨v, hv⟩ := hχ.2.1
    rw [hv, cellSchur_translate] at hwhole
    exact hwhole
  obtain ⟨hspan, hF₀, hF₁⟩ := ordinary_ribbon_source_grid_cuts hχ.1.2.2.2 hp hχ.1.1 hRibbon
  have hwp : w < p := by
    have hh := hχ.1.2.2.2.2.2.1.2
    have hpp := hχ.1.2.2.2.period_toNat_cast
    change (w : ℤ) < χ.ω.period at hh
    change (p : ℤ) = χ.ω.period at hpp
    rw [← hpp] at hh
    exact_mod_cast hh
  have hspanH := (span_eq_of_cellSchur_eq hF hH hs).symm.trans hspan
  have hspanH' : (span H : ℤ) = (M : ℤ) * p + w := by exact_mod_cast hspanH
  exact ⟨hspanH', ordinary_ribbon_mate_grid_cuts hF hH hs hspan hwp hF₀ hF₁⟩

/-- All strict private windows repeat the actual first private window. -/
def MixedPrivateStationary (H : Diagram) (p w M : ℕ) : Prop :=
  ∀ j : ℤ, 0 ≤ j → j < M → ∀ r : ℤ, (w : ℤ) < r → r < p →
    Xw H (j * p + r) = Xw H r ∧ Yw H (j * p + r) = Yw H r

private def firstMixedPrivateFlags (W : ℤ → ℤ) (p w : ℕ) : Finset ℤ :=
  (Finset.Ioo (0 : ℤ) ((p - w : ℕ) : ℤ)).filter fun r => W ((w : ℤ) + r) = 1

/-- Close the returned private period using its true two physical pins.  Both
finite sets are read from the *first actual window*; the square and weak
conditions follow from the pins and positivity, not from an assumed inner. -/
theorem mixed_private_profiles_of_stationary {H : Diagram} {p w M : ℕ}
    (hH : IsConnectedSkew H) (hpw : w < p) (hm : 2 ≤ M)
    (hN : (span H : ℤ) = (M : ℤ) * p + w) (hCuts : OrdinaryRibbonGridCuts H M p w)
    (hStationary : MixedPrivateStationary H p w M) :
    ∃ U V : Finset ℤ, U.card = V.card ∧
      (∀ i ∈ U, 0 < i ∧ i < ((p - w : ℕ) : ℤ)) ∧
      (∀ i ∈ V, 0 < i ∧ i < ((p - w : ℕ) : ℤ)) ∧
      (∀ k, 0 ≤ SkewRibbonPeriod.height U V k) ∧ MixedPrivateWordReturn H p w M U V := by
  let U := firstMixedPrivateFlags (Xw H) p w
  let V := firstMixedPrivateFlags (Yw H) p w
  have hMem (W : ℤ → ℤ) (k : ℤ) :
      k ∈ firstMixedPrivateFlags W p w ↔ (0 < k ∧ k < ((p - w : ℕ) : ℤ)) ∧ W (w + k) = 1 := by
    simp [firstMixedPrivateFlags]
  have hu : ∀ i ∈ U, 0 < i ∧ i < ((p - w : ℕ) : ℤ) := fun i hi => ((hMem _ i).mp hi).1
  have hv : ∀ i ∈ V, 0 < i ∧ i < ((p - w : ℕ) : ℤ) := fun i hi => ((hMem _ i).mp hi).1
  have hPN : p ≤ span H := by
    have h := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ M by omega)
      (show (0 : ℤ) ≤ p by positivity)
    rw [one_mul] at h
    omega
  have hbits (r : ℤ) (hr : 0 < r) (hrp : r < ((p - w : ℕ) : ℤ)) :
      indicator U r = Xw H ((w : ℤ) + r) ∧ indicator V r = Yw H ((w : ℤ) + r) := by
    have ha : 0 ≤ (w : ℤ) + r := by omega
    have hN' : (w : ℤ) + r ≤ span H := by omega
    have hu' : r ∈ U ↔ Xw H ((w : ℤ) + r) = 1 := by
      simpa only [hr, hrp, and_self, true_and] using hMem (Xw H) r
    have hv' : r ∈ V ↔ Yw H ((w : ℤ) + r) = 1 := by
      simpa only [hr, hrp, and_self, true_and] using hMem (Yw H) r
    constructor
    · rcases Xw_bit hH ha hN' with h | h
      · simp [indicator, hu', h]
      · simp [indicator, hu', h]
    · rcases Yw_bit hH ha hN' with h | h
      · simp [indicator, hv', h]
      · simp [indicator, hv', h]
  have hL : hwd H (w : ℤ) = 1 := by
    have hc := hCuts.2 0 (by omega)
    simp only [zero_mul, zero_add] at hc
    have hd := mixed_height_of_physical_cut hH (by omega : 0 < w + 1) (by omega) hc
    simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using hd
  have hR : hwd H ((p : ℤ) - 1) = 1 := by
    have hc := hCuts.1 1 (by decide) (by omega)
    simp only [one_mul] at hc
    exact mixed_height_of_physical_cut hH (by omega) hPN hc
  have hEmpty {k : ℤ} (hk : k ≤ 0) : SkewRibbonPeriod.height U V k = 0 := by
    have hU : U.filter (· ≤ k) = ∅ := Finset.filter_eq_empty_iff.mpr fun i hi => by
      have := (hu i hi).1
      omega
    have hV : V.filter (· ≤ k) = ∅ := Finset.filter_eq_empty_iff.mpr fun i hi => by
      have := (hv i hi).1
      omega
    simp [SkewRibbonPeriod.height, hU, hV]
  have hPrefix (k : ℕ) (hk : k < p - w) :
      SkewRibbonPeriod.height U V (k : ℤ) = hwd H ((w : ℤ) + k) - 1 := by
    induction k with
    | zero =>
      simpa only [Nat.cast_zero, add_zero, hL, sub_self] using hEmpty (k := 0) le_rfl
    | succ k ih =>
      have hks : (k : ℤ) + 1 < ((p - w : ℕ) : ℤ) := by exact_mod_cast hk
      obtain ⟨hx, hy⟩ := hbits ((k : ℤ) + 1) (by omega) hks
      have h := SkewRibbonPeriod.height_step U V ((k : ℤ) + 1)
      rw [show (k : ℤ) + 1 - 1 = k by ring, ih (by omega), hx, hy] at h
      rw [Nat.cast_succ, show (w : ℤ) + (k + 1) = ((w : ℤ) + k) + 1 by ring,
        hwd_succ H (by positivity)]
      rw [show (w : ℤ) + (k + 1) = ((w : ℤ) + k) + 1 by ring] at h
      omega
  let e : ℕ := p - w - 1
  have he : e < p - w := by dsimp [e]; omega
  have hez : (e : ℤ) = (p : ℤ) - w - 1 := by dsimp [e]; omega
  have hFull (k : ℤ) (hk : (e : ℤ) ≤ k) :
      U.filter (· ≤ k) = U ∧ V.filter (· ≤ k) = V := by
    constructor
    · exact Finset.filter_eq_self.mpr fun i hi => by have := (hu i hi).2; omega
    · exact Finset.filter_eq_self.mpr fun i hi => by have := (hv i hi).2; omega
  have hSq : U.card = V.card := by
    have h := hPrefix e he
    have hE : (w : ℤ) + e = (p : ℤ) - 1 := by omega
    rw [hE, hR, sub_self] at h
    unfold SkewRibbonPeriod.height at h
    rw [(hFull _ le_rfl).1, (hFull _ le_rfl).2] at h
    omega
  have hWeak (k : ℤ) : 0 ≤ SkewRibbonPeriod.height U V k := by
    rcases le_or_gt k 0 with hk | hk
    · simp [hEmpty hk]
    rcases le_or_gt (e : ℤ) k with h | h
    · simp [SkewRibbonPeriod.height, (hFull k h).1, (hFull k h).2, hSq]
    obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hk.le
    have hj : j < p - w := by omega
    rw [hPrefix j hj]
    have := hwd_pos hH (k := (w : ℤ) + j) (by positivity) (by omega)
    omega
  refine ⟨U, V, hSq, hu, hv, hWeak, ?_⟩
  intro j hj hjM r hr hrp
  obtain ⟨hX, hY⟩ := hStationary j hj hjM r hr hrp
  obtain ⟨hx, hy⟩ := hbits (r - w) (by omega) (by omega)
  rw [show (w : ℤ) + (r - w) = r by ring] at hx hy
  exact ⟨hX.trans hx.symm, hY.trans hy.symm⟩

/-- The case-(d) reading of the specified mate is the original diagram or its
whole rotation, according to the directed contact label of the returned frame. -/
def mixedCalibratedRead (H : Diagram) (turn : Bool) : Diagram :=
  if turn then rotate H else H

/-- The original strict specified-mate and prescribed-fiber exit of `rs:mixed-private`.
The remaining restoration input is the actual stationary-private statement on the
specified mate, not a supplied chart, an outer witness, or decoder compatibility. -/
theorem mixed_calibrated_prescribed_fiber {n : ℕ} {F H : Diagram} {χ : Chart}
    (hJ : JointPackage n) (hχ : χ.IsSourceMinimal F)
    (hRibbon : SkewRibbonPeriod.interior χ.D = ∅)
    (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H) (harea : F.card = n + 1)
    (turn : Bool) {s t : ℤ} {X Y : Finset ℤ} {live : ℤ → Bool}
    (ht : 0 ≤ t) (hts : t < s) (hs : s ≤ χ.ω.width)
    (hMark : MixedMarkedFlagProfile X Y χ.ω.width) (hsFresh : s ∉ Y) (htMem : t ∈ Y)
    (hMarks : MixedDMarkedReturn (mixedCalibratedRead H turn) χ.ω.period.toNat χ.ω.width
      (span χ.D) s t X Y live)
    (hPrivate : MixedPrivateStationary (mixedCalibratedRead H turn) χ.ω.period.toNat χ.ω.width
      (span χ.D)) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H ∧ ψ.ω.period = χ.ω.period ∧
      ψ.ω.width = χ.ω.width ∧ ψ.ω.case = (if turn then .c else .d) ∧
      ψ.ω.IsPhases (if turn then (χ.ω.width : ℤ) - t else s)
        (if turn then (χ.ω.width : ℤ) - s else t) ∧
      (∃ z, ψ.ω.W = translate z (if turn then rotate (mixedFlagCells χ.ω.width X Y)
        else mixedFlagCells χ.ω.width X Y)) ∧
      span ψ.D = span χ.D ∧ ψ.D.card = span χ.D ∧
      SkewRibbonPeriod.interior ψ.D = ∅ ∧
      (2 ≤ ψ.D.card ∧ ψ.D.card ≤ n) ∧ (2 ≤ ψ.ω.E.card ∧ ψ.ω.E.card ≤ n) ∧
      ψ.D.card < H.card ∧ ψ.ω.E.card < H.card ∧ H ∈ fiberClass cellSchur χ.ω (cellSchur χ.D) := by
  have hpCast := hχ.1.2.2.2.period_toNat_cast
  have hp : 2 ≤ χ.ω.period := by
    rw [← hpCast]
    exact_mod_cast hχ.1.two_le_period
  have hwp : χ.ω.width < χ.ω.period.toNat := by
    have h := hχ.1.2.2.2.2.2.1.2
    change (χ.ω.width : ℤ) < χ.ω.period at h
    rw [← hpCast] at h
    exact_mod_cast h
  have hm := two_le_span_of_two_le_card hχ.1.1 hχ.1.2.1
  obtain ⟨hN, hCuts, hCutsRot⟩ := mixed_calibrated_original_grid hχ hRibbon hp hH hwhole
  have hHarea : H.card = n + 1 :=
    (card_eq_of_cellSchur_eq (isConnectedSkew_of_isSourceMinimal hχ) hH hwhole).symm.trans harea
  have finish (ψ : Chart) (hProper : ψ.IsProperLegal) (hChart : ψ.IsChartOf H) :
      (2 ≤ ψ.D.card ∧ ψ.D.card ≤ n) ∧ (2 ≤ ψ.ω.E.card ∧ ψ.ω.E.card ≤ n) ∧
      ψ.D.card < H.card ∧ ψ.ω.E.card < H.card ∧
      H ∈ fiberClass cellSchur χ.ω (cellSchur χ.D) := by
    have hb := chart_factor_bounds hProper hChart
    rw [hHarea, Nat.add_sub_cancel] at hb
    exact ⟨hb.1, hb.2, hProper.outer_card_lt_of_chartOf hChart,
      hProper.inner_card_lt_of_chartOf hChart,
      prescribed_fiber_of_chart hJ hχ hwhole harea hH hProper hChart⟩
  cases turn
  · obtain ⟨U, V, hSq, hU, hV, hWeak, hWords⟩ :=
      mixed_private_profiles_of_stationary hH hwp hm hN hCuts hPrivate
    obtain ⟨ψ, hProper, hChart, hP, hW, hCa, hPh, hMarkEq, hSp, hCard, _, _⟩ :=
      mixed_calibrated_d_chart hH hwp hm hN hCuts ht hts hs hMark hsFresh htMem
        hSq hU hV hWeak hMarks hWords
    have hI := (SkewRibbonPeriod.interior_eq_empty_iff_card_eq_span hProper.1.1).mpr
      (hCard.trans hSp.symm)
    exact ⟨ψ, hProper, hChart, hP.trans hpCast, hW, hCa, hPh,
      ⟨0, by simpa [SkewGluing.translate_zero] using hMarkEq⟩, hSp, hCard, hI, finish ψ hProper hChart⟩
  · have hNRot : (span (rotate H) : ℤ) = (span χ.D : ℤ) * χ.ω.period.toNat + χ.ω.width := by
      rwa [span_rotate]
    obtain ⟨U, V, hSq, hU, hV, hWeak, hWords⟩ :=
      mixed_private_profiles_of_stationary (isConnectedSkew_rotate hH) hwp hm hNRot hCutsRot hPrivate
    obtain ⟨ψ, hProper, hChart, hP, hW, hCa, hPh, hMarkEq, hSp, hCard, _, _⟩ :=
      mixed_calibrated_c_chart hH hwp hm hN hCutsRot ht hts hs hMark hsFresh htMem
        hSq hU hV hWeak hMarks hWords
    have hI := (SkewRibbonPeriod.interior_eq_empty_iff_card_eq_span hProper.1.1).mpr
      (hCard.trans hSp.symm)
    exact ⟨ψ, hProper, hChart, hP.trans hpCast, hW, hCa, hPh, hMarkEq, hSp, hCard, hI,
      finish ψ hProper hChart⟩

end SkewRestorationBash
