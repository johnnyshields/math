/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedPinNative
import SkewRestorationBash.Exit.MixedAllLiveNative
import SkewRestorationBash.Exit.MixedMateCapPair
import SkewRestorationBash.Exit.MixedCapCuts

/-!
# `MixedAllLiveNative` from the pin-level data of the live pins

`MixedAllLivePinData` is the pin-level conclusion `MixedLivePinCaps` at every live pin of an
all-live mixed (c) chart, for the caps `mixedCapRows`, `mixedCapCols` of the two readings of the
mate: the window components of the heads, their connected index-of-`W` beta diagrams, the dictionary
between the closed flags and the flags of the window components, and the shape of the two caps (the
deficient cap with exactly the proper columns of its head and all rows but one, the other cap with
all rows and one inserted column).  It is the conclusion that the residue branch at a live pin
(`mixed_live_caps_at_pin`) delivers once the pin-level inputs are discharged from the chart.

`mixed_all_live_native_of_pin_data` shows that `MixedAllLivePinData` implies `MixedAllLiveNative`:
the contacts, the flag profile and the cap contact come from the paired cap weight
(`mixed_c_mate_cap_weights`) by `mixed_native_of_pin_flags`.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing MarkedInner SkewAreaInduction SkewRibbonPeriod

/-- The rows of the cap of the reading `R`: its words equal to one at the positive seats of the
first window. -/
def mixedCapRows (R : Diagram) (w : ℕ) : Finset ℕ :=
  (Finset.range (w + 1)).filter fun x => 1 ≤ x ∧ Xw R (x : ℤ) = 1

/-- The columns of the cap of the reading `R`. -/
def mixedCapCols (R : Diagram) (w : ℕ) : Finset ℕ :=
  (Finset.range (w + 1)).filter fun x => 1 ≤ x ∧ Yw R (x : ℤ) = 1

theorem mem_mixedCapRows {R : Diagram} {w x : ℕ} (h1 : 1 ≤ x) (hw : x ≤ w) :
    x ∈ mixedCapRows R w ↔ Xw R (x : ℤ) = 1 := by
  simp [mixedCapRows, Nat.lt_succ_iff, hw, h1]

theorem mem_mixedCapCols {R : Diagram} {w x : ℕ} (h1 : 1 ≤ x) (hw : x ≤ w) :
    x ∈ mixedCapCols R w ↔ Yw R (x : ℤ) = 1 := by
  simp [mixedCapCols, Nat.lt_succ_iff, hw, h1]

/-- **The pin-level data of an all-live mixed (c) chart.**  At every pin `j` of the grid, the
conclusion of the residue branch of the pin: this is what a live pin delivers once its inputs are
discharged from the chart, and the only input of `mixed_all_live_native_of_pin_data` beyond the
chart.  The pin `span D - j` is live as well, because the turned window at the pin `j` is the
window of the source at that pin. -/
def MixedAllLivePinData : Prop :=
  ∀ {H : Diagram} {χ : Chart} {N : ℕ}
    (_hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (_hW : χ.ω.W.Nonempty) (_hc : χ.ω.case = .c) (_hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (_hph : χ.ω.IsPhases s t)
    (_hF : IsConnectedSkew (χ.ω.compose χ.D)) (_hNF : span (χ.ω.compose χ.D) = N + 1)
    (_hH : IsConnectedSkew H) (_hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (_hNH : span H = N + 1) (j : ℕ) (_hj : 0 < j) (_hjM : j < span χ.D)
    (_hbit : ordinarySourceLiveBit χ.D (j : ℤ) = true)
    (_hbit' : ordinarySourceLiveBit χ.D ((span χ.D - j : ℕ) : ℤ) = true),
    MixedLivePinCaps χ.ω.W H χ.ω.width χ.ω.period.toNat
      (fun σ => mixedCapCols (mixedCalibratedRead H σ) χ.ω.width)
      (fun σ => mixedCapRows (mixedCalibratedRead H σ) χ.ω.width) j

/-- The top variable of a connected diagram is its span. -/
theorem xi_zero_of_span {D : Diagram} {N : ℕ} (hD : IsConnectedSkew D) (hspan : span D = N + 1) :
    (cellProfile D).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
  (SkewRibbonPeriod.span_eq_xi_zero hD).symm.trans (by exact_mod_cast hspan)

set_option maxHeartbeats 1600000 in
-- The weights of the caps, the cap flags and the pin data are assembled in one proof.
/-- **The literal native data of the all-live mate from the pin-level data.** -/
theorem mixed_all_live_native_of_pin_data (hpin : MixedAllLivePinData) : MixedAllLiveNative := by
  classical
  intro H χ N hχ hW hc hI s t hph hF hNF hH hs hNH hAL hM3
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hWc : IsConnectedSkew χ.ω.W := hω.nonemptyMark.2.1
  have hsource : t < s := hω.phases_lt (Or.inl hc) hph
  obtain ⟨hM, hw, hwp, hFspan, hHspan, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hFspan
  have hM0 : 0 < span χ.D := by omega
  have hMp : 0 < span χ.D * χ.ω.period.toNat := Nat.mul_pos hM0 (by omega)
  have hwN : χ.ω.width < N + 1 := by omega
  have hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    xi_zero_of_span hF hNF
  have hHT : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ) := xi_zero_of_span hH hNH
  have hHc := isConnectedSkew_rotate hH
  have hHrT : (cellProfile (rotate H)).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    xi_zero_of_span hHc (span_rotate.trans hNH)
  have hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1) := by
    simpa [add_assoc] using cF.2 0 hM0
  have hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1) := by
    simpa [add_assoc] using cFr.2 0 hM0
  have hcH : HasPhysicalSquareCutBefore H (χ.ω.width + 1) := by
    simpa [add_assoc] using cH.2 0 hM0
  have hcHr : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1) := by
    simpa [add_assoc] using cHr.2 0 hM0
  have hwt := mixed_c_mate_cap_weights hχ hW hc hI hph hF hNF hFTop hH hs hNH hwN hcut hcutr hcH
    hcHr
  -- the cap flags of the two readings
  have hflags : ∀ (D : Diagram) (hD : IsConnectedSkew D)
      (hT : (cellProfile D).2.xi 0 = ((N + 1 : ℕ) : ℤ))
      (hcD : HasPhysicalSquareCutBefore D (χ.ω.width + 1)),
      ((OneTailActualCap.ofCut D χ.ω.width hcD).rows.map Fin.valEmbedding =
          mixedCapRows D χ.ω.width) ∧
        ((OneTailActualCap.ofCut D χ.ω.width hcD).cols.map Fin.valEmbedding =
          mixedCapCols D χ.ω.width) := by
    intro D hD hT hcD
    have h := cap_flags_of_words hD hT hwN hcD
    constructor
    · ext x
      simp only [Finset.mem_map, Fin.valEmbedding_apply, mixedCapRows, Finset.mem_filter,
        Finset.mem_range]
      constructor
      · rintro ⟨i, hi, rfl⟩
        have := (h i).1.mp hi
        exact ⟨Nat.lt_succ_of_le (Nat.lt_succ_iff.mp i.2), this⟩
      · rintro ⟨hx, hx1⟩
        exact ⟨⟨x, hx⟩, (h ⟨x, hx⟩).1.mpr hx1, rfl⟩
    · ext x
      simp only [Finset.mem_map, Fin.valEmbedding_apply, mixedCapCols, Finset.mem_filter,
        Finset.mem_range]
      constructor
      · rintro ⟨i, hi, rfl⟩
        have := (h i).2.mp hi
        exact ⟨Nat.lt_succ_of_le (Nat.lt_succ_iff.mp i.2), this⟩
      · rintro ⟨hx, hx1⟩
        exact ⟨⟨x, hx⟩, (h ⟨x, hx⟩).2.mpr hx1, rfl⟩
  obtain ⟨hR0, hC0⟩ := hflags H hH hHT hcH
  obtain ⟨hR1, hC1⟩ := hflags (rotate H) hHc hHrT hcHr
  have hweight : mixedFlagWeight (castFlags (mixedCapRows (mixedCalibratedRead H false) χ.ω.width))
        (castFlags (mixedCapCols (mixedCalibratedRead H false) χ.ω.width)) +
      mixedFlagWeight (castFlags (mixedCapRows (mixedCalibratedRead H true) χ.ω.width))
        (castFlags (mixedCapCols (mixedCalibratedRead H true) χ.ω.width)) =
      2 * (χ.ω.W.card : ℤ) - s + t - (χ.ω.width : ℤ) := by
    have e : ∀ (R C : Finset (Fin (χ.ω.width + 1))),
        mixedFlagWeight (castFlags (R.map Fin.valEmbedding)) (castFlags (C.map Fin.valEmbedding)) =
          (∑ i ∈ R, (i.val : ℤ)) - ∑ i ∈ C, (i.val : ℤ) := by
      intro R C
      unfold mixedFlagWeight
      rw [sum_castFlags, sum_castFlags, Finset.sum_map, Finset.sum_map]
      rfl
    have h0 := e (OneTailActualCap.ofCut H χ.ω.width hcH).rows
      (OneTailActualCap.ofCut H χ.ω.width hcH).cols
    have h1 := e (OneTailActualCap.ofCut (rotate H) χ.ω.width hcHr).rows
      (OneTailActualCap.ofCut (rotate H) χ.ω.width hcHr).cols
    rw [hR0, hC0] at h0
    rw [hR1, hC1] at h1
    have hW' := mixedFlagWeight_betaXY hWc
    simp only [mixedCalibratedRead, Bool.false_eq_true, ite_false, ite_true]
    rw [h0, h1, hwt, hW']
  obtain ⟨turn, XU, YU, t', s', Cd, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
    mixed_native_of_pin_flags (W := χ.ω.W) (H := H) (w := χ.ω.width) (p := χ.ω.period.toNat)
      (M := span χ.D) hsource hWc hH hHspan (by omega)
      (fun σ => mixedCapCols (mixedCalibratedRead H σ) χ.ω.width)
      (fun σ => mixedCapRows (mixedCalibratedRead H σ) χ.ω.width)
      (fun σ => ⟨fun x hx => by
          simp only [mixedCapRows, Finset.mem_filter, Finset.mem_range] at hx
          exact ⟨hx.2.1, Nat.lt_succ_iff.mp hx.1⟩,
        fun x hx => by
          simp only [mixedCapCols, Finset.mem_filter, Finset.mem_range] at hx
          exact ⟨hx.2.1, Nat.lt_succ_iff.mp hx.1⟩⟩)
      (fun σ x h1 h2 => ⟨(mem_mixedCapRows h1 h2).symm, (mem_mixedCapCols h1 h2).symm⟩)
      (fun j hj hjM => hpin hχ hW hc hI hph hF hNF hH hs hNH j hj hjM (hAL j hj hjM)
        (hAL (span χ.D - j) (by omega) (by omega))) hweight
  exact ⟨turn, XU, YU, t', s', Cd, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

/-- **The marked return on the all-live shape from the pin-level data.** -/
theorem mixed_all_live_return_of_pin_data (hpin : MixedAllLivePinData) :
    MixedShapeReturn MixedAllLiveShape :=
  mixed_all_live_return_of_native (mixed_all_live_native_of_pin_data hpin)

end SkewRestorationBash
