/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedLiveCapsAtPin
import SkewRestorationBash.Exit.MixedLivePinChart
import SkewRestorationBash.Exit.MixedPinNativeAssembly

/-!
# The pin-level data of an all-live mixed (c) chart

`mixed_all_live_pin_data` discharges `MixedAllLivePinData`: the sources, the cuts, the pair
identity, the words and the monic root of a live pin are produced from the chart as in
`mixed_live_pin_branch_data_of_chart`, the mate caps are the `OneTailActualCap`s of the two
readings of the mate cut at the width of the mark, and `mixed_live_caps_at_pin` returns the heads
and the shape of the two caps.  The flags of the cap of a reading are `mixedCapRows`,
`mixedCapCols` of that reading (`mixed_cap_map_flags`).

Sorry-free.
-/

open scoped Matrix Polynomial
open Polynomial

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction MarkedInner
open SkewCoframeRigidity.Coframe (rowSet colSet)

/-- The flags of the actual cap of a connected read are `mixedCapRows`, `mixedCapCols`. -/
theorem mixed_cap_map_flags {D : Diagram} (hD : IsConnectedSkew D) {N w : ℕ}
    (hT : (cellProfile D).2.xi 0 = ((N + 1 : ℕ) : ℤ)) (hwN : w < N + 1)
    (hcD : HasPhysicalSquareCutBefore D (w + 1)) :
    (OneTailActualCap.ofCut D w hcD).rows.map Fin.valEmbedding = mixedCapRows D w ∧
      (OneTailActualCap.ofCut D w hcD).cols.map Fin.valEmbedding = mixedCapCols D w := by
  classical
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

set_option maxHeartbeats 3200000 in
-- The chart, the cuts, the words and both caps are assembled in one proof.
/-- **The pin-level data of an all-live mixed (c) chart.** -/
theorem mixed_all_live_pin_data : MixedAllLivePinData := by
  intro H χ N hχ hW hc hI s t hph hF hNF hH hs hNH j hj hjM hbit hbit'
  classical
  have hF : IsConnectedSkew (χ.ω.compose χ.D) := isConnectedSkew_of_isSourceMinimal hχ
  obtain ⟨hM, hw0, hpw, hSF, hSH, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hspF : span (χ.ω.compose χ.D) = span χ.D * χ.ω.period.toNat + χ.ω.width := hSF
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hspF
  have hN' : span χ.D * χ.ω.period.toNat ≤ N + 1 := by omega
  have hωLN : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hWc : IsConnectedSkew χ.ω.W := hωLN.nonemptyMark.2.1
  have hJ : j * χ.ω.period.toNat + (χ.ω.width + 1) ≤ N + 1 := tts_band_bound hN' hpw hjM
  have hU := fun σ : Bool => mixed_live_mate_corner hχ hW hc hI hph hF hNF hH hs hNH hj hjM
    hbit hbit' hJ σ
  choose U' hU'c hrest using hU
  have hU'sp : ∀ σ, span (U' σ) = χ.ω.width := fun σ => (hrest σ).1
  have hU'S : ∀ σ, cellSchur (U' σ) = cellSchur χ.ω.W := fun σ => (hrest σ).2.1
  have hU'w := fun σ => (hrest σ).2.2.1
  have hQ : (cellProfile χ.ω.W).2.xi 0 = (χ.ω.width : ℤ) := by
    rw [← SkewRibbonPeriod.span_eq_xi_zero hWc]; rfl
  obtain ⟨α, hα⟩ : ∃ α : markedCapLowerField χ.ω.width,
      noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile χ.ω.W).2 :=
    ⟨_, (ordinary_no_tail_intrinsic_anchor (cellProfile χ.ω.W).2 hQ hw0).2⟩
  have hspW : span χ.ω.W = χ.ω.width := rfl
  have hspWr : span (rotate χ.ω.W) = χ.ω.width := span_rotate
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
  let US : Bool → Diagram := fun σ => if σ then rotate χ.ω.W else χ.ω.W
  have hUS : ∀ σ, IsConnectedSkew (US σ)
    | false => hWc
    | true => isConnectedSkew_rotate hWc
  have hspUS : ∀ σ, span (US σ) = χ.ω.width
    | false => hspW
    | true => hspWr
  have hSS : ∀ σ, cellSchur (US σ) = cellSchur χ.ω.W
    | false => rfl
    | true => cellSchur_rotate _
  have hwordS : ∀ σ (k : ℕ), k ≤ χ.ω.width →
      Xw (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF σ).diagram
          ((j * χ.ω.period.toNat + k : ℕ) : ℤ) = Xw (US σ) k ∧
        Yw (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF σ).diagram
          ((j * χ.ω.period.toNat + k : ℕ) : ℤ) = Yw (US σ) k
    | false, k, hk => mixed_live_window_words hχ hW hc hI hph hF hspF hj hjM hbit hk
    | true, k, hk => mixed_live_turned_window_words hχ hW hc hI hph hF hspF hj hjM hbit' hk
  have hbitW : ∀ k : ℕ, k ≤ χ.ω.width → Xw χ.ω.W k = 0 ∨ Xw χ.ω.W k = 1 := fun k hk =>
    Xw_bit hWc (by positivity) (by rw [hspW]; exact_mod_cast hk)
  have hcapX : ∀ σ (x : ℕ), 1 ≤ x → x ≤ χ.ω.width →
      Xw (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF σ).diagram (x : ℤ) = 1 →
      Xw (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF σ).diagram
        ((j * χ.ω.period.toNat + x : ℕ) : ℤ) = 1
    | false, x, h1, h2, h => by
      have hcw := (mixed_live_cap_words hχ hW hc hph rfl h2).1
      have hww := (mixed_live_window_words hχ hW hc hI hph hF hspF hj hjM hbit h2).1
      change Xw (χ.ω.compose χ.D) ((j * χ.ω.period.toNat + x : ℕ) : ℤ) = 1
      change Xw (χ.ω.compose χ.D) (x : ℤ) = 1 at h
      rw [hww]
      rw [hcw] at h
      have hb := hbitW x h2
      by_cases hxs : (x : ℤ) = s
      · rw [ite_eq_left hxs] at h
        omega
      · rw [ite_eq_right hxs] at h
        omega
    | true, x, h1, h2, h => mixed_live_turned_capX hχ hW hc hph hF rfl hspF hj hjM h2 h
  have hcapY : ∀ σ (y : ℕ), 1 ≤ y → y ≤ χ.ω.width →
      Yw (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF σ).diagram
        ((j * χ.ω.period.toNat + y : ℕ) : ℤ) = 1 →
      Yw (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF σ).diagram (y : ℤ) = 1
    | false, y, h1, h2, h => by
      have hcw := (mixed_live_cap_words hχ hW hc hph rfl h2).2
      have hww := (mixed_live_window_words hχ hW hc hI hph hF hspF hj hjM hbit h2).2
      change Yw (χ.ω.compose χ.D) (y : ℤ) = 1
      change Yw (χ.ω.compose χ.D) ((j * χ.ω.period.toNat + y : ℕ) : ℤ) = 1 at h
      rw [hww] at h
      rw [hcw]
      exact h
    | true, y, h1, h2, h => mixed_live_turned_capY hχ hW hc hI hph hF rfl hspF hj hjM hbit' h2 h
  have hband := ordinary_one_tail_original_band_pair hF hH hs hNF hNH hN hpw hjM
  have hDg : ∀ σ : Bool, (oneTailOriginalRead H hH hNH σ).diagram = if σ then rotate H else H :=
    fun σ => by cases σ <;> rfl
  have hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    xi_zero_of_span hF hNF
  have hHT : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ) := xi_zero_of_span hH hNH
  have hHrT : (cellProfile (rotate H)).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    xi_zero_of_span (isConnectedSkew_rotate hH) (span_rotate.trans hNH)
  have hwN : χ.ω.width < N + 1 := by omega
  let A : ∀ σ : Bool, OneTailActualCap (if σ then rotate H else H) χ.ω.width
    | false => OneTailActualCap.ofCut H χ.ω.width hcapH
    | true => OneTailActualCap.ofCut (rotate H) χ.ω.width hcapHr
  obtain ⟨E, hEc, hEw, hdict, τ, hτ1, hτ2⟩ := mixed_live_caps_at_pin (w := χ.ω.width)
    (M := span χ.D) (p := χ.ω.period.toNat) (F := χ.ω.compose χ.D) (H := H) rfl rfl hχ hW hc hI
    hH hs hph hNF hNH hFTop hcapF hcapFr
    (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF) (oneTailOriginalRead H hH hNH) hDsC hDC hN'
    hw0 hpw hj hjM cutsS cuts capS hDg A hUS hU'c hWc hspUS hU'sp hspW hSS hU'S hwordS hU'w
    hcapX hcapY α hα hband
  have hfl : ∀ σ : Bool, (A σ).rows.map Fin.valEmbedding =
        mixedCapRows (mixedCalibratedRead H σ) χ.ω.width ∧
      (A σ).cols.map Fin.valEmbedding = mixedCapCols (mixedCalibratedRead H σ) χ.ω.width
    | false => mixed_cap_map_flags hH hHT hwN hcapH
    | true => mixed_cap_map_flags (isConnectedSkew_rotate hH) hHrT hwN hcapHr
  refine ⟨E, U', hU'c, hU'sp, hU'S, ?_, hEc, hEw, hdict, τ, ?_, ?_⟩
  · intro σ k hk
    cases σ
    · exact hU'w false k hk
    · exact hU'w true k hk
  · obtain ⟨hc1, a, ha, hna, hr⟩ := hτ1
    beta_reduce
    refine ⟨by rw [← (hfl τ).2]; exact hc1, a, ha, by rw [← (hfl τ).1]; exact hna, ?_⟩
    rw [← (hfl τ).1]; exact hr
  · obtain ⟨u, hu, hc2, hr2⟩ := hτ2
    beta_reduce
    refine ⟨u, hu, by rw [← (hfl (!τ)).2]; exact hc2, ?_⟩
    rw [← (hfl (!τ)).1]; exact hr2

/-- **The literal native data of the all-live mate.** -/
theorem mixed_all_live_native_data : MixedAllLiveNative :=
  mixed_all_live_native_of_pin_data mixed_all_live_pin_data

/-- **The marked return on the all-live shape.** -/
theorem mixed_all_live_return_data : MixedShapeReturn MixedAllLiveShape :=
  mixed_all_live_return_of_pin_data mixed_all_live_pin_data

end SkewRestorationBash
