/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedSpanningNative
import SkewRestorationBash.Exit.MixedPinNativeAssembly
import SkewRestorationBash.Exit.MixedAllLivePinData
import SkewRestorationBash.Exit.RibbonMixedShapeExit

/-!
# The marked return of the all-east mixed (c) chart with a connected spanning zero board

`MixedSpanningZero χ` is the shape of the zero board of the mark `(insert t ((betaX W).erase s), betaY W)`
with `0 < t` and positive height on `[0, w - 1]`: it has no square cut, so the first caps have no
reader starts and the covered shape does not describe the chart.  `MixedSpanningPinData` is the
pin-level data of such a chart: a connected diagram `ZD` of span `w` and area `area W - (s - t)` whose
beta heads carry the caps at every pin.  `mixed_spanning_native_of_pin_data` derives the native
data of the carrying reading, with every window of zero type, from it, and
`mixed_spanning_return_of_native` the data of the marked return (`mixed_gate_of_flags_live` with every
step non-live).

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing MarkedInner SkewAreaInduction SkewRibbonPeriod

/-- **The all-east shape with a connected spanning zero board.** -/
def MixedSpanningZero (χ : Chart) : Prop :=
  ∀ {s t : ℤ}, χ.ω.IsPhases s t → 0 < t ∧
    ∀ k : ℤ, 0 ≤ k → k < (χ.ω.width : ℤ) →
      0 < height (insert t ((betaX χ.ω.W).erase s)) (betaY χ.ω.W) k

/-- **The spanning shape of a case-(c) chart.** -/
def MixedSpanningShape (χ : Chart) : Prop :=
  χ.ω.case = .c ∧ 2 ≤ span χ.D ∧
    (∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D (j : ℤ) = false) ∧
    MixedSpanningZero χ

/-- **The pin-level data of a chart with a connected spanning zero board.**  The zero board is the
connected diagram `ZD` of span `w` and area `area W - (s - t)`; at every pin its heads carry the
caps, as `MixedLivePinCaps` for the diagram `ZD`.  **Not proved.** -/
def MixedSpanningPinData : Prop :=
  ∀ {H : Diagram} {χ : Chart} {N : ℕ}
    (_hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (_hW : χ.ω.W.Nonempty) (_hc : χ.ω.case = .c) (_hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (_hph : χ.ω.IsPhases s t)
    (_hF : IsConnectedSkew (χ.ω.compose χ.D)) (_hNF : span (χ.ω.compose χ.D) = N + 1)
    (_hH : IsConnectedSkew H) (_hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (_hNH : span H = N + 1)
    (_hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D (j : ℤ) = false)
    (_hM2 : 2 ≤ span χ.D) (_hSZ : MixedSpanningZero χ),
    ∃ ZD : Diagram, IsConnectedSkew ZD ∧ span ZD = χ.ω.width ∧
      (ZD.card : ℤ) = (χ.ω.W.card : ℤ) - (s - t) ∧
      ∀ j : ℕ, 0 < j → j < span χ.D →
        MixedLivePinCaps ZD H χ.ω.width χ.ω.period.toNat
          (fun σ => mixedCapCols (mixedCalibratedRead H σ) χ.ω.width)
          (fun σ => mixedCapRows (mixedCalibratedRead H σ) χ.ω.width) j

/-- **The literal native data of the all-east mate with a connected spanning zero board.**  The
statement of `MixedAllLiveNative` with every window of zero type. -/
def MixedSpanningNative : Prop :=
  ∀ {H : Diagram} {χ : Chart} {N : ℕ}
    (_hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (_hW : χ.ω.W.Nonempty) (_hc : χ.ω.case = .c) (_hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (_hph : χ.ω.IsPhases s t)
    (_hF : IsConnectedSkew (χ.ω.compose χ.D)) (_hNF : span (χ.ω.compose χ.D) = N + 1)
    (_hH : IsConnectedSkew H) (_hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (_hNH : span H = N + 1)
    (_hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D (j : ℤ) = false)
    (_hM2 : 2 ≤ span χ.D) (_hSZ : MixedSpanningZero χ),
    ∃ (turn : Bool) (XU YU : Finset ℤ) (t' s' : ℤ) (Cd : Finset ℤ),
      s' ∈ XU ∧ t' ∉ XU ∧ t' < s' ∧ s' ≤ (χ.ω.width : ℤ) ∧ 0 ≤ t' ∧
      MixedMarkedFlagProfile XU YU χ.ω.width ∧
      ((s' = (χ.ω.width : ℤ) ∧
          Cd = mixedReflectFlags χ.ω.width (insert t' (XU.erase s'))) ∨
        (s' < (χ.ω.width : ℤ) ∧ (χ.ω.width : ℤ) ∈ insert t' (XU.erase s') ∧
          Cd = insert ((χ.ω.width : ℤ) - s')
            ((mixedReflectFlags χ.ω.width (insert t' (XU.erase s'))).erase 0))) ∧
      (∀ j : ℕ, 0 < j → j < span χ.D → ∀ x : ℕ, x ≤ χ.ω.width →
        (Xw (mixedCalibratedRead H turn) ((j * χ.ω.period.toNat + x : ℕ) : ℤ) = 1 ↔
            (x : ℤ) ∈ mixedReflectFlags χ.ω.width YU) ∧
          (Yw (mixedCalibratedRead H turn) ((j * χ.ω.period.toNat + x : ℕ) : ℤ) = 1 ↔
            (x : ℤ) ∈ mixedReflectFlags χ.ω.width (insert t' (XU.erase s')))) ∧
      (∀ x : ℕ, 1 ≤ x → x ≤ χ.ω.width →
        (Xw (mixedCalibratedRead H turn) (x : ℤ) = 1 ↔
            (x : ℤ) ∈ mixedReflectFlags χ.ω.width YU) ∧
          (Yw (mixedCalibratedRead H turn) (x : ℤ) = 1 ↔ (x : ℤ) ∈ Cd)) ∧
      (∀ x : ℕ, 1 ≤ x → x ≤ χ.ω.width →
        (Xw (rotate (mixedCalibratedRead H turn)) (x : ℤ) = 1 ↔
            (x : ℤ) ∈ (insert t' (XU.erase s')).erase t') ∧
          (Yw (rotate (mixedCalibratedRead H turn)) (x : ℤ) = 1 ↔ (x : ℤ) ∈ YU.erase 0))

/-- **The native data of the all-east mate with a connected spanning zero board from the pin-level
data.** -/
theorem mixed_spanning_native_of_pin_data (hpin : MixedSpanningPinData) : MixedSpanningNative := by
  classical
  intro H χ N hχ hW hc hI s t hph hF hNF hH hs hNH hAE hM2 hSZ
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
  obtain ⟨ZD, hZc, hZw, hZcard, hpinZ⟩ := hpin hχ hW hc hI hph hF hNF hH hs hNH hAE hM2 hSZ
  have hweight : mixedFlagWeight (castFlags (mixedCapRows (mixedCalibratedRead H false) χ.ω.width))
        (castFlags (mixedCapCols (mixedCalibratedRead H false) χ.ω.width)) +
      mixedFlagWeight (castFlags (mixedCapRows (mixedCalibratedRead H true) χ.ω.width))
        (castFlags (mixedCapCols (mixedCalibratedRead H true) χ.ω.width)) =
      2 * (ZD.card : ℤ) + (s - t) - (χ.ω.width : ℤ) := by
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
    linarith
  obtain ⟨turn, XU, YU, t', s', Cd, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
    mixed_spanning_native_of_pin_flags (W := ZD) (H := H) (w := χ.ω.width) (p := χ.ω.period.toNat)
      (M := span χ.D) hsource hZc hH hHspan hM2
      (fun σ => mixedCapCols (mixedCalibratedRead H σ) χ.ω.width)
      (fun σ => mixedCapRows (mixedCalibratedRead H σ) χ.ω.width)
      (fun σ => ⟨fun x hx => by
          simp only [mixedCapRows, Finset.mem_filter, Finset.mem_range] at hx
          exact ⟨hx.2.1, Nat.lt_succ_iff.mp hx.1⟩,
        fun x hx => by
          simp only [mixedCapCols, Finset.mem_filter, Finset.mem_range] at hx
          exact ⟨hx.2.1, Nat.lt_succ_iff.mp hx.1⟩⟩)
      (fun σ x h1 h2 => ⟨(mem_mixedCapRows h1 h2).symm, (mem_mixedCapCols h1 h2).symm⟩)
      hpinZ hweight
  exact ⟨turn, XU, YU, t', s', Cd, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

/-- **The marked return on the spanning shape from its native data.** -/
theorem mixed_spanning_return_of_native (hN : MixedSpanningNative) :
    MixedShapeReturn MixedSpanningShape := by
  classical
  intro F H χ hχ hH hs hI hmix hshape
  obtain ⟨hc, hM2, hAE, hSZ⟩ := hshape
  have hωn : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hmix.1⟩
  obtain ⟨s, t, hph⟩ := hωn.exists_phases
  obtain ⟨v, hv⟩ := hχ.2.1
  have hv' : F = translate v (χ.ω.compose χ.D) := hv
  have hχ₀ : χ.IsSourceMinimal (χ.ω.compose χ.D) :=
    isSourceMinimal_of_translate (v := v) (by rwa [← hv'])
  have hF₀ : IsConnectedSkew (χ.ω.compose χ.D) := isConnectedSkew_of_isSourceMinimal hχ₀
  have hEq₀ : cellSchur (χ.ω.compose χ.D) = cellSchur H := by
    have h := hs
    rw [hv', cellSchur_translate] at h
    exact h
  obtain ⟨N, hNF⟩ : ∃ N, span (χ.ω.compose χ.D) = N + 1 :=
    ⟨span (χ.ω.compose χ.D) - 1, by have := span_pos hF₀; omega⟩
  have hNH : span H = N + 1 := (span_eq_of_cellSchur_eq hF₀ hH hEq₀).symm.trans hNF
  obtain ⟨hM, hw, hwp, hFspan, hHspan, -⟩ := ordinary_one_tail_original_grid hχ₀ hmix.1 hI hH hEq₀
  obtain ⟨turn, XU, YU, t', s', Cd, hs'U, ht'U, hts, hs'w, ht'0, hProf, hcap, hpin, hinit, hcapc⟩ :=
    hN hχ₀ hmix.1 hc hI hph hF₀ hNF hH hEq₀ hNH hAE hM2 hSZ
  set U := XU with hUdef
  set Xc := insert t' (U.erase s') with hXc
  have hnot : t' ∉ U.erase s' := fun h => ht'U (Finset.mem_of_mem_erase h)
  have hmark : insert s' (Xc.erase t') = U := by
    rw [hXc, Finset.erase_insert hnot]; exact Finset.insert_erase hs'U
  have hRc : IsConnectedSkew (mixedCalibratedRead H turn) := by
    cases turn
    · simpa [mixedCalibratedRead] using hH
    · simpa [mixedCalibratedRead] using isConnectedSkew_rotate hH
  have hRN : span (mixedCalibratedRead H turn) = span χ.D * χ.ω.period.toNat + χ.ω.width := by
    cases turn
    · simpa [mixedCalibratedRead] using hHspan
    · simpa [mixedCalibratedRead, span_rotate] using hHspan
  obtain ⟨s'', t'', X', Y', h1, h2, h3, h4, h5, h6, h7⟩ := mixed_gate_of_flags_live hRc
    (fun _ => false) hRN (Xc := Xc) (Yc := YU) (Cd := Cd) (t' := t') (s' := s')
    (Finset.mem_insert_self _ _)
    (by
      intro h
      rcases Finset.mem_insert.mp h with h | h
      · omega
      · exact (Finset.notMem_erase s' U) h)
    hts hs'w ht'0 (by rw [hmark]; exact hProf) hcap
    (fun j hj hjM x hx => by
      have := hpin j hj hjM x hx
      refine ⟨this.1, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact this.2)
    hinit hcapc
  exact ⟨turn, s'', t'', X', Y', fun _ => false, h1, h2, h3, h4, h5, h6, h7⟩

end SkewRestorationBash
