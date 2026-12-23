/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedAllLiveExit
import SkewRestorationBash.Exit.MixedPinNativeAssembly
import SkewRestorationBash.Exit.MixedAllLivePinData

/-!
# The all-live shape with two grids

The statements and theorems of the all-live chain (`MixedAllLiveNative`, the band decomposition, the
unit exclusion, the balanced branch and the chart exit) for a case-(c) chart with `span D = 2`, whose
single interior step is live.  The pin `1` is its own mirror (`M - 1 = 1`), so both readings carry the
live component at that one pin, the stationarity of the turned band between the pins `1` and `M - 1`
is trivial, and the band statements reduce to the upper agreement of the first two forward bands.  The
pin-level data are those of `MixedAllLivePinData`, which is stated per pin and so applies unchanged.

Every statement here is the `span D = 2` form of the statement without the suffix; the proofs are those
of the chain with the hypothesis `3 ≤ span D` replaced by `span D = 2`.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewGluing.MarkedInner SkewAreaInduction SkewRibbonPeriod
open SkewCoframeRigidity.Coframe (CohField)

/-- **The all-live shape with two grids**: the single interior step is live. -/
def MixedAllLiveShapeTwo (χ : Chart) : Prop :=
  χ.ω.case = .c ∧ span χ.D = 2 ∧
    (∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D (j : ℤ) = true)

/-- **The literal native data of the all-live mate.**  The same as `MixedLiveNative` for a source
whose interior bits are all live: for some reading `R` of the mate, flags `(XU, YU)` of a mark (the live
component of the mate itself, not necessarily the mark of the source) and contacts `t' < s'`, the words
of `R` at every interior window are the reflected flags `(YU, XU)`, those at the initial window are
the reflected column flags with the actual initial cap, and those of the half-turn in its cap window
are the deleting cap `(Xc.erase t', YU.erase 0)` with the candidate zero
`Xc = insert t' (XU.erase s')`. -/
def MixedAllLiveNativeTwo : Prop :=
  ∀ {H : Diagram} {χ : Chart} {N : ℕ}
    (_hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (_hW : χ.ω.W.Nonempty) (_hc : χ.ω.case = .c) (_hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (_hph : χ.ω.IsPhases s t)
    (_hF : IsConnectedSkew (χ.ω.compose χ.D)) (_hNF : span (χ.ω.compose χ.D) = N + 1)
    (_hH : IsConnectedSkew H) (_hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (_hNH : span H = N + 1)
    (_hAL : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D (j : ℤ) = true)
    (_hM2 : span χ.D = 2),
    ∃ (turn : Bool) (XU YU : Finset ℤ) (t' s' : ℤ) (Cd : Finset ℤ),
      s' ∈ XU ∧ t' ∉ XU ∧ t' < s' ∧ s' ≤ (χ.ω.width : ℤ) ∧ 0 ≤ t' ∧
      MixedMarkedFlagProfile (XU) (YU) χ.ω.width ∧
      ((s' = (χ.ω.width : ℤ) ∧
          Cd = mixedReflectFlags χ.ω.width (insert t' ((XU).erase s'))) ∨
        (s' < (χ.ω.width : ℤ) ∧ (χ.ω.width : ℤ) ∈ insert t' ((XU).erase s') ∧
          Cd = insert ((χ.ω.width : ℤ) - s')
            ((mixedReflectFlags χ.ω.width (insert t' ((XU).erase s'))).erase 0))) ∧
      (∀ j : ℕ, 0 < j → j < span χ.D → ∀ x : ℕ, x ≤ χ.ω.width →
        (Xw (mixedCalibratedRead H turn) ((j * χ.ω.period.toNat + x : ℕ) : ℤ) = 1 ↔
            (x : ℤ) ∈ mixedReflectFlags χ.ω.width (YU)) ∧
          (Yw (mixedCalibratedRead H turn) ((j * χ.ω.period.toNat + x : ℕ) : ℤ) = 1 ↔
            (x : ℤ) ∈ mixedReflectFlags χ.ω.width (XU))) ∧
      (∀ x : ℕ, 1 ≤ x → x ≤ χ.ω.width →
        (Xw (mixedCalibratedRead H turn) (x : ℤ) = 1 ↔
            (x : ℤ) ∈ mixedReflectFlags χ.ω.width (YU)) ∧
          (Yw (mixedCalibratedRead H turn) (x : ℤ) = 1 ↔ (x : ℤ) ∈ Cd)) ∧
      (∀ x : ℕ, 1 ≤ x → x ≤ χ.ω.width →
        (Xw (rotate (mixedCalibratedRead H turn)) (x : ℤ) = 1 ↔
            (x : ℤ) ∈ (insert t' ((XU).erase s')).erase t') ∧
          (Yw (rotate (mixedCalibratedRead H turn)) (x : ℤ) = 1 ↔
            (x : ℤ) ∈ (YU).erase 0))


/-- **The marked return on the all-live shape from the literal native data.** -/
theorem mixed_all_live_return_of_native_two (hN : MixedAllLiveNativeTwo) :
    MixedShapeReturn MixedAllLiveShapeTwo := by
  classical
  intro F H χ hχ hH hs hI hmix hshape
  obtain ⟨hc, hMtwo, hAL⟩ := hshape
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
    hN hχ₀ hmix.1 hc hI hph hF₀ hNF hH hEq₀ hNH hAL hMtwo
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
    (fun _ => true) hRN (Xc := Xc) (Yc := YU) (Cd := Cd) (t' := t') (s' := s')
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
      simp only [↓reduceIte, hmark]
      exact this.2)
    hinit hcapc
  exact ⟨turn, s'', t'', X', Y', fun _ => true, h1, h2, h3, h4, h5, h6, h7⟩


/-- **The three band statements of the all-live shape.**  For a chart whose interior steps are all
live and a mate `H` of the same Schur function: the turned band of `H` at the pin `1` equals the one
at the pin `M - 1`; the interior bands of both readings are equal; and the first two forward bands
agree on and above the diagonal off row zero. -/
def MixedAllLiveBandsTwo : Prop :=
  ∀ {H : Diagram} {χ : Chart} {N : ℕ}
    (_hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (_hW : χ.ω.W.Nonempty) (_hc : χ.ω.case = .c) (_hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (_hph : χ.ω.IsPhases s t)
    (_hF : IsConnectedSkew (χ.ω.compose χ.D)) (_hNF : span (χ.ω.compose χ.D) = N + 1)
    (hH : IsConnectedSkew H) (_hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1)
    (_hAL : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D (j : ℤ) = true)
    (_hM2 : span χ.D = 2),
    oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width 1 =
      oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width
        (span χ.D - 1) ∧
    (∀ (σ : Bool) (j k : ℕ), 0 < j → j < span χ.D → 0 < k → k < span χ.D →
      ∀ x y : Fin (χ.ω.width + 1), x ≤ y →
        oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width j x y =
          oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width k x y) ∧
    (∀ i k : Fin (χ.ω.width + 1), i ≠ 0 → i ≤ k →
      (oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 1 -
        oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 0) i k = 0)


/-- **The marked return on the all-live shape, from the three band statements.** -/
theorem mixed_all_live_return_two (hB : MixedAllLiveBandsTwo) : MixedShapeReturn MixedAllLiveShapeTwo := by
  classical
  intro F H χ hχ hH hs hI hmix hshape
  obtain ⟨hc, hMtwo, hAL⟩ := hshape
  have hM2 : 2 ≤ span χ.D := by omega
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
  have hFTop := cells_top_of_span hF₀ hNF
  obtain ⟨hstat, hMarkAll, hupper⟩ := hB hχ₀ hmix.1 hc hI hph hF₀ hNF hH hEq₀ hNH hAL hMtwo
  exact mixed_marked_return_of_upper_live hχ₀ hmix.1 hc hI hph hF₀ hNF hFTop hH hEq₀ hNH hAL hM2
    hstat hMarkAll hupper


/-- **The band decomposition of the all-live mate.**  The first bands of the two readings are
`Z - A`, `Z' - A'` with `A`, `A'` first-row matrices; the interior bands are `Z - U + X_k` and
`Z' - U - X_k` with `U` a first-row matrix and `X_k` vanishing on and above the diagonal.  The
clauses on the interior bands, the first bands and the first-row matrices are band parts that the
source itself realizes with `U = 0`, `X = 0` (`mixed_all_live_source_decomposition`); the
vanishing of `X_k` above the diagonal is a statement about the mate, the conclusion of the paper's
band decomposition, carried here as a hypothesis.  The exclusion of a change of the first row of
`Z - Z'` at its greatest nonzero index is not part of the statement: the two caps of the mate have
the different ranks `r` and `r + 1`, so it does not follow from an equality of cap ranks, and it is
discharged from the unit exclusion `MixedAllLiveUnitExcludedTwo` and the chart facts
(`mixed_all_live_exclusion_two`). -/
def MixedAllLiveDecompositionTwo : Prop :=
  ∀ {H : Diagram} {χ : Chart} {N : ℕ}
    (_hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (_hW : χ.ω.W.Nonempty) (_hc : χ.ω.case = .c) (_hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (_hph : χ.ω.IsPhases s t)
    (_hF : IsConnectedSkew (χ.ω.compose χ.D)) (_hNF : span (χ.ω.compose χ.D) = N + 1)
    (hH : IsConnectedSkew H) (_hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1)
    (_hAL : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D (j : ℤ) = true)
    (_hM2 : span χ.D = 2),
    ∃ (Z Z' A A' U : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1))
          SkewCoframeRigidity.Coframe.CohField)
      (X : ℕ → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1))
          SkewCoframeRigidity.Coframe.CohField),
      (∀ a b : Fin (χ.ω.width + 1), a ≠ 0 → U a b = 0) ∧
      (∀ a b : Fin (χ.ω.width + 1), a ≠ 0 → A a b = 0) ∧
      (∀ a b : Fin (χ.ω.width + 1), a ≠ 0 → A' a b = 0) ∧
      oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 0 = Z - A ∧
      oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width 0 = Z' - A' ∧
      (∀ k, 0 < k → k < span χ.D →
        oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width k =
            Z - (1 : SkewCoframeRigidity.Coframe.CohField) • U + X k ∧
          oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width k =
            Z' - (1 : SkewCoframeRigidity.Coframe.CohField) • U - X k) ∧
      (∀ j, j ≤ span χ.D → ∀ x y : Fin (χ.ω.width + 1), x ≤ y → X j x y = 0)


/-- **The band statements of the all-live shape from the data of the band decomposition.** -/
theorem mixedAllLiveBands_of_data_two {H : Diagram} {χ : Chart} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1)
    (hAL : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D (j : ℤ) = true)
    (hMtwo : span χ.D = 2)
    {Z Z' A U : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1))
      SkewCoframeRigidity.Coframe.CohField}
    {X : ℕ → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1))
      SkewCoframeRigidity.Coframe.CohField}
    (hU : ∀ a b : Fin (χ.ω.width + 1), a ≠ 0 → U a b = 0)
    (hA : ∀ a b : Fin (χ.ω.width + 1), a ≠ 0 → A a b = 0)
    (h0f : oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 0 = Z - A)
    (hj : ∀ k, 0 < k → k < span χ.D →
      oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width k =
          Z - (1 : SkewCoframeRigidity.Coframe.CohField) • U + X k ∧
        oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width k =
          Z' - (1 : SkewCoframeRigidity.Coframe.CohField) • U - X k)
    (hX : ∀ j, j ≤ span χ.D → ∀ x y : Fin (χ.ω.width + 1), x ≤ y → X j x y = 0) :
    oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width 1 =
      oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width
        (span χ.D - 1) ∧
    (∀ (σ : Bool) (j k : ℕ), 0 < j → j < span χ.D → 0 < k → k < span χ.D →
      ∀ x y : Fin (χ.ω.width + 1), x ≤ y →
        oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width j x y =
          oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width k x y) ∧
    (∀ i k : Fin (χ.ω.width + 1), i ≠ 0 → i ≤ k →
      (oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 1 -
        oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 0) i k = 0) := by
  have hup : ∀ (σ : Bool) (j k : ℕ), 0 < j → j < span χ.D → 0 < k → k < span χ.D →
      ∀ x y : Fin (χ.ω.width + 1), x ≤ y →
        oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width j x y =
          oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width k x y := by
    intro σ j k hj0 hjM hk0 hkM x y hxy
    have e1 := hj j hj0 hjM
    have e2 := hj k hk0 hkM
    have x1 := hX j hjM.le x y hxy
    have x2 := hX k hkM.le x y hxy
    cases σ
    · rw [e1.1, e2.1]
      simp only [Matrix.sub_apply, Matrix.add_apply, x1, x2]
    · rw [e1.2, e2.2]
      simp only [Matrix.sub_apply, Matrix.add_apply, x1, x2]
  refine ⟨?_, hup, ?_⟩
  · obtain ⟨hM, hw, hwp, hFspan, hHspan, cF, cFr, cH, cHr⟩ :=
      ordinary_one_tail_original_grid hχ hW hI hH hs
    have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hFspan
    have hHrT : (cellProfile (rotate H)).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
      (oneTailOriginalRead H hH hNH true).top
    exact band_stationary_of_upper (D := rotate H) hHrT hN hwp cHr (j₁ := 1)
      (j₂ := span χ.D - 1) (by omega) (by omega) (by omega) (by omega)
      (fun i k hik => hup true 1 (span χ.D - 1) (by omega) (by omega) (by omega) (by omega) i k hik)
  · intro i k hi hik
    have e1 := (hj 1 one_pos (by omega)).1
    have hz : (oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 1 -
        oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 0) i k =
        X 1 i k - U i k + A i k := by
      rw [e1, h0f]
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, one_smul]
      ring
    rw [hz, hX 1 (by omega) i k hik, hU i k hi, hA i k hi]
    ring


/-- **The band statements of the all-live shape from the band decomposition.** -/
theorem mixedAllLiveBands_of_decomposition_two (hD : MixedAllLiveDecompositionTwo) :
    MixedAllLiveBandsTwo := by
  intro H χ N hχ hW hc hI s t hph hF hNF hH hs hNH hAL hMtwo
  obtain ⟨Z, Z', A, A', U, X, hU, hA, hA', h0f, h0t, hj, hX⟩ :=
    hD hχ hW hc hI hph hF hNF hH hs hNH hAL hMtwo
  exact mixedAllLiveBands_of_data_two hχ hW hc hI hph hF hNF hH hs hNH hAL hMtwo hU hA h0f hj hX


/-- **The literal native data of the all-live mate from the pin-level data.** -/
theorem mixed_all_live_native_of_pin_data_two (hpin : MixedAllLivePinData) : MixedAllLiveNativeTwo := by
  classical
  intro H χ N hχ hW hc hI s t hph hF hNF hH hs hNH hAL hMtwo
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
theorem mixed_all_live_return_of_pin_data_two (hpin : MixedAllLivePinData) :
    MixedShapeReturn MixedAllLiveShapeTwo :=
  mixed_all_live_return_of_native_two (mixed_all_live_native_of_pin_data_two hpin)


/-- **The unit exclusion on the all-live shape.**  For the cap log-gradient `d` of the two actual caps
of the mate, with greatest nonzero index `0` (`d_0 = ±1` and `d_q = 0` for `q > 0`), no adjacent
private difference that is lower triangular has a nonzero diagonal entry.  The statement ranges over
the all-live charts and all mates of the same Schur function.  **Not proved.** -/
def MixedAllLiveUnitExcludedTwo : Prop :=
  ∀ {H : Diagram} {χ : Chart} {N : ℕ}
    (_hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (_hW : χ.ω.W.Nonempty) (_hc : χ.ω.case = .c) (_hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (_hph : χ.ω.IsPhases s t)
    (_hF : IsConnectedSkew (χ.ω.compose χ.D)) (_hNF : span (χ.ω.compose χ.D) = N + 1)
    (hH : IsConnectedSkew H) (_hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1)
    (_hAL : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D (j : ℤ) = true)
    (_hM2 : span χ.D = 2)
    (hd₀ : HasPhysicalSquareCutBefore H (χ.ω.width + 1))
    (hd₁ : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1)),
    MixedUnitExcluded χ.ω χ.D H hH hNH
      (fun q => capLogGradient (OneTailActualCap.ofCut H χ.ω.width hd₀).physicalBoard
        (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).physicalBoard q)


/-- **The exclusion clause of the all-live band decomposition, from the unit exclusion.**  For the
data `Z, Z', A, A', U, X` of the band decomposition of the all-live mate, the change of the first row
of `Z - Z'` is excluded at its greatest nonzero index. -/
theorem mixed_all_live_exclusion_two (hunit : MixedAllLiveUnitExcludedTwo)
    {H : Diagram} {χ : Chart} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1)
    (hAL : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D (j : ℤ) = true)
    (hMtwo : span χ.D = 2)
    {Z Z' A U : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField}
    {X : ℕ → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField}
    (hU : ∀ a b : Fin (χ.ω.width + 1), a ≠ 0 → U a b = 0)
    (hA : ∀ a b : Fin (χ.ω.width + 1), a ≠ 0 → A a b = 0)
    (h0f : oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 0 = Z - A)
    (hj : ∀ k, 0 < k → k < span χ.D →
      oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width k =
          Z - (1 : CohField) • U + X k ∧
        oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width k =
          Z' - (1 : CohField) • U - X k)
    (hX : ∀ j, j ≤ span χ.D → ∀ x y : Fin (χ.ω.width + 1), x ≤ y → X j x y = 0) :
    BalancedGradientExcluded χ.ω χ.D H hH hNH (fun q : Fin (χ.ω.width + 1) => (Z - Z') 0 q) := by
  classical
  obtain ⟨hM, hw0, hwp, hFspan, hHspan, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hFspan
  have hd₀ : HasPhysicalSquareCutBefore H (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cH.2 0 (by omega)
  have hd₁ : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cHr.2 0 (by omega)
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hFTop := cells_top_of_span hF hNF
  obtain ⟨hstat, -, hupper⟩ :=
    mixedAllLiveBands_of_data_two hχ hW hc hI hph hF hNF hH hs hNH hAL hMtwo hU hA h0f hj hX
  have hlinkQ : ∀ q : Fin (χ.ω.width + 1), (Z - Z') 0 q =
      capLogGradient (OneTailActualCap.ofCut H χ.ω.width hd₀).physicalBoard
        (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).physicalBoard q := by
    intro q
    have h := mixed_all_live_gradient_link hχ hW hc hI hph hF hNF hFTop hH hs hNH hAL (by omega)
      hstat hupper hd₀ hd₁ q
    rw [← h, (hj 1 one_pos (by omega)).1, (hj 1 one_pos (by omega)).2]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, one_smul]
    rw [hX 1 (by omega) 0 q (Fin.zero_le _)]
    ring
  have hfit : ∀ k, 0 < k → k < span χ.D →
      k * χ.ω.period.toNat + (χ.ω.width + 1) ≤ N + 1 := by
    intro k hk hkM
    have := Nat.mul_le_mul_right χ.ω.period.toNat (show k + 1 ≤ span χ.D by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  have hcut : ∀ k, 0 < k → k < span χ.D →
      HasPhysicalSquareCutBefore (oneTailOriginalRead H hH hNH false).diagram
          (k * χ.ω.period.toNat + χ.ω.width + 1) ∧
        HasPhysicalSquareCutBefore (oneTailOriginalRead H hH hNH true).diagram
          (k * χ.ω.period.toNat + χ.ω.width + 1) := fun k hk hkM => ⟨cH.2 k hkM, cHr.2 k hkM⟩
  have hd : (fun q : Fin (χ.ω.width + 1) => (Z - Z') 0 q) =
      fun q => capLogGradient (OneTailActualCap.ofCut H χ.ω.width hd₀).physicalBoard
        (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).physicalBoard q := funext hlinkQ
  rw [hd]
  exact mixed_cap_gradient_excluded hH hNH hd₀ hd₁ hF hs hω.width_lt_period
    (fun B hB _ _ _ => by
      have hcon := connection_stride_of_bands (p := χ.ω.period.toNat) (w := χ.ω.width)
        (M := span χ.D) (oneTailOriginalRead H hH hNH false) (oneTailOriginalRead H hH hNH true)
        Z Z' U X (fun _ => (1 : CohField)) hfit hcut hj hX 1 one_pos (by omega) B
      rw [hcon]
      simp only [Nat.lt_succ_of_le hB, hB, dite_true]
      exact hlinkQ ⟨B, Nat.lt_succ_of_le hB⟩)
    (balanced_grid_data_of_mixed_chart hχ hW hc hI hph hH hs hNF hNH)
    (balanced_changing_prime_birth_of_cap hH hNH hd₀ hd₁ hω hχ.1.1)
    (hunit hχ hW hc hI hph hF hNF hH hs hNH hAL hMtwo hd₀ hd₁)


/-- **The balanced branch of the private stationarity on the all-live shape, from the band
decomposition.** -/
theorem mixedAllLiveBalanced_of_decomposition_two (hD : MixedAllLiveDecompositionTwo)
    (hunit : MixedAllLiveUnitExcludedTwo) :
    MixedShapeBalanced MixedAllLiveShapeTwo := by
  classical
  intro F H χ hχ hH hs hI hmix hshape turn s t X Y live _ _
  obtain ⟨hc, hMtwo, hAL⟩ := hshape
  have hωn : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hmix.1⟩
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
  obtain ⟨s₀, t₀, hph⟩ := hωn.exists_phases
  have hp : 2 ≤ χ.ω.period := by
    have hpCast := hχ.1.2.2.2.period_toNat_cast
    rw [← hpCast]
    exact_mod_cast hχ.1.two_le_period
  obtain ⟨hM, hw0, hwp, hFspan, hHspan, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ₀ hmix.1 hI hH hEq₀
  have hd₀ : HasPhysicalSquareCutBefore H (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cH.2 0 (by omega)
  have hd₁ : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cHr.2 0 (by omega)
  obtain ⟨Z, Z', A, A', U, X', hU, hA, hA', h0f, h0t, hband, hup⟩ :=
    hD hχ₀ hmix.1 hc hI hph hF₀ hNF hH hEq₀ hNH hAL hMtwo
  have hExcl := mixed_all_live_exclusion_two hunit hχ₀ hmix.1 hc hI hph hF₀ hNF hH hEq₀ hNH hAL hMtwo
    hU hA h0f hband hup
  have hord := ordinary_private_stationary_of_marked_bands_gradient hωn hp hph hχ.1.1 hI hM hH
    hEq₀ hNF hNH Z Z' U X' (fun _ => (1 : CohField))
    (fun q : Fin (χ.ω.width + 1) => (Z - Z') 0 q) (fun q => rfl) hband hup hExcl
  exact mixed_private_stationary_of_ordinary hH hHspan hwp hord turn


/-- **The chart exit of the all-live shape from the band decomposition.** -/
theorem mixedAllLiveExit_of_decomposition_two (hD : MixedAllLiveDecompositionTwo)
    (hunit : MixedAllLiveUnitExcludedTwo)
    {F H : Diagram} {χ : Chart} (hχ : χ.IsSourceMinimal F) (hH : IsConnectedSkew H)
    (hs : cellSchur F = cellSchur H) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    (hmix : RibbonMixedCase χ) (hP : MixedAllLiveShapeTwo χ) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H :=
  ribbon_mixed_exit_of_shape (mixed_all_live_return_two (mixedAllLiveBands_of_decomposition_two hD))
    (mixedAllLiveBalanced_of_decomposition_two hD hunit) hχ hH hs hI hmix hP

end SkewRestorationBash
