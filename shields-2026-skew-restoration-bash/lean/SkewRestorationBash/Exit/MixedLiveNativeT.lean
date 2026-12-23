/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedLiveDecomp

/-!
# The native data of the live mate, with the live set read by the carrying reading

`MixedLiveNative` takes the live set of the carrying reading `R` of the mate to be the source bits
at the same pin.  That is the live set of the forward reading only: the half-turn reads the window
of the source at the mirror pin `span D - j`, so for `turn = true` the window of `R` at `j` has the
type of the bit at `span D - j`.  For a source with an asymmetric pair of bits taken as its own mate,
the carrying reading is the half-turn (the forward cap deletes a row), and `MixedLiveNative` has no
witness.  `MixedLiveNativeT` reads the live set through `mixedLiveOfTurn`; on symmetric bits the two
coincide.

`mixed_live_return_bits_T`, `mixed_live_return_of_native_T` and
`mixedLiveSiteChartExit_of_native_decomposition_T` are the corresponding marked return and chart
exit, the latter from `MixedLiveNativeT`, `MixedLiveDecomposition` and `MixedLiveUnitExcluded`.  The
asymmetric branch (`mixed_private_stationary_of_asymmetric_seats`) takes the live set generically,
and `mixedLiveOfTurn_asymmetric` carries an asymmetric pair of source bits to one of that live set.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewGluing.MarkedInner SkewAreaInduction SkewRibbonPeriod
open SkewCoframeRigidity.Coframe (CohField)

/-- **The live set that the reading `turn` sees at a pin.**  The pin `j` of the reading `R` of the
mate is the pin `j` of the source for `turn = false`; for `turn = true` it is the half-turn, whose
window at `j` is the reflection of the window at `span D - j`, so it carries the bit of the mirror
pin. -/
noncomputable def mixedLiveOfTurn (D : Diagram) (turn : Bool) : ℤ → Bool := fun j =>
  if turn then ordinarySourceLiveBit D ((span D : ℤ) - j) else ordinarySourceLiveBit D j

/-- An asymmetric pair of source bits is an asymmetric pair of the live set that the reading sees. -/
theorem mixedLiveOfTurn_asymmetric (D : Diagram) (turn : Bool) {v : ℕ} (hvM : v ≤ span D)
    (hAs : ordinarySourceLiveBit D (v : ℤ) ≠ ordinarySourceLiveBit D ((span D - v : ℕ) : ℤ)) :
    mixedLiveOfTurn D turn (v : ℤ) ≠ mixedLiveOfTurn D turn ((span D - v : ℕ) : ℤ) := by
  have e : (span D : ℤ) - ((span D - v : ℕ) : ℤ) = (v : ℤ) := by
    rw [Nat.cast_sub hvM]; ring
  have e' : (span D : ℤ) - (v : ℤ) = ((span D - v : ℕ) : ℤ) := by
    rw [Nat.cast_sub hvM]
  cases turn
  · simpa [mixedLiveOfTurn] using hAs
  · simp only [mixedLiveOfTurn, ite_true, e, e']
    exact fun h => hAs h.symm

/-- **The literal native data of the live mate, with the live set read by the carrying reading.**  For some reading `R` of the mate, some flags
`(XU, YU)` of a mark and contacts `t' < s'` with `s'` a row and `t'` a non-row of `XU`: the words of
`R` at an interior window are the reflected flags of the mark `(XU, YU)` at a live step and those of
the candidate zero `insert t' (XU.erase s')` at a non-live step, those at the initial window are the
reflected column flags with the actual initial cap, and those of the half-turn in its cap window are
the deleting cap `(Xc.erase t', YU.erase 0)`.  The flags `(XU, YU)` are those of the live component of
the mate itself, which has the Schur function of the mark of the source but need not be the mark
itself (it may be another connected diagram of the same Schur function, for instance the half-turn of
the mark); the statement asserts nothing about their relation to the mark. -/
def MixedLiveNativeT : Prop :=
  ∀ {H : Diagram} {χ : Chart} {N : ℕ}
    (_hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (_hW : χ.ω.W.Nonempty) (_hc : χ.ω.case = .c) (_hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (_hph : χ.ω.IsPhases s t)
    (_hF : IsConnectedSkew (χ.ω.compose χ.D)) (_hNF : span (χ.ω.compose χ.D) = N + 1)
    (_hH : IsConnectedSkew H) (_hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (_hNH : span H = N + 1)
    (_hlive : ∃ j : ℕ, 0 < j ∧ j < span χ.D ∧ ordinarySourceLiveBit χ.D (j : ℤ) = true)
    (_hM3 : 3 ≤ span χ.D),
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
            (x : ℤ) ∈ (if mixedLiveOfTurn χ.D turn (j : ℤ) = true
              then mixedReflectFlags χ.ω.width (XU)
              else mixedReflectFlags χ.ω.width (insert t' ((XU).erase s'))))) ∧
      (∀ x : ℕ, 1 ≤ x → x ≤ χ.ω.width →
        (Xw (mixedCalibratedRead H turn) (x : ℤ) = 1 ↔
            (x : ℤ) ∈ mixedReflectFlags χ.ω.width (YU)) ∧
          (Yw (mixedCalibratedRead H turn) (x : ℤ) = 1 ↔ (x : ℤ) ∈ Cd)) ∧
      (∀ x : ℕ, 1 ≤ x → x ≤ χ.ω.width →
        (Xw (rotate (mixedCalibratedRead H turn)) (x : ℤ) = 1 ↔
            (x : ℤ) ∈ (insert t' ((XU).erase s')).erase t') ∧
          (Yw (rotate (mixedCalibratedRead H turn)) (x : ℤ) = 1 ↔
            (x : ℤ) ∈ (YU).erase 0))

/-- **The marked return on the live shape from the literal native data, with the live set the
source bits.** -/
theorem mixed_live_return_bits_T (hN : MixedLiveNativeT) {F H : Diagram} {χ : Chart}
    (hχ : χ.IsSourceMinimal F) (hH : IsConnectedSkew H) (hs : cellSchur F = cellSchur H)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hmix : RibbonMixedCase χ) (hshape : MixedLiveShape χ) :
    ∃ (turn : Bool) (s t : ℤ) (X Y : Finset ℤ),
      0 ≤ t ∧ t < s ∧ s ≤ (χ.ω.width : ℤ) ∧ MixedMarkedFlagProfile X Y χ.ω.width ∧
      s ∉ Y ∧ t ∈ Y ∧
      MixedDMarkedReturn (mixedCalibratedRead H turn) χ.ω.period.toNat χ.ω.width (span χ.D)
        s t X Y (mixedLiveOfTurn χ.D turn) := by
  classical
  obtain ⟨hc, hM3, hlive⟩ := hshape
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
    hN hχ₀ hmix.1 hc hI hph hF₀ hNF hH hEq₀ hNH hlive hM3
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
    (mixedLiveOfTurn χ.D turn) hRN (Xc := Xc) (Yc := YU) (Cd := Cd) (t' := t') (s' := s')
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
      simp only [hmark]
      exact this.2)
    hinit hcapc
  exact ⟨turn, s'', t'', X', Y', h1, h2, h3, h4, h5, h6, h7⟩


/-- **The marked return on the live shape from the literal native data.** -/
theorem mixed_live_return_of_native_T (hN : MixedLiveNativeT) : MixedLiveReturn := by
  show MixedShapeReturn MixedLiveShape
  intro F H χ hχ hH hs hI hmix hshape
  obtain ⟨turn, s, t, X, Y, h1, h2, h3, h4, h5, h6, h7⟩ :=
    mixed_live_return_bits_T hN hχ hH hs hI hmix hshape
  exact ⟨turn, s, t, X, Y, _, h1, h2, h3, h4, h5, h6, h7⟩

/-- **The live-site chart exit from the literal native data and the band decomposition.** -/
theorem mixedLiveSiteChartExit_of_native_decomposition_T (hN : MixedLiveNativeT)
    (hD : MixedLiveDecomposition) (hunit : MixedLiveUnitExcluded) : MixedLiveSiteChartExit := by
  intro F H χ hχ hH hs hI hmix hP
  obtain ⟨turn, s, t, X, Y, ht, hts, hsw, hMark, hsY, htY, hMarks⟩ :=
    mixed_live_return_bits_T hN hχ hH hs hI hmix hP
  refine ribbon_mixed_chart_of_returns hχ hI hH hs turn ht hts hsw hMark hsY htY hMarks ?_
  by_cases hsym : ∀ v : ℕ, 0 < v → v < span χ.D →
      ordinarySourceLiveBit χ.D (v : ℤ) = ordinarySourceLiveBit χ.D ((span χ.D - v : ℕ) : ℤ)
  · have hord := mixedLive_private_of_decomposition hD hunit hχ hH hs hI hmix hP hsym
    obtain ⟨v, hv⟩ := hχ.2.1
    have hv' : F = translate v (χ.ω.compose χ.D) := hv
    have hχ₀ : χ.IsSourceMinimal (χ.ω.compose χ.D) :=
      isSourceMinimal_of_translate (v := v) (by rwa [← hv'])
    have hEq₀ : cellSchur (χ.ω.compose χ.D) = cellSchur H := by
      have h := hs
      rw [hv', cellSchur_translate] at h
      exact h
    obtain ⟨hM, hw, hwp, hFspan, hHspan, -⟩ := ordinary_one_tail_original_grid hχ₀ hmix.1 hI hH hEq₀
    exact mixed_private_stationary_of_ordinary hH hHspan hwp hord turn
  · push Not at hsym
    obtain ⟨v, hv, hvM, hAs⟩ := hsym
    exact mixed_private_stationary_of_asymmetric_seats hχ hI hmix hH hs turn ht hts hsw hMark
      hsY htY hMarks hv hvM (mixedLiveOfTurn_asymmetric χ.D turn hvM.le hAs)

end SkewRestorationBash
