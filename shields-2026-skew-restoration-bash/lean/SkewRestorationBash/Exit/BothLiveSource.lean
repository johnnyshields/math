/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.BothLiveSecondPole
import SkewRestorationBash.Exit.RibbonOrdinaryAsymPinLive
import SkewRestorationBash.Exit.RibbonOrdinaryAsymSZero

/-!
# The source at a pin that is live in both readings

At a pin where the forward and the turned source reading are both live, each reading carries an
occupied tensor, the cap gauge is the first factor through degree `w`, and the products of the two
series are the same through degree `w`.  The source's two cleared live identities are then
`-coframeTensor w 1 S₀` for one common series `S₀`.
-/

-- TODO-COPIED: `oneTailCapsOfGrids`, private in `OrdinaryOneTailOriginal.lean`.

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

private noncomputable def blCaps {F : Diagram} {M p w : ℕ} (hM : 0 < M)
    (cF : OrdinaryRibbonGridCuts F M p w)
    (cFr : OrdinaryRibbonGridCuts (rotate F) M p w) :
    ∀ a : Bool, OneTailActualCap (if a then rotate F else F) w
  | false => OneTailActualCap.ofCut F w (by
      simpa only [Nat.zero_mul, Nat.zero_add] using cF.2 0 hM)
  | true => OneTailActualCap.ofCut (rotate F) w (by
      simpa only [Nat.zero_mul, Nat.zero_add] using cFr.2 0 hM)

/-- **The source at a pin live in both readings.** -/
theorem source_both_live_data {χ : Chart} {N : ℕ} {s : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hph : χ.ω.IsPhases s 0)
    (hNF : span (χ.ω.compose χ.D) = N + 1)
    (α : markedCapLowerField χ.ω.width)
    (hα : noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile χ.ω.W).2)
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hlf : ordinarySourceLiveBit χ.D j = true)
    (hlt : ordinarySourceLiveBit (rotate χ.D) j = true) :
    ∃ (S₀ : PowerSeries (markedCapLowerField χ.ω.width))
      (F₀ F₁ : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) PhysicalCoframeField),
      PowerSeries.constantCoeff S₀ = 1 ∧
      (∀ i ≤ χ.ω.width, algebraMap (markedCapLowerField χ.ω.width) PhysicalCoframeField
          (PowerSeries.coeff i S₀) =
        (cellPhysicalCoframe χ.ω.W * cellPhysicalCoframe (rotate χ.ω.W)).coeff i) ∧
      F₀.map positiveRawEmbedding = oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D)
        (isConnectedSkew_of_isSourceMinimal hχ) hNF false) χ.ω.period.toNat χ.ω.width j ∧
      F₁.map positiveRawEmbedding = oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D)
        (isConnectedSkew_of_isSourceMinimal hχ) hNF true) χ.ω.period.toNat χ.ω.width j ∧
      HasClearedLiveMatrix (markedCapRawEval χ.ω.width) α F₀ (-coframeTensor χ.ω.width 1 S₀) ∧
      HasClearedLiveMatrix (markedCapRawEval χ.ω.width) α F₁ (-coframeTensor χ.ω.width 1 S₀) ∧
      oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D)
        (isConnectedSkew_of_isSourceMinimal hχ) hNF false) χ.ω.period.toNat χ.ω.width j 0
        (Fin.last χ.ω.width) = -(noTailTopEval χ.ω.width (X - C α))⁻¹ ∧
      oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D)
        (isConnectedSkew_of_isSourceMinimal hχ) hNF true) χ.ω.period.toNat χ.ω.width j 0
        (Fin.last χ.ω.width) = -(noTailTopEval χ.ω.width (X - C α))⁻¹ := by
  classical
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hp : 2 ≤ χ.ω.period := by
    rw [← hω.1.period_toNat_cast]
    exact_mod_cast hχ.1.two_le_period
  have hD : IsConnectedSkew χ.D := hχ.1.1
  have hF : IsConnectedSkew (χ.ω.compose χ.D) := isConnectedSkew_of_isSourceMinimal hχ
  have hWc : IsConnectedSkew χ.ω.W := hω.nonemptyMark.2.1
  have hWr : IsConnectedSkew (rotate χ.ω.W) := isConnectedSkew_rotate hWc
  have hw : 0 < χ.ω.width := by
    have h : (1 : ℤ) ≤ (χ.ω.width : ℤ) := hω.width_pos
    omega
  have hpw : χ.ω.width < χ.ω.period.toNat := by
    have h := hω.width_lt_period
    change (χ.ω.width : ℤ) < χ.ω.period at h
    rw [← hω.1.period_toNat_cast] at h
    exact_mod_cast h
  obtain ⟨hspan, cF, cFr⟩ := ordinary_ribbon_source_grid_cuts hω.1 hp hD hI
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hspan
  have hMpos : 0 < span χ.D := by omega
  have hJ : j * χ.ω.period.toNat + (χ.ω.width + 1) ≤ N + 1 := by
    have hMul := Nat.mul_le_mul_right χ.ω.period.toNat (show j + 1 ≤ span χ.D by omega)
    rw [Nat.add_mul, one_mul] at hMul
    omega
  have hc₀ : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cF.2 0 hMpos
  have hc₁ : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cFr.2 0 hMpos
  obtain ⟨a, -, h₀, h₁, -, -⟩ := ordinary_one_tail_source_cap_flags hω hHH hp hD hph hNF
    (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hc₀)
    (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hc₁)
  let f := oneTailOriginalRead (χ.ω.compose χ.D) hF hNF
  -- the corners of the two readings
  have hcorF : oneTailBand (f false) χ.ω.period.toNat χ.ω.width j 0 (Fin.last χ.ω.width) =
      -(noTailTopEval χ.ω.width (X - C α))⁻¹ := by
    have h0 := ordinary_one_tail_source_marked_corner hω hHH hp hD hI hph (Or.inr rfl)
      (f false) rfl hj hjM hN cF
    rw [h0, if_pos hlf, hα]
  have hpa : χ.ω.rotate.case = .a := by
    simp [MarkedInner.rotate_case, hHH, AttachCase.rotate]
  have hpr : 2 ≤ χ.ω.rotate.period := by simpa only [MarkedInner.period_rotate] using hp
  have hMr : j < span (rotate χ.D) := by simpa only [span_rotate] using hjM
  have hNr : N + 1 = span (rotate χ.D) * χ.ω.rotate.period.toNat + χ.ω.rotate.width := by
    simpa only [span_rotate, MarkedInner.width_rotate, MarkedInner.period_rotate] using hN
  have hgr : OrdinaryRibbonGridCuts (f true).diagram
      (span (rotate χ.D)) χ.ω.rotate.period.toNat χ.ω.rotate.width := by
    change OrdinaryRibbonGridCuts (rotate (χ.ω.compose χ.D))
      (span (rotate χ.D)) χ.ω.rotate.period.toNat χ.ω.rotate.width
    simpa only [span_rotate, MarkedInner.width_rotate, MarkedInner.period_rotate] using cFr
  have hExt : χ.ω.widthZ - 0 = χ.ω.rotate.widthZ := by
    rw [sub_zero, MarkedInner.widthZ_rotate]
  have hT1 := ordinary_one_tail_source_marked_corner hω.rotate hpa hpr
    (isConnectedSkew_rotate hD) (SkewRibbonPeriod.interior_rotate_eq_empty hI)
    (hω.isPhases_rotate hph) (Or.inl hExt)
    (f true) (MarkedInner.rotate_compose hD.2.1 χ.ω).symm hj hMr hNr hgr
  have hMonic : noTailPanelMonic (cellProfile χ.ω.rotate.W).2 =
      noTailPanelMonic (cellProfile χ.ω.W).2 := by
    have hspan' : (cellProfile χ.ω.rotate.W).2.xi 0 = (cellProfile χ.ω.W).2.xi 0 := by
      rw [← SkewRibbonPeriod.span_eq_xi_zero hω.rotate.nonemptyMark.2.1,
        ← SkewRibbonPeriod.span_eq_xi_zero hWc]
      exact_mod_cast MarkedInner.width_rotate χ.ω
    have hwhole : (cellProfile χ.ω.rotate.W).2.schur = (cellProfile χ.ω.W).2.schur := by
      rw [← cellSchur_of_isConnectedSkew hω.rotate.nonemptyMark.2.1,
        ← cellSchur_of_isConnectedSkew hWc]
      change cellSchur (SkewGluing.rotate (translate χ.ω.v χ.ω.W)) = cellSchur χ.ω.W
      rw [cellSchur_rotate, cellSchur_translate]
    unfold noTailPanelMonic
    rw [SkewRibbonRecognition.Comparison.cornerIdx_eq hspan', hwhole]
  have hcorT : oneTailBand (f true) χ.ω.period.toNat χ.ω.width j 0 (Fin.last χ.ω.width) =
      -(noTailTopEval χ.ω.width (X - C α))⁻¹ := by
    have he := congrArg (fun v : ℕ =>
      oneTailBand (f true) χ.ω.rotate.period.toNat v j 0 (Fin.last v)) (MarkedInner.width_rotate χ.ω)
    have h1 : oneTailBand (f true) χ.ω.rotate.period.toNat χ.ω.rotate.width j 0
        (Fin.last χ.ω.rotate.width) = -(noTailPanelMonic (cellProfile χ.ω.W).2)⁻¹ := by
      rw [hT1, if_pos hlt, hMonic]
    rw [← hα] at h1
    exact he.symm.trans h1
  -- the occupied tensors of the two readings
  have cuts : ∀ τ, OrdinaryRibbonGridCuts (f τ).diagram (span χ.D) χ.ω.period.toNat χ.ω.width := by
    intro τ; cases τ
    · exact cF
    · exact cFr
  let A : ∀ τ, OneTailActualCap (f τ).diagram χ.ω.width := fun τ => by
    cases τ
    · exact OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hc₀
    · exact OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hc₁
  have hcor : ∀ τ, oneTailBand (f τ) χ.ω.period.toNat χ.ω.width j 0 (Fin.last χ.ω.width) =
      -(noTailTopEval χ.ω.width (X - C α))⁻¹ := by
    intro τ; cases τ
    · exact hcorF
    · exact hcorT
  obtain ⟨Pf, rf, lf, hPf, hclf, -, hrowf⟩ := both_live_occupied_tensors f hN hw hpw cuts hj hjM
    hJ A α hcor false
  obtain ⟨Pt, rt, lt, hPt, hclt, -, hrowt⟩ := both_live_occupied_tensors f hN hw hpw cuts hj hjM
    hJ A α hcor true
  have hwordsF := source_live_pin_words hχ hW hHH hI hph hj hjM hlf
  have hwordsT := source_turned_live_pin_words hχ hW hHH hI hph hj hjM hlt hspan
  have hα' : noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile (rotate χ.ω.W)).2 :=
    hα.trans (ordinary_one_tail_monic_of_whole hWc hWr (cellSchur_rotate χ.ω.W).symm)
  have hgF := sourceHgCore (ω := χ.ω) (H := χ.ω.compose χ.D) (W := χ.ω.W) hw hpw hF hNF hN cF hc₀
    α hj hjM Pf hPf hcorF rf lf hrowf hclf hWc rfl hwordsF hα
    (OneTailClosedFlags.ofSpan χ.ω.W hWc rfl) a h₀
  have hgT := sourceHgCore (ω := χ.ω) (H := rotate (χ.ω.compose χ.D)) (W := rotate χ.ω.W) hw hpw
    (isConnectedSkew_rotate hF) (span_rotate.trans hNF) hN cFr hc₁ α hj hjM Pt hPt hcorT rt lt
    hrowt hclt hWr span_rotate hwordsT hα'
    (OneTailClosedFlags.ofSpan (rotate χ.ω.W) hWr span_rotate) (Fin.last _) h₁
  have hSF := sourceS0Core (ω := χ.ω) (H := χ.ω.compose χ.D) (W := χ.ω.W) hw hpw hF hNF hN cF hc₀
    α hj hjM Pf hPf hcorF rf lf hrowf hclf hWc rfl hwordsF
  have hST := sourceS0Core (ω := χ.ω) (H := rotate (χ.ω.compose χ.D)) (W := rotate χ.ω.W) hw hpw
    (isConnectedSkew_rotate hF) (span_rotate.trans hNF) hN cFr hc₁ α hj hjM Pt hPt hcorT rt lt
    hrowt hclt hWr span_rotate hwordsT
  have hF₀ := native_live_reference_of_cap_eq (markedCapRawEval χ.ω.width) α Pf _ rf lf (rf * lf)
    hgF rfl hclf
  have hF₁ := native_live_reference_of_cap_eq (markedCapRawEval χ.ω.width) α Pt _ rt lt (rt * lt)
    hgT rfl hclt
  have hST' : ∀ i ≤ χ.ω.width, algebraMap (markedCapLowerField χ.ω.width) PhysicalCoframeField
      (PowerSeries.coeff i (rt * lt)) =
      (cellPhysicalCoframe χ.ω.W * cellPhysicalCoframe (rotate χ.ω.W)).coeff i := by
    intro i hi
    rw [hST i hi, SkewGluing.rotate_rotate, mul_comm]
  have hten : coframeTensor χ.ω.width 1 (rt * lt) = coframeTensor χ.ω.width 1 (rf * lf) :=
    coframeTensor_one_eq_of_image_eq (RingHom.injective _) _ hST' hSF
  refine ⟨rf * lf, Pf, Pt, ?_, hSF, hPf, hPt, hF₀, ?_, hcorF, hcorT⟩
  · have h0 : PowerSeries.constantCoeff
        (liveCapGaugeResidue α (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hc₀).lowerInverse
          (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hc₀).no_zero :
          PowerSeries (markedCapLowerField χ.ω.width)) = PowerSeries.constantCoeff rf := by
      have := congrArg (fun q => Polynomial.coeff q 0) hgF
      simpa [PowerSeries.coeff_trunc] using this
    rw [map_mul] at hrowf ⊢
    rw [← h0, mul_comm]
    exact hrowf
  · rw [← hten]
    exact hF₁

end SkewRestorationBash
