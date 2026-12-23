/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TwoTailAllEastSourceTensor
import SkewRestorationBash.Exit.TwoTailAllEastSourceWords
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpSourceZeroCenters
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpSourceCorners
import SkewRestorationBash.Exit.BothLiveSource
import SkewRestorationBash.Exit.BothLiveSecondPole

/-!
# The source at a pin that is zero in both readings

At a pin where the forward and the turned source reading both carry the zero band, each reading
carries an occupied tensor at the root of the spanning zero head \(Z\).  The cap gauge is the
first factor through degree `w`, and the products of the two series are the same through degree
`w`.  The two cleared residues of the source are then \(-\mathrm{tensor}(1, S_0)\) for one common
series `S_0` with the coefficients of the product of the coframes of \(Z\) and its half-turn.

The paper (`rs:spanning-zero`): "The whole normalized residue of either actual connected head
\(V\) in its own cap gauge is \(-uv\) [...] Thus the two source residues add to
\(-2e_0e_w^{\mathsf t}M_{R_ZL_Z}\)."

Sorry-free.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- **The source at a pin that is zero in both readings.**  Each reading carries an occupied
tensor at the root of the spanning zero head, and the two cleared residues are the same
\(-\mathrm{tensor}(1, S_0)\), with \(S_0\) the product of the coframes of the zero head and its
half-turn. -/
theorem tts_allEast_source_data {χ : Chart} {N : ℕ} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hph : χ.ω.IsPhases s t)
    (hTT : TwoTailSectorSp χ.ω s t)
    (hNF : span (χ.ω.compose χ.D) = N + 1)
    (α : markedCapLowerField χ.ω.width)
    (hα : noTailTopEval χ.ω.width (X - C α) =
      noTailPanelMonic (cellProfile (spZ χ.ω s t hTT.2.2)).2)
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hlf : ordinarySourceLiveBit χ.D j = false)
    (hlt : ordinarySourceLiveBit (rotate χ.D) j = false) :
    ∃ (S₀ : PowerSeries (markedCapLowerField χ.ω.width))
      (F₀ F₁ : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) PhysicalCoframeField),
      PowerSeries.constantCoeff S₀ = 1 ∧
      (∀ i ≤ χ.ω.width, algebraMap (markedCapLowerField χ.ω.width) PhysicalCoframeField
          (PowerSeries.coeff i S₀) =
        (cellPhysicalCoframe (spZ χ.ω s t hTT.2.2) *
          cellPhysicalCoframe (rotate (spZ χ.ω s t hTT.2.2))).coeff i) ∧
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
  let f := oneTailOriginalRead (χ.ω.compose χ.D) hF hNF
  -- the corners of the two readings
  have hcorF : oneTailBand (f false) χ.ω.period.toNat χ.ω.width j 0 (Fin.last χ.ω.width) =
      -(noTailTopEval χ.ω.width (X - C α))⁻¹ := by
    have h0 := (tts_source_corner_values hχ hW hHH hI hph hTT hF hNF hN hj hjM).1
    rw [h0, hlf]
    simp only [Bool.false_eq_true, ite_false, hα]
  have hcorT : oneTailBand (f true) χ.ω.period.toNat χ.ω.width j 0 (Fin.last χ.ω.width) =
      -(noTailTopEval χ.ω.width (X - C α))⁻¹ := by
    have h0 := (tts_source_corner_values hχ hW hHH hI hph hTT hF hNF hN hj hjM).2
    rw [h0, hlt]
    simp only [Bool.false_eq_true, ite_false, hα]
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
  obtain ⟨hZc, hZs, hZr, hZcol⟩ := spZ_spec χ.ω s t hTT.2.2
  have hZrc : IsConnectedSkew (rotate (spZ χ.ω s t hTT.2.2)) := isConnectedSkew_rotate hZc
  have hZw : span (spZ χ.ω s t hTT.2.2) = χ.ω.width := hZs
  have hZrw : span (rotate (spZ χ.ω s t hTT.2.2)) = χ.ω.width := span_rotate.trans hZw
  have hwordsF := tts_source_zero_pin_words hχ hW hHH hI hph hTT hj hjM hlf
  have hwordsT := tts_source_turned_zero_pin_words hχ hW hHH hI hph hTT hj hjM hlt hspan
  obtain ⟨hcenF, hcenT, -⟩ := tts_source_zero_centers hχ hW hHH hI hph hTT hNF hc₀ hc₁ α hα
  have hgF := sourceHgCoreCentered (ω := χ.ω) (H := χ.ω.compose χ.D)
    (W := spZ χ.ω s t hTT.2.2) hw hpw hF hNF hN cF hc₀ α hj hjM Pf hPf hcorF rf lf hrowf hclf
    hZc hZw hwordsF hcenF
  have hgT := sourceHgCoreCentered (ω := χ.ω) (H := rotate (χ.ω.compose χ.D))
    (W := rotate (spZ χ.ω s t hTT.2.2)) hw hpw (isConnectedSkew_rotate hF)
    (span_rotate.trans hNF) hN cFr hc₁ α hj hjM Pt hPt hcorT rt lt hrowt hclt hZrc hZrw
    hwordsT hcenT
  have hSF := sourceS0Core (ω := χ.ω) (H := χ.ω.compose χ.D) (W := spZ χ.ω s t hTT.2.2) hw hpw
    hF hNF hN cF hc₀ α hj hjM Pf hPf hcorF rf lf hrowf hclf hZc hZw hwordsF
  have hST := sourceS0Core (ω := χ.ω) (H := rotate (χ.ω.compose χ.D))
    (W := rotate (spZ χ.ω s t hTT.2.2)) hw hpw (isConnectedSkew_rotate hF)
    (span_rotate.trans hNF) hN cFr hc₁ α hj hjM Pt hPt hcorT rt lt hrowt hclt hZrc hZrw hwordsT
  have hF₀ := native_live_reference_of_cap_eq (markedCapRawEval χ.ω.width) α Pf _ rf lf (rf * lf)
    hgF rfl hclf
  have hF₁ := native_live_reference_of_cap_eq (markedCapRawEval χ.ω.width) α Pt _ rt lt (rt * lt)
    hgT rfl hclt
  have hST' : ∀ i ≤ χ.ω.width, algebraMap (markedCapLowerField χ.ω.width) PhysicalCoframeField
      (PowerSeries.coeff i (rt * lt)) =
      (cellPhysicalCoframe (spZ χ.ω s t hTT.2.2) *
        cellPhysicalCoframe (rotate (spZ χ.ω s t hTT.2.2))).coeff i := by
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
