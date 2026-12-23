/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MateLivePin
import SkewRestorationBash.Exit.SourceLiveRowPoly

/-!
# The live band of the mate in its own frame: corner, root and polynomial row

At a live pin of the mate whose window carries the words of `betaRealize U`, the top corner is
`-(noTailPanelMonic (cellProfile (betaRealize U)).2)⁻¹`, the live band is a polynomial matrix plus a
simple pole at the root `α_V` of that monic, and the candidate zero board is polynomial, so the live
band is `Z - (e(X - Cα_V))⁻¹ • e₀ ⊗ e∘ρ` with `ρ` polynomial and `e(ρ_w) = 1`.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction SkewRibbonPeriod
open SkewCofactorIndependence (BetaDiagram)
open SkewCoframeRigidity.Coframe (CohField rowSet colSet)

open Classical in
theorem mate_live_corner {H Wm : Diagram} {N p w j : ℕ} (hH : IsConnectedSkew H)
    (hNH : span H = N + 1) (hWm : IsConnectedSkew Wm) (hspan : span Wm = w)
    (hj : 0 < j) (hp : 0 < p) (hfit : j * p + (w + 1) ≤ N + 1)
    (hl : HasPhysicalSquareCutBefore H (j * p))
    (hr : HasPhysicalSquareCutBefore H (j * p + (w + 1)))
    (hwords : ∀ k : ℕ, k ≤ w → Xw H ((j * p + k : ℕ) : ℤ) = Xw Wm (k : ℤ) ∧
      Yw H ((j * p + k : ℕ) : ℤ) = Yw Wm (k : ℤ)) :
    oneTailBand (oneTailOriginalRead H hH hNH false) p w j 0 (Fin.last w) =
        -(noTailPanelMonic (cellProfile Wm).2)⁻¹ ∧
      oneTailBand (oneTailOriginalRead H hH hNH false) p w j 0 (Fin.last w) ≠ 0 := by
  have hjp : 0 < j * p := Nat.mul_pos hj hp
  have hd : (oneTailOriginalRead H hH hNH false).diagram = H := by simp [oneTailOriginalRead]
  have hq : oneTailBand (oneTailOriginalRead H hH hNH false) p w j 0 (Fin.last w) =
      (oneTailOriginalRead H hH hNH false).Q (strideWindow hfit 0) (strideWindow hfit (Fin.last _)) := by
    unfold oneTailBand noTailWindow
    rw [dif_pos hfit]
    rfl
  have c₀ : HasPhysicalSquareCutBefore (oneTailOriginalRead H hH hNH false).diagram (j * p) := by
    rw [hd]; exact hl
  have c₁ : HasPhysicalSquareCutBefore (oneTailOriginalRead H hH hNH false).diagram
      (j * p + (w + 1)) := by
    rw [hd]; exact hr
  obtain ⟨hv, hne⟩ := live_window_corner (oneTailOriginalRead H hH hNH false) (by rw [hd]; exact hH)
    hjp hfit c₀ c₁ hWm hspan (by
      intro k hk
      rw [hd]
      exact hwords k hk)
  rw [hq]
  exact ⟨hv, hne⟩

theorem mate_live_row_poly_forward {H : Diagram} {χ : Chart} {N : ℕ} {s₀ : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H) (hp : 2 ≤ χ.ω.period) (hph : χ.ω.IsPhases s₀ 0)
    (hshort : s₀ < χ.ω.widthZ)
    (hNH : span H = N + 1) (hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width)
    (α : markedCapLowerField χ.ω.width)
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hcapσ : ∀ σ : Bool, HasPhysicalSquareCutBefore (if σ then rotate H else H) (χ.ω.width + 1))
    (A : OneTailActualCap (χ.ω.compose χ.D) χ.ω.width) (B : OneTailActualCap (rotate (χ.ω.compose χ.D)) χ.ω.width)
    (hα' : noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile (rotate χ.ω.W)).2)
    (hlivef : oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width j 0
      (Fin.last χ.ω.width) ≠ 0)
    (Qf Qt : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) PhysicalCoframeField)
    (hQf : Qf.map positiveRawEmbedding =
      oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width j)
    (Vf : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) (markedCapLowerField χ.ω.width))
    (hVf : Vf ≠ 0)
    (hclf : HasClearedLiveMatrix (markedCapRawEval χ.ω.width) α Qf Vf)
    (hZ : HasClearedLiveMatrix (markedCapRawEval χ.ω.width) α Qt 0)
    (hα : noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile χ.ω.W).2)
    (S₀ : PowerSeries (markedCapLowerField χ.ω.width)) (hS : PowerSeries.constantCoeff S₀ = 1)
    (hS0 : ∀ i ≤ χ.ω.width, algebraMap (markedCapLowerField χ.ω.width) PhysicalCoframeField
      (PowerSeries.coeff i S₀) =
        (cellPhysicalCoframe χ.ω.W * cellPhysicalCoframe (rotate χ.ω.W)).coeff i)
    (hF : HasClearedLiveMatrix (markedCapRawEval χ.ω.width) α (Qf + Qt)
      (-coframeTensor χ.ω.width 1 S₀)) :
    ∃ (m : ℕ) (U : BetaDiagram (m + 1)) (hU : U.Connected),
      SkewCoframeRigidity.Coframe.span U = χ.ω.width ∧
      ∃ (αV : markedCapLowerField χ.ω.width)
        (Z : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField)
        (Zp : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1))
          (markedCapLowerField χ.ω.width)[X])
        (ρ : Fin (χ.ω.width + 1) → (markedCapLowerField χ.ω.width)[X]),
        noTailTopEval χ.ω.width (X - C αV) =
          noTailPanelMonic (cellProfile (betaRealize U hU)).2 ∧
        Z = Zp.map (noTailTopEval χ.ω.width) ∧
        noTailTopEval χ.ω.width (ρ (Fin.last χ.ω.width)) = 1 ∧
        oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width j =
          Z - (noTailTopEval χ.ω.width (X - C αV))⁻¹ •
            Matrix.vecMulVec (Pi.single (0 : Fin (χ.ω.width + 1)) (1 : CohField))
              (fun i => noTailTopEval χ.ω.width (ρ i)) := by
  obtain ⟨hMn, hw0, hpw, hFspan, hHspan, sf, sfr, sh, shr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  obtain ⟨m, a, U, hU, hUs, hwords, hfit, hg, S, r, c, V, t, bot, hat, hbv, hne, iAB, iBA, hQ,
    hrel⟩ :=
    mate_live_pin_forward hχ hW hHH hI hH hs hp hph hshort hNH hN α hj hjM hcapσ
      A B hα' hlivef Qf Qt hQf Vf hVf hclf hZ hα S₀ hS hS0 hF
  have hcap0 : HasPhysicalSquareCutBefore H (χ.ω.width + 1) := hcapσ false
  have hp0 : 0 < χ.ω.period.toNat := by omega
  have hl : HasPhysicalSquareCutBefore H (j * χ.ω.period.toNat) := sh.1 j hj hjM.le
  have hr : HasPhysicalSquareCutBefore H (j * χ.ω.period.toNat + (χ.ω.width + 1)) := by
    have := sh.2 j hjM
    rwa [← Nat.add_assoc]
  have hWc := betaRealize_connected U hU
  have hspanW : span (betaRealize U hU) = χ.ω.width := by rw [betaRealize_span, hUs]
  obtain ⟨hlc, hlne⟩ := mate_live_corner hH hNH hWc hspanW hj hp0 hfit hl hr hwords
  have hinj : Function.Injective (noTailTopEval χ.ω.width) :=
    positiveRawEmbedding.injective.comp (marked_cap_raw_eval_injective hw0)
  have hlt : χ.ω.width < N + 1 := by omega
  obtain ⟨αV, Bp, Tp, hband', hcorner⟩ :=
    liveWindowPoleData hw0 hpw hH hNH hN sh hcap0 hj hjM hlne
  have hmonic : noTailTopEval χ.ω.width (X - C αV) =
      noTailPanelMonic (cellProfile (betaRealize U hU)).2 := by
    have h := hcorner.symm.trans hlc
    exact inv_injective (neg_inj.mp h)
  have hTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (SkewRibbonPeriod.span_eq_xi_zero hH).symm.trans (by exact_mod_cast hNH)
  obtain ⟨Zp, hZp⟩ := minor_normalized_poly (ω := χ.ω) (H := H) hw0 hlt hTop hg hcap0 r c V iAB
    iBA t bot hne hbv
  have hbandQ : oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width j =
      (emptyRibbonPhysicalQ H hTop).submatrix (strideWindow hfit) (strideWindow hfit) :=
    dite_eq_left hfit
  set χe := noTailTopEval χ.ω.width (X - C αV) with hχe
  have hχne : χe ≠ 0 := by
    rw [hχe]
    exact (map_ne_zero_iff _ hinj).mpr (Polynomial.X_sub_C_ne_zero αV)
  have hχe' : χe = noTailTopEval χ.ω.width X - noTailTopEval χ.ω.width (C αV) := by
    rw [hχe]; exact map_sub _ _ _
  set Zm := normalizedInverse (toeplitzGaugeUnit (χ.ω.width + 1) hg)
    (embeddedNegativeInverse (rowsWithout r t) (colsWithout c bot) (minorInverse V t bot))
    with hZm
  set y : Fin (χ.ω.width + 1) → CohField := (1 : CohField) • Matrix.vecMul
    (fun b => ∑ i, if r i = b then V bot i else 0)
    (Shields.toeplitzLower (fun n => wholeCreationCoefficients (cellProfile H).2 hTop n)
      (χ.ω.width + 1)) with hy
  have hZ0 : ∀ k, Zm 0 k = noTailTopEval χ.ω.width (Zp 0 k) := by
    intro k
    have := congrFun (congrFun hZp 0) k
    exact this
  have hrk : ∀ k : Fin (χ.ω.width + 1), noTailTopEval χ.ω.width
      ((X - C αV) * (Zp 0 k - Bp 0 k) - Tp 0 k) =
      χe * (noTailTopEval χ.ω.width (Zp 0 k) - noTailTopEval χ.ω.width (Bp 0 k)) -
        noTailTopEval χ.ω.width (Tp 0 k) := by
    intro k
    simp only [map_sub, map_mul]
    rw [hχe']
  have hbandk : ∀ k, oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat
      χ.ω.width j 0 k = noTailTopEval χ.ω.width (Bp 0 k) +
        χe⁻¹ * noTailTopEval χ.ω.width (Tp 0 k) := by
    intro k
    have := congrFun (congrFun hband' 0) k
    simpa [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply] using this
  have hrel' : ∀ k, Zm 0 k - oneTailBand (oneTailOriginalRead H hH hNH false)
      χ.ω.period.toNat χ.ω.width j 0 k = y k := by
    intro k
    have h0k := congrFun (congrFun hrel 0) k
    simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, Pi.single_eq_same, one_mul] at h0k
    rw [hbandQ]
    exact h0k
  have hyall : ∀ k : Fin (χ.ω.width + 1), y k = χe⁻¹ * noTailTopEval χ.ω.width
      ((X - C αV) * (Zp 0 k - Bp 0 k) - Tp 0 k) := by
    intro k
    have h0k := hrel' k
    rw [hZ0 k, hbandk k] at h0k
    have h : y k = noTailTopEval χ.ω.width (Zp 0 k) - noTailTopEval χ.ω.width (Bp 0 k) -
        χe⁻¹ * noTailTopEval χ.ω.width (Tp 0 k) := by linear_combination -h0k
    rw [hrk k, h, mul_sub, ← mul_assoc, inv_mul_cancel₀ hχne, one_mul]
  have hzc : Zm 0 (Fin.last χ.ω.width) = 0 := by
    change normalizedInverse (toeplitzGaugeUnit (χ.ω.width + 1) hg)
      (embeddedNegativeInverse (rowsWithout r t) (colsWithout c bot) (minorInverse V t bot))
      0 (Fin.last χ.ω.width) = 0
    rw [normalizedInverse_corner hg χ.ω.width]
    apply embedded_entry_zero
    left
    rintro ⟨k, hk⟩
    have h0 : c k.val = c bot := by
      apply Fin.ext
      have : (c k.val).val = 0 := congrArg Fin.val hk
      rw [this, hbv]
    exact k.property (c.injective h0)
  have hlast : y (Fin.last χ.ω.width) = χe⁻¹ := by
    have h0k := hrel' (Fin.last χ.ω.width)
    rw [hzc, hlc] at h0k
    have hlc' : (-(noTailPanelMonic (cellProfile (betaRealize U hU)).2)⁻¹) = -χe⁻¹ := by
      rw [← hmonic]
    rw [hlc'] at h0k
    linear_combination -h0k
  refine ⟨m, U, hU, hUs, αV, Zm, Zp, fun k => (X - C αV) * (Zp 0 k - Bp 0 k) - Tp 0 k, hmonic,
    hZp, ?_, ?_⟩
  · have h3 : noTailTopEval χ.ω.width ((X - C αV) * (Zp 0 (Fin.last χ.ω.width) -
        Bp 0 (Fin.last χ.ω.width)) - Tp 0 (Fin.last χ.ω.width)) =
        χe * y (Fin.last χ.ω.width) := by
      rw [hyall (Fin.last χ.ω.width), ← mul_assoc, mul_inv_cancel₀ hχne, one_mul]
    change noTailTopEval χ.ω.width ((X - C αV) * (Zp 0 (Fin.last χ.ω.width) -
        Bp 0 (Fin.last χ.ω.width)) - Tp 0 (Fin.last χ.ω.width)) = 1
    rw [h3, hlast, mul_inv_cancel₀ hχne]
  · have hb : oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width j =
        Zm - Matrix.vecMulVec (Pi.single (0 : Fin (χ.ω.width + 1)) (1 : CohField)) y := by
      rw [hbandQ, ← hrel]
      rw [hbandQ] at *
      abel
    have hyv : y = χe⁻¹ • (fun i => noTailTopEval χ.ω.width
        ((X - C αV) * (Zp 0 i - Bp 0 i) - Tp 0 i)) := funext fun k => by
      simp only [Pi.smul_apply, smul_eq_mul]
      exact hyall k
    rw [hb, hyv, Matrix.vecMulVec_smul]

end SkewRestorationBash
