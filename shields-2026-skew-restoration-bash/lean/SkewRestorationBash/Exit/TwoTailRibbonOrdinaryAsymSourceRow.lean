/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymSourceRow
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSector
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSourceBits
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailCalibration
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailReferenceProducts
import SkewRestorationBash.Exit.TwoTailRibbonOrdinaryAsymSourceDiff
import SkewRestorationBash.Exit.RibbonOrdinaryAsymZeroPoly
import SkewRestorationBash.Exit.RibbonLiveWindowBridge
import SkewRestorationBash.Exit.TwoTailRibbonOrdinaryAsymSourceBits

/-!
TODO-COPIED: mechanical TwoTail copy of `Exit/RibbonOrdinaryAsymSourceRow.lean` in the nonspanning-zero two-tail sector
(phases `(s,t)` with `s < w`, `0 < t`, bundled as `TwoTailSector`); declarations are renamed with a
`tt_` prefix.
-/

/-!
# The source decomposition row is a polynomial row over the pole

The row of the zero-minus-live difference of the source is `(e (X - C α))⁻¹` times the image of a
polynomial row whose last entry is one.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- Forward source: the live band is the zero band minus `χ⁻¹ • vecMulVec e₀ (e ∘ r)` with `r` a
polynomial row. -/
theorem tt_source_row_poly_forward {χ : Chart} {N : ℕ} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hph : χ.ω.IsPhases s t) (hTT : TwoTailSector χ.ω s t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    {k₁ k₀ : ℕ} (hk₁ : 0 < k₁) (hk₁M : k₁ < span χ.D) (hk₀ : 0 < k₀) (hk₀M : k₀ < span χ.D)
    (hlive : ordinarySourceLiveBit χ.D k₁ = true) (hzero : ordinarySourceLiveBit χ.D k₀ = false)
    (α : markedCapLowerField χ.ω.width)
    (hα : noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile χ.ω.W).2) :
    ∃ r : Fin (χ.ω.width + 1) → (markedCapLowerField χ.ω.width)[X],
      (fun i => noTailTopEval χ.ω.width (r i)) (Fin.last χ.ω.width) = 1 ∧
      oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false) χ.ω.period.toNat
          χ.ω.width k₁ =
        oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false) χ.ω.period.toNat
          χ.ω.width k₀ -
        (noTailTopEval χ.ω.width (X - C α))⁻¹ •
          Matrix.vecMulVec (Pi.single (0 : Fin (χ.ω.width + 1)) (1 : CohField))
            (fun i => noTailTopEval χ.ω.width (r i)) := by
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hgrid := ordinary_one_tail_original_grid hχ hW hI (H := χ.ω.compose χ.D) hF rfl
  dsimp only at hgrid
  obtain ⟨hM, hw0, hpw, hSF, -, cF, cFr, -⟩ := hgrid
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := by omega
  have hcap : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1) := by
    have hM0 : 0 < span χ.D := by omega
    simpa only [Nat.zero_mul, Nat.zero_add] using cF.2 0 hM0
  have hinj : Function.Injective (noTailTopEval χ.ω.width) :=
    positiveRawEmbedding.injective.comp (marked_cap_raw_eval_injective hw0)
  obtain ⟨y, hy⟩ := tt_source_band_diff_forward hχ hW hHH hI hph hTT hF hNF hk₁ hk₁M hk₀ hk₀M hlive hzero
  have hzc := tt_source_zero_pin_corner hχ hW hHH hI hph hTT hF hNF hN cF cFr hk₀ hk₀M hzero
  obtain ⟨hlc, hlne⟩ := source_live_pin_corner hχ hW hHH hI hph hF hNF hN cF hk₁ hk₁M hlive
  obtain ⟨Zp, hZp⟩ := band_poly_of_zero_corner hw0 hpw hF hNF hN cF hcap hk₀ hk₀M hzc
  obtain ⟨αV, Bp, Tp, hband, hcorner⟩ := liveWindowPoleData hw0 hpw hF hNF hN cF hcap hk₁ hk₁M hlne
  have hαV : αV = α := by
    have h1 : (noTailTopEval χ.ω.width (X - C αV))⁻¹ = (noTailTopEval χ.ω.width (X - C α))⁻¹ := by
      rw [hα]
      have := hcorner.symm.trans hlc
      exact neg_inj.mp this
    have h2 := hinj (inv_injective h1)
    have h3 : (C αV : (markedCapLowerField χ.ω.width)[X]) = C α := by
      have := congrArg (fun p => X - p) (sub_right_injective h2 |> fun h => h)
      simpa using this
    exact C_injective h3
  subst hαV
  set χe := noTailTopEval χ.ω.width (X - C αV) with hχe
  have hχne : χe ≠ 0 := by
    rw [hχe]
    exact (map_ne_zero_iff _ hinj).mpr (Polynomial.X_sub_C_ne_zero αV)
  have hχe' : χe = noTailTopEval χ.ω.width X - noTailTopEval χ.ω.width (C αV) := by
    rw [hχe]; exact map_sub _ _ _
  have hrk : ∀ k : Fin (χ.ω.width + 1), noTailTopEval χ.ω.width
      ((X - C αV) * (Zp 0 k - Bp 0 k) - Tp 0 k) =
      χe * (noTailTopEval χ.ω.width (Zp 0 k) - noTailTopEval χ.ω.width (Bp 0 k)) -
        noTailTopEval χ.ω.width (Tp 0 k) := by
    intro k
    simp only [map_sub, map_mul]
    rw [hχe']
  have hyall : ∀ k : Fin (χ.ω.width + 1), y k = χe⁻¹ * noTailTopEval χ.ω.width
      ((X - C αV) * (Zp 0 k - Bp 0 k) - Tp 0 k) := by
    intro k
    have h0k := congrFun (congrFun hy 0) k
    simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, Pi.single_eq_same, one_mul] at h0k
    rw [hband, hZp] at h0k
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] at h0k
    have h : y k = noTailTopEval χ.ω.width (Zp 0 k) - noTailTopEval χ.ω.width (Bp 0 k) -
        χe⁻¹ * noTailTopEval χ.ω.width (Tp 0 k) := by linear_combination h0k
    rw [hrk k, h, mul_sub, ← mul_assoc, inv_mul_cancel₀ hχne, one_mul]
  have hlast : y (Fin.last χ.ω.width) = χe⁻¹ := by
    have h0k := congrFun (congrFun hy 0) (Fin.last χ.ω.width)
    simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, Pi.single_eq_same, one_mul] at h0k
    rw [hlc, hzc] at h0k
    have hlc' : (-(noTailPanelMonic (cellProfile χ.ω.W).2)⁻¹) = -χe⁻¹ := by rw [← hα]
    rw [hlc'] at h0k
    linear_combination h0k
  refine ⟨fun k => (X - C αV) * (Zp 0 k - Bp 0 k) - Tp 0 k, ?_, ?_⟩
  · have h3 : noTailTopEval χ.ω.width ((X - C αV) * (Zp 0 (Fin.last χ.ω.width) -
        Bp 0 (Fin.last χ.ω.width)) - Tp 0 (Fin.last χ.ω.width)) =
        χe * y (Fin.last χ.ω.width) := by
      rw [hyall (Fin.last χ.ω.width), ← mul_assoc, mul_inv_cancel₀ hχne, one_mul]
    show noTailTopEval χ.ω.width ((X - C αV) * (Zp 0 (Fin.last χ.ω.width) -
        Bp 0 (Fin.last χ.ω.width)) - Tp 0 (Fin.last χ.ω.width)) = 1
    rw [h3, hlast, mul_inv_cancel₀ hχne]
  · have hv : Matrix.vecMulVec (Pi.single (0 : Fin (χ.ω.width + 1)) (1 : CohField)) y =
        χe⁻¹ • Matrix.vecMulVec (Pi.single (0 : Fin (χ.ω.width + 1)) (1 : CohField))
          (fun i => noTailTopEval χ.ω.width
            ((X - C αV) * (Zp 0 i - Bp 0 i) - Tp 0 i)) := by
      ext i j
      simp only [Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul]
      rw [hyall j]
      ring
    rw [hy, hv]

end SkewRestorationBash
