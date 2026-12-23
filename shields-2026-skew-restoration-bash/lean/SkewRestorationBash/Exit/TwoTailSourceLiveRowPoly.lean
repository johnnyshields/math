/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SourceLiveRowPoly
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSector
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSourceBits
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailCalibration
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailReferenceProducts
import SkewRestorationBash.Exit.TwoTailSourceLiveWindowCreation
import SkewRestorationBash.Exit.MinorBoardPoly
import SkewRestorationBash.Exit.RibbonLiveWindowBridge

/-!
TODO-COPIED: mechanical TwoTail copy of `Exit/SourceLiveRowPoly.lean` in the nonspanning-zero two-tail sector
(phases `(s,t)` with `s < w`, `0 < t`, bundled as `TwoTailSector`); declarations are renamed with a
`tt_` prefix.
-/

/-!
# The live source band is its candidate zero board minus a pole row

At any live pin of the forward source the live band is `Z - χ⁻¹ • e₀ ⊗ e∘ρ`, where `Z` is the
normalized inverse of the minor of the live board, a polynomial matrix in the top raw, `χ` the Schur
root, and `ρ` a polynomial row with `e(ρ_w) = 1`.  No zero pin is used.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction SkewRibbonPeriod
open SkewCoframeRigidity.Coframe (CohField)

theorem tt_source_live_row_poly {χ : Chart} {N : ℕ} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hph : χ.ω.IsPhases s t) (hTT : TwoTailSector χ.ω s t)
    (hshort : s < χ.ω.widthZ)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    {k₁ : ℕ} (hk₁ : 0 < k₁) (hk₁M : k₁ < span χ.D)
    (hlive : ordinarySourceLiveBit χ.D k₁ = true)
    (α : markedCapLowerField χ.ω.width)
    (hα : noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile χ.ω.W).2) :
    ∃ (Z : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField)
      (Zp : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) (markedCapLowerField χ.ω.width)[X])
      (ρ : Fin (χ.ω.width + 1) → (markedCapLowerField χ.ω.width)[X]),
      Z = Zp.map (noTailTopEval χ.ω.width) ∧ noTailTopEval χ.ω.width (ρ (Fin.last χ.ω.width)) = 1 ∧
      oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false) χ.ω.period.toNat
          χ.ω.width k₁ =
        Z - (noTailTopEval χ.ω.width (X - C α))⁻¹ •
          Matrix.vecMulVec (Pi.single (0 : Fin (χ.ω.width + 1)) (1 : CohField))
            (fun i => noTailTopEval χ.ω.width (ρ i)) := by
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hgrid := ordinary_one_tail_original_grid hχ hW hI (H := χ.ω.compose χ.D) hF rfl
  dsimp only at hgrid
  obtain ⟨hM, hw0, hpw, hSF, -, cF, -, -⟩ := hgrid
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := by omega
  have hcap : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1) := by
    have hM0 : 0 < span χ.D := by omega
    simpa only [Nat.zero_mul, Nat.zero_add] using cF.2 0 hM0
  have hinj : Function.Injective (noTailTopEval χ.ω.width) :=
    positiveRawEmbedding.injective.comp (marked_cap_raw_eval_injective hw0)
  have hlt : χ.ω.width < N + 1 := by
    have := Nat.mul_pos (show 0 < span χ.D by omega) (show 0 < χ.ω.period.toNat by omega)
    omega
  obtain ⟨-, h₀, S, r, c, V, t, bot, htv, hbv, hne, iAB, iBA, hband, hrel⟩ :=
    tt_source_live_window_creation hχ hW hHH hI hph hTT hshort hF hNF hk₁ hk₁M hlive
  obtain ⟨Zp, hZp⟩ := minor_normalized_poly (ω := χ.ω) (H := χ.ω.compose χ.D) hw0 hlt
    (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false).top h₀ hcap r c V iAB iBA t bot hne hbv
  obtain ⟨hlc, hlne⟩ := source_live_pin_corner hχ hW hHH hI hph hF hNF hN cF hk₁ hk₁M hlive
  obtain ⟨αV, Bp, Tp, hband', hcorner⟩ :=
    liveWindowPoleData hw0 hpw hF hNF hN cF hcap hk₁ hk₁M hlne
  have hαV : αV = α := by
    have h1 : (noTailTopEval χ.ω.width (X - C αV))⁻¹ = (noTailTopEval χ.ω.width (X - C α))⁻¹ := by
      rw [hα]
      have := hcorner.symm.trans hlc
      exact neg_inj.mp this
    have h2 := hinj (inv_injective h1)
    have h3 : (C αV : (markedCapLowerField χ.ω.width)[X]) = C α := by
      have := congrArg (fun p => X - p) h2
      simpa using this
    exact C_injective h3
  subst hαV
  set χe := noTailTopEval χ.ω.width (X - C αV) with hχe
  have hχne : χe ≠ 0 := by
    rw [hχe]
    exact (map_ne_zero_iff _ hinj).mpr (Polynomial.X_sub_C_ne_zero αV)
  have hχe' : χe = noTailTopEval χ.ω.width X - noTailTopEval χ.ω.width (C αV) := by
    rw [hχe]; exact map_sub _ _ _
  set y : Fin (χ.ω.width + 1) → CohField := (1 : CohField) • Matrix.vecMul
    (fun b => ∑ i, if r i = b then V bot i else 0)
    (Shields.toeplitzLower (fun n => wholeCreationCoefficients (cellProfile (χ.ω.compose χ.D)).2
      (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false).top n) (χ.ω.width + 1)) with hy
  set Zm := normalizedInverse (toeplitzGaugeUnit (χ.ω.width + 1) h₀)
    (embeddedNegativeInverse (rowsWithout r t) (colsWithout c bot) (minorInverse V t bot)) with hZm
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
  have hyall : ∀ k : Fin (χ.ω.width + 1), y k = χe⁻¹ * noTailTopEval χ.ω.width
      ((X - C αV) * (Zp 0 k - Bp 0 k) - Tp 0 k) := by
    intro k
    have h0k := congrFun (congrFun hrel 0) k
    simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, Pi.single_eq_same, one_mul] at h0k
    rw [hZ0 k, hband'] at h0k
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] at h0k
    have h : y k = noTailTopEval χ.ω.width (Zp 0 k) - noTailTopEval χ.ω.width (Bp 0 k) -
        χe⁻¹ * noTailTopEval χ.ω.width (Tp 0 k) := by linear_combination h0k.symm
    rw [hrk k, h, mul_sub, ← mul_assoc, inv_mul_cancel₀ hχne, one_mul]
  have hzc : Zm 0 (Fin.last χ.ω.width) = 0 := by
    change normalizedInverse (toeplitzGaugeUnit (χ.ω.width + 1) h₀)
      (embeddedNegativeInverse (rowsWithout r t) (colsWithout c bot) (minorInverse V t bot))
      0 (Fin.last χ.ω.width) = 0
    rw [normalizedInverse_corner h₀ χ.ω.width]
    apply embedded_entry_zero
    left
    rintro ⟨k, hk⟩
    have h0 : c k.val = c bot := by
      apply Fin.ext
      have : (c k.val).val = 0 := congrArg Fin.val hk
      rw [this, hbv]
    exact k.property (c.injective h0)
  have hlast : y (Fin.last χ.ω.width) = χe⁻¹ := by
    have h0k := congrFun (congrFun hrel 0) (Fin.last χ.ω.width)
    simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, Pi.single_eq_same, one_mul] at h0k
    rw [hzc, hlc] at h0k
    have hlc' : (-(noTailPanelMonic (cellProfile χ.ω.W).2)⁻¹) = -χe⁻¹ := by rw [← hα]
    rw [hlc'] at h0k
    linear_combination -h0k
  refine ⟨Zm, Zp, fun k => (X - C αV) * (Zp 0 k - Bp 0 k) - Tp 0 k, hZp, ?_, ?_⟩
  · have h3 : noTailTopEval χ.ω.width ((X - C αV) * (Zp 0 (Fin.last χ.ω.width) -
        Bp 0 (Fin.last χ.ω.width)) - Tp 0 (Fin.last χ.ω.width)) =
        χe * y (Fin.last χ.ω.width) := by
      rw [hyall (Fin.last χ.ω.width), ← mul_assoc, mul_inv_cancel₀ hχne, one_mul]
    show noTailTopEval χ.ω.width ((X - C αV) * (Zp 0 (Fin.last χ.ω.width) -
        Bp 0 (Fin.last χ.ω.width)) - Tp 0 (Fin.last χ.ω.width)) = 1
    rw [h3, hlast, mul_inv_cancel₀ hχne]
  · have hb : oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false)
        χ.ω.period.toNat χ.ω.width k₁ = Zm - Matrix.vecMulVec
          (Pi.single (0 : Fin (χ.ω.width + 1)) (1 : CohField)) y := by
      rw [← hrel]; abel
    have hyv : y = χe⁻¹ • (fun i => noTailTopEval χ.ω.width
        ((X - C αV) * (Zp 0 i - Bp 0 i) - Tp 0 i)) := funext fun k => by
      simp only [Pi.smul_apply, smul_eq_mul]
      exact hyall k
    rw [hb, hyv, Matrix.vecMulVec_smul]

end SkewRestorationBash
