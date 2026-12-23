/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpSourceCorners
import SkewRestorationBash.Exit.RibbonOrdinaryAsymReflect
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpZPole

/-!
# The live-minus-zero gaps of the two source readings are equal

The live band of each reading of the source has the pole of the mark as its corner and the zero band
the pole of the spanning zero board, so the two live-minus-zero gaps have the same corner.  Each gap
is a multiple of one common tensor, whose corner is one, so the two multiples and the two gaps agree.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- The corner of the coframe tensor of the unit series and a normalized series is one. -/
theorem tts_cohTensor_corner (w : ℕ) (B : PowerSeries CohField)
    (hB : PowerSeries.constantCoeff B = 1) :
    coframeTensor w 1 B 0 (Fin.last w) = 1 := by
  simp [coframeTensor, Matrix.vecMulVec_apply, coframeColumn, coframeRow,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, hB]

/-- **The two source gaps are equal.** -/
theorem tts_source_gaps_equal {χ : Chart} {s t : ℤ} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hph : χ.ω.IsPhases s t)
    (hTT : TwoTailSectorSp χ.ω s t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width)
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hAs : ordinarySourceLiveBit χ.D j ≠ ordinarySourceLiveBit (rotate χ.D) j)
    (F₁ Z₁ F₂ Z₂ : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField)
    (hsrc : ∀ k, 0 < k → k < span χ.D →
      oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false) χ.ω.period.toNat
          χ.ω.width k = (if ordinarySourceLiveBit χ.D k then F₁ else Z₁) ∧
      oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true) χ.ω.period.toNat
          χ.ω.width k = (if ordinarySourceLiveBit (rotate χ.D) k then F₂ else Z₂))
    (B : PowerSeries CohField) (hB : PowerSeries.constantCoeff B = 1) (c₁ c₂ : CohField)
    (hgap₁ : F₁ - Z₁ = c₁ • coframeTensor χ.ω.width 1 B)
    (hgap₂ : F₂ - Z₂ = c₂ • coframeTensor χ.ω.width 1 B) :
    F₁ - Z₁ = F₂ - Z₂ := by
  have hD : IsConnectedSkew χ.D := hχ.1.1
  have hrfl : ∀ k, 0 < k → k < span χ.D → ordinarySourceLiveBit (rotate χ.D) k =
      ordinarySourceLiveBit χ.D ((span χ.D - k : ℕ) : ℤ) := by
    intro k hk hkM
    rw [ordinary_source_live_bit_reflect hD hI hk hkM, Nat.cast_sub hkM.le]
  have hj' : 0 < span χ.D - j := by omega
  have hj'M : span χ.D - j < span χ.D := by omega
  have hsub : span χ.D - (span χ.D - j) = j := by omega
  have hu := hrfl j hj hjM
  have hv := hrfl (span χ.D - j) hj' hj'M
  rw [hsub] at hv
  have hs1 := hsrc j hj hjM
  have hs2 := hsrc (span χ.D - j) hj' hj'M
  have hc1 := tts_source_corner_values hχ hW hHH hI hph hTT hF hNF hN hj hjM
  have hc2 := tts_source_corner_values hχ hW hHH hI hph hTT hF hNF hN hj' hj'M
  rw [hv] at hs2 hc2
  have hT := tts_cohTensor_corner χ.ω.width B hB
  have e1 : ∀ (c : CohField) (A : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField),
      A = c • coframeTensor χ.ω.width 1 B → A 0 (Fin.last χ.ω.width) = c := by
    intro c A hA
    rw [hA]; simp [hT]
  have hc12 : c₁ = c₂ := by
    rw [← e1 c₁ _ hgap₁, ← e1 c₂ _ hgap₂]
    simp only [Matrix.sub_apply]
    cases hb : ordinarySourceLiveBit χ.D j <;> cases hb' : ordinarySourceLiveBit (rotate χ.D) j
    · exact absurd (hb.trans hb'.symm) hAs
    · have hbM : ordinarySourceLiveBit χ.D ((span χ.D - j : ℕ) : ℤ) = true := hu.symm.trans hb'
      have a1 : Z₁ 0 (Fin.last χ.ω.width) =
          -(noTailPanelMonic (cellProfile (spZ χ.ω s t hTT.2.2)).2)⁻¹ := by
        have h := hc1.1; rw [hs1.1, hb] at h; simpa using h
      have a2 : F₁ 0 (Fin.last χ.ω.width) = -(noTailPanelMonic (cellProfile χ.ω.W).2)⁻¹ := by
        have h := hc2.1; rw [hs2.1, hbM] at h; simpa using h
      have a3 : F₂ 0 (Fin.last χ.ω.width) = -(noTailPanelMonic (cellProfile χ.ω.W).2)⁻¹ := by
        have h := hc1.2; rw [hs1.2, hb'] at h; simpa using h
      have a4 : Z₂ 0 (Fin.last χ.ω.width) =
          -(noTailPanelMonic (cellProfile (spZ χ.ω s t hTT.2.2)).2)⁻¹ := by
        have h := hc2.2; rw [hs2.2, hb] at h; simpa using h
      rw [a1, a2, a3, a4]
    · have hbM : ordinarySourceLiveBit χ.D ((span χ.D - j : ℕ) : ℤ) = false := hu.symm.trans hb'
      have a1 : F₁ 0 (Fin.last χ.ω.width) = -(noTailPanelMonic (cellProfile χ.ω.W).2)⁻¹ := by
        have h := hc1.1; rw [hs1.1, hb] at h; simpa using h
      have a2 : Z₁ 0 (Fin.last χ.ω.width) =
          -(noTailPanelMonic (cellProfile (spZ χ.ω s t hTT.2.2)).2)⁻¹ := by
        have h := hc2.1; rw [hs2.1, hbM] at h; simpa using h
      have a3 : Z₂ 0 (Fin.last χ.ω.width) =
          -(noTailPanelMonic (cellProfile (spZ χ.ω s t hTT.2.2)).2)⁻¹ := by
        have h := hc1.2; rw [hs1.2, hb'] at h; simpa using h
      have a4 : F₂ 0 (Fin.last χ.ω.width) = -(noTailPanelMonic (cellProfile χ.ω.W).2)⁻¹ := by
        have h := hc2.2; rw [hs2.2, hb] at h; simpa using h
      rw [a1, a2, a3, a4]
    · exact absurd (hb.trans hb'.symm) hAs
  rw [hgap₁, hgap₂, hc12]

end SkewRestorationBash
