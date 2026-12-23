/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpSourceGap
import SkewRestorationBash.Exit.TwoTailSpRibbonOrdinaryAsymSourcePinData

/-!
# The bands of the source in each reading

Every interior band of each reading of the source is the live band or the zero band of that
reading, according to the coarse bit, and the two differ by a nonzero multiple of the common row of
the paired cap product, with its own scalar for each reading.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- **The source package.** -/
theorem tts_source_package {χ : Chart} {s t : ℤ} {N : ℕ} {H : Diagram}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hEq : cellSchur (χ.ω.compose χ.D) = cellSchur H) (hph : χ.ω.IsPhases s t)
    (hTT : TwoTailSectorSp χ.ω s t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D))
    (hNF : span (χ.ω.compose χ.D) = N + 1)
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hAs : ordinarySourceLiveBit χ.D j ≠ ordinarySourceLiveBit (rotate χ.D) j)
    (α : markedCapLowerField χ.ω.width)
    (hα : noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile χ.ω.W).2) :
    ∃ (hgF : wholeCreationCoefficients (cellProfile (χ.ω.compose χ.D)).2
        (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false).top 0 = 1)
      (hgR : wholeCreationCoefficients (cellProfile (rotate (χ.ω.compose χ.D))).2
        (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true).top 0 = 1)
      (g h : (PowerSeries CohField)ˣ)
      (F₁ Z₁ F₂ Z₂ : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField),
      capSeriesGauge χ.ω.width g = toeplitzGaugeUnit (χ.ω.width + 1) hgF ∧
      capSeriesGauge χ.ω.width h = toeplitzGaugeUnit (χ.ω.width + 1) hgR ∧
      (∀ i, PowerSeries.coeff i (g : PowerSeries CohField) =
        wholeCreationCoefficients (cellProfile (χ.ω.compose χ.D)).2
          (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false).top i) ∧
      (∀ i, PowerSeries.coeff i (h : PowerSeries CohField) =
        wholeCreationCoefficients (cellProfile (rotate (χ.ω.compose χ.D))).2
          (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true).top i) ∧
      (∃ c₁ c₂ : CohField, c₁ ≠ 0 ∧ c₂ ≠ 0 ∧
        F₁ - Z₁ = c₁ • coframeTensor χ.ω.width 1
          ((h : PowerSeries CohField) * (g : PowerSeries CohField)) ∧
        F₂ - Z₂ = c₂ • coframeTensor χ.ω.width 1
          ((h : PowerSeries CohField) * (g : PowerSeries CohField))) ∧
      ∀ k, 0 < k → k < span χ.D →
        oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false) χ.ω.period.toNat
            χ.ω.width k = (if ordinarySourceLiveBit χ.D k then F₁ else Z₁) ∧
        oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true) χ.ω.period.toNat
            χ.ω.width k = (if ordinarySourceLiveBit (rotate χ.D) k then F₂ else Z₂) := by
  have hD : IsConnectedSkew χ.D := hχ.1.1
  obtain ⟨hM, hw0, hpw, hSF, -, cF, cFr, -, -⟩ := ordinary_one_tail_original_grid hχ hW hI hF rfl
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := by rw [← hNF]; exact hSF
  have hSrc : ∀ (hF' : IsConnectedSkew (χ.ω.compose χ.D)),
      TTSourceCornerBitsAreLive χ.ω.W (χ.ω.compose χ.D) χ.D hF' hNF χ.ω.period.toNat
        χ.ω.width (span χ.D) := fun hF' =>
    tts_sourceCornerBitsAreLive_of_lower hχ hW hHH hI hph hTT hF' hNF hN cF cFr
  obtain ⟨-, -, -, pl, pz, -, -, hpl, hpz, hbl, hbz, -, -, -, -, hPI⟩ :=
    tts_source_pin_data hχ hW hHH hI hH hEq hph hTT hNF hSrc hj hjM hAs α hα
  have hbits : ∀ σ k, 0 < k → k < span χ.D →
      ttCornerBit χ.ω.W (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF σ) χ.ω.period.toNat
        χ.ω.width k = sourceBits χ.D σ k := fun σ k hk hkM => hSrc hF σ k hk hkM
  have hrfl : ∀ k, 0 < k → k < span χ.D → ordinarySourceLiveBit (rotate χ.D) k =
      ordinarySourceLiveBit χ.D ((span χ.D - k : ℕ) : ℤ) := by
    intro k hk hkM
    rw [ordinary_source_live_bit_reflect hD hI hk hkM]
    congr 1
    rw [Nat.cast_sub hkM.le]
  have hb1 : ordinarySourceLiveBit χ.D (pl false) = true := by
    have := hbits false (pl false) (hpl false).1 (hpl false).2
    rw [hbl false] at this
    simpa [sourceBits] using this.symm
  have hb0 : ordinarySourceLiveBit χ.D (pz false) = false := by
    have := hbits false (pz false) (hpz false).1 (hpz false).2
    rw [hbz false] at this
    simpa [sourceBits] using this.symm
  obtain ⟨hgF, hgR, g, h, hgG, hhG, hgc, hhc, c₁, c₂, hc₁, hc₂, h1, h2⟩ :=
    tts_source_gaps hχ hW hHH hI hph hTT hF hNF hN (hpl false).1 (hpl false).2 (hpz false).1
      (hpz false).2 hb1 hb0
  refine ⟨hgF, hgR, g, h, _, _, _, _, hgG, hhG, hgc, hhc, ⟨c₁, c₂, hc₁, hc₂, h1, h2⟩, ?_⟩
  intro k hk hkM
  have hbTl : ordinarySourceLiveBit (rotate χ.D) ((span χ.D - pl false : ℕ) : ℤ) = true := by
    rw [hrfl _ (by have := (hpl false).2; omega) (by have := (hpl false).1; omega),
      Nat.sub_sub_self (hpl false).2.le]
    exact hb1
  have hbTz : ordinarySourceLiveBit (rotate χ.D) ((span χ.D - pz false : ℕ) : ℤ) = false := by
    rw [hrfl _ (by have := (hpz false).2; omega) (by have := (hpz false).1; omega),
      Nat.sub_sub_self (hpz false).2.le]
    exact hb0
  constructor
  · by_cases hb : ordinarySourceLiveBit χ.D k = true
    · rw [if_pos hb]
      apply hPI false k (pl false) hk hkM (hpl false).1 (hpl false).2
      rw [hbl false, hbits false k hk hkM]; simpa [sourceBits] using hb
    · have hb' : ordinarySourceLiveBit χ.D k = false := by simpa using hb
      rw [if_neg hb]
      apply hPI false k (pz false) hk hkM (hpz false).1 (hpz false).2
      rw [hbz false, hbits false k hk hkM]; simpa [sourceBits] using hb'
  · by_cases hb : ordinarySourceLiveBit (rotate χ.D) k = true
    · rw [if_pos hb]
      have e1 : oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true)
          χ.ω.period.toNat χ.ω.width k =
          oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true)
          χ.ω.period.toNat χ.ω.width (span χ.D - pl false) := by
        apply hPI true k (span χ.D - pl false) hk hkM (by have := (hpl false).2; omega)
          (by have := (hpl false).1; omega)
        rw [hbits true k hk hkM, hbits true (span χ.D - pl false)
          (by have := (hpl false).2; omega) (by have := (hpl false).1; omega)]
        simp only [sourceBits, ite_true]
        rw [hb, hbTl]
      exact e1
    · have hb' : ordinarySourceLiveBit (rotate χ.D) k = false := by simpa using hb
      rw [if_neg hb]
      apply hPI true k (span χ.D - pz false) hk hkM (by have := (hpz false).2; omega)
        (by have := (hpz false).1; omega)
      rw [hbits true k hk hkM, hbits true (span χ.D - pz false)
        (by have := (hpz false).2; omega) (by have := (hpz false).1; omega)]
      simp only [sourceBits, ite_true]
      rw [hb', hbTz]

end SkewRestorationBash
