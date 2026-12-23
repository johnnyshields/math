/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpSourceCorners
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpCandidateGap
import SkewRestorationBash.Exit.TwoTailSpRibbonOrdinaryAsymSourceDiff
import SkewRestorationBash.Exit.CellsPairGaps
import SkewRestorationBash.Exit.RibbonOrdinaryAsymSourceTurn
import SkewRestorationBash.Exit.RibbonOrdinaryAsymReflect
import SkewRestorationBash.Exit.RibbonOrdinaryAsymTurn

/-!
# The live-minus-zero gap of the source in each reading

At a live pin and a zero pin of one reading of the source, the difference of the two bands is a
nonzero multiple of the common row of the paired cap product, with the same product and an own
nonzero scalar for each reading.  The rank-one first-row forms of the two differences, the
physical turn between the two readings at reflected pins, and the different corners of a live band
and a zero band give it; no zero-corner or nonspanning hypothesis is used.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- **The source gaps.** -/
theorem tts_source_gaps {χ : Chart} {N : ℕ} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hph : χ.ω.IsPhases s t)
    (hTT : TwoTailSectorSp χ.ω s t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width)
    {pf pz : ℕ} (hpf : 0 < pf) (hpfM : pf < span χ.D) (hpz : 0 < pz) (hpzM : pz < span χ.D)
    (hbl : ordinarySourceLiveBit χ.D pf = true) (hbz : ordinarySourceLiveBit χ.D pz = false) :
    ∃ (hgF : wholeCreationCoefficients (cellProfile (χ.ω.compose χ.D)).2
        (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false).top 0 = 1)
      (hgR : wholeCreationCoefficients (cellProfile (rotate (χ.ω.compose χ.D))).2
        (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true).top 0 = 1)
      (g h : (PowerSeries CohField)ˣ),
      capSeriesGauge χ.ω.width g = toeplitzGaugeUnit (χ.ω.width + 1) hgF ∧
      capSeriesGauge χ.ω.width h = toeplitzGaugeUnit (χ.ω.width + 1) hgR ∧
      (∀ i, PowerSeries.coeff i (g : PowerSeries CohField) =
        wholeCreationCoefficients (cellProfile (χ.ω.compose χ.D)).2
          (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false).top i) ∧
      (∀ i, PowerSeries.coeff i (h : PowerSeries CohField) =
        wholeCreationCoefficients (cellProfile (rotate (χ.ω.compose χ.D))).2
          (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true).top i) ∧
      ∃ c₁ c₂ : CohField, c₁ ≠ 0 ∧ c₂ ≠ 0 ∧
        oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false) χ.ω.period.toNat
            χ.ω.width pf -
          oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false) χ.ω.period.toNat
            χ.ω.width pz =
          c₁ • coframeTensor χ.ω.width 1 ((h : PowerSeries CohField) * (g : PowerSeries CohField)) ∧
        oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true) χ.ω.period.toNat
            χ.ω.width (span χ.D - pf) -
          oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true) χ.ω.period.toNat
            χ.ω.width (span χ.D - pz) =
          c₂ • coframeTensor χ.ω.width 1 ((h : PowerSeries CohField) * (g : PowerSeries CohField)) := by
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hWc := hω.nonemptyMark.2.1
  have hD : IsConnectedSkew χ.D := hχ.1.1
  obtain ⟨hM, hw0, hpw, hSF, -, cF, cFr, -, -⟩ := ordinary_one_tail_original_grid hχ hW hI hF rfl
  have hp2 : 2 ≤ χ.ω.period := by
    rw [← hω.1.period_toNat_cast]
    exact_mod_cast hχ.1.two_le_period
  have hXs : Xw χ.ω.W s = 1 := by
    have hc := (ordinary_source_hh_live_contacts hω hD hHH hp2 hph).1
    exact hc
  -- the reflected pins and their bits
  have hrfl (k : ℕ) (hk : 0 < k) (hkM : k < span χ.D) (b : Bool) :
      ordinarySourceLiveBit χ.D k = b →
        ordinarySourceLiveBit (rotate χ.D) ((span χ.D - k : ℕ) : ℤ) = b := by
    intro h
    rw [ordinary_source_live_bit_reflect hD hI (k := span χ.D - k) (by omega) (by omega)]
    have e : ((span χ.D : ℤ) - ((span χ.D - k : ℕ) : ℤ)) = (k : ℤ) := by
      rw [Nat.cast_sub hkM.le]; ring
    rw [e]; exact h
  have hbl' := hrfl pf hpf hpfM true hbl
  have hbz' := hrfl pz hpz hpzM false hbz
  have hpf' : 0 < span χ.D - pf := by omega
  have hpf'M : span χ.D - pf < span χ.D := by omega
  have hpz' : 0 < span χ.D - pz := by omega
  have hpz'M : span χ.D - pz < span χ.D := by omega
  -- first-row rank-one forms
  obtain ⟨yf, hyf⟩ := tts_source_band_diff_forward hχ hW hHH hI hph hTT hF hNF hpf hpfM hpz hpzM
    hbl hbz
  obtain ⟨yt, hyt⟩ := tts_source_band_diff_turned hχ hW hHH hI hph hTT hF hNF hXs hpf' hpf'M hpz'
    hpz'M hbl' hbz'
  -- duality at the two reflected pairs of pins
  obtain ⟨hg, hg', E₁, hf1, ht1⟩ := source_pin_duality hF hNF hN hpw cF cFr hpf hpfM
  obtain ⟨hg0, hg0', E₀, hf0, ht0⟩ := source_pin_duality hF hNF hN hpw cF cFr hpz hpzM
  obtain ⟨gf, hgf, hcf⟩ := tts_gauge_series χ.ω.width _ hg
  obtain ⟨gt, hgt, hct⟩ := tts_gauge_series χ.ω.width _ hg'
  have hfwd : oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false)
        χ.ω.period.toNat χ.ω.width pf -
      oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false) χ.ω.period.toNat
        χ.ω.width pz = normalizedInverse (capSeriesGauge χ.ω.width gf) (E₁ - E₀) := by
    rw [hf1, hf0, hgf]
    simp only [normalizedInverse, Matrix.mul_sub, Matrix.sub_mul]
  have htrn : oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true)
        χ.ω.period.toNat χ.ω.width (span χ.D - pf) -
      oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true) χ.ω.period.toNat
        χ.ω.width (span χ.D - pz) =
      normalizedInverse (capSeriesGauge χ.ω.width gt) (ordinaryCapTurn (E₁ - E₀)) := by
    have tsub : ordinaryCapTurn (E₁ - E₀) = ordinaryCapTurn E₁ - ordinaryCapTurn E₀ := by
      ext i j; simp [ordinaryCapTurn]
    rw [ht1, ht0, hgt, tsub]
    change normalizedInverse _ (ordinaryCapTurn E₁) - normalizedInverse _ (ordinaryCapTurn E₀) = _
    simp only [normalizedInverse, Matrix.mul_sub, Matrix.sub_mul]
  -- the two frame turns
  have e1 : ordinaryCapFrameTurn gt gf (normalizedInverse (capSeriesGauge χ.ω.width gf) (E₁ - E₀)) =
      normalizedInverse (capSeriesGauge χ.ω.width gt) (ordinaryCapTurn (E₁ - E₀)) :=
    ordinary_cap_frame_turn_normalized gt gf _
  have e2 : ordinaryCapFrameTurn gf gt
      (normalizedInverse (capSeriesGauge χ.ω.width gt) (ordinaryCapTurn (E₁ - E₀))) =
      normalizedInverse (capSeriesGauge χ.ω.width gf) (E₁ - E₀) := by
    rw [ordinary_cap_frame_turn_normalized gf gt, ordinaryCapTurn_involutive]
  -- rank-one forms in the shape of `h8_native_paired_gap`
  have rk : ∀ (A B : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField)
      (y : Fin (χ.ω.width + 1) → CohField),
      A = B - Matrix.vecMulVec (Pi.single (0 : Fin (χ.ω.width + 1)) (1 : CohField)) y →
      A - B = Matrix.vecMulVec (Pi.single (0 : Fin (χ.ω.width + 1)) (1 : CohField)) (-y) := by
    intro A B y h
    rw [h]
    ext i j
    simp [Matrix.vecMulVec_apply]
  -- the corners of the four bands
  have hvals := tts_source_corner_values hχ hW hHH hI hph hTT hF hNF hN hpf hpfM
  have hvalz := tts_source_corner_values hχ hW hHH hI hph hTT hF hNF hN hpz hpzM
  have hvalf' := tts_source_corner_values hχ hW hHH hI hph hTT hF hNF hN hpf' hpf'M
  have hvalz' := tts_source_corner_values hχ hW hHH hI hph hTT hF hNF hN hpz' hpz'M
  obtain ⟨hZc, hZs, hZr, -⟩ := spZ_spec χ.ω s t hTT.2.2
  have hsW : s ∈ SkewRibbonPeriod.betaX χ.ω.W := by
    rw [SkewRibbonPeriod.mem_betaX_iff_Xw hWc]
    exact ⟨hph.1, by change s ≤ (χ.ω.width : ℤ); exact hph.2.1, hXs⟩
  have hmne := spanning_zero_monic_ne hWc hZc hZr hsW
  have hne : -(noTailPanelMonic (cellProfile (spZ χ.ω s t hTT.2.2)).2)⁻¹ ≠
      -(noTailPanelMonic (cellProfile χ.ω.W).2)⁻¹ := fun h =>
    hmne (inv_injective (neg_injective h))
  have hF1F0 : oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false)
        χ.ω.period.toNat χ.ω.width pf ≠
      oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false) χ.ω.period.toNat
        χ.ω.width pz := by
    intro h
    have this := congrFun (congrFun h 0) (Fin.last χ.ω.width)
    rw [hvals.1, hvalz.1, hbl, hbz] at this
    simp at this
    exact hmne this.symm
  have hT1T0 : oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true)
        χ.ω.period.toNat χ.ω.width (span χ.D - pf) ≠
      oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true) χ.ω.period.toNat
        χ.ω.width (span χ.D - pz) := by
    intro h
    have this := congrFun (congrFun h 0) (Fin.last χ.ω.width)
    rw [hvalf'.2, hvalz'.2, hbl', hbz'] at this
    simp at this
    exact hmne this.symm
  -- the gap of the turned reading, and of the forward reading
  obtain ⟨c₂, hc₂, hc₂ne⟩ := h8_native_paired_gap (g := gt) (h := gf) _ _ _ _ _ _
    (rk _ _ yt hyt) (rk _ _ yf hyf) (by rw [hfwd, htrn]; exact e1)
  obtain ⟨c₁, hc₁, hc₁ne⟩ := h8_native_paired_gap (g := gf) (h := gt) _ _ _ _ _ _
    (rk _ _ yf hyf) (rk _ _ yt hyt) (by rw [hfwd, htrn]; exact e2)
  refine ⟨hg, hg', gf, gt, hgf, hgt, hcf, hct, c₁, c₂, hc₁ne hF1F0, hc₂ne hT1T0, ?_, ?_⟩
  · rw [hc₁, ← common_gap_eq_tensor]
    rfl
  · rw [hc₂, ← common_gap_eq_tensor, mul_comm]
    rfl

end SkewRestorationBash
