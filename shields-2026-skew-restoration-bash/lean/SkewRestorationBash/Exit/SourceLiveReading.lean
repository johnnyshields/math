/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymPinLive
import SkewRestorationBash.Exit.RibbonOrdinaryAsymSourceBits
import SkewRestorationBash.Exit.RibbonOrdinaryAsymHgSource
import SkewRestorationBash.Exit.RibbonLiveWindowSourceS0

/-!
# The residue of a live source reading, with no hypothesis on the other reading

At a pin where one reading of the source is live, the head of that reading has cleared residue
`-coframeTensor w 1 S₁` for a series `S₁` of constant coefficient one whose coefficients through
degree `w` are fixed by the mark.  Nothing is assumed about the other reading, so the statement
applies at a pin where both readings are live.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewGluing.MarkedInner SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

section Regular

variable {w : ℕ}
local notation "Seat" => Fin (w + 1)
local notation "Low" => markedCapLowerField w
local notation "CMat" => Matrix Seat Seat CohField

/-- TODO-COPIED from `OrdinaryOneTailOriginal` (private there). -/
theorem live_source_top_eval_injective (hw : 0 < w) :
    Function.Injective (noTailTopEval w) := by
  change Function.Injective (positiveRawEmbedding.comp (markedCapRawEval w))
  exact positiveRawEmbedding.injective.comp (marked_cap_raw_eval_injective hw)

private theorem one_tail_corner_live_nonzero (hw : 0 < w) (α : Low) :
    -(noTailTopEval w (X - C α))⁻¹ ≠ 0 :=
  neg_ne_zero.mpr (inv_ne_zero ((map_ne_zero_iff _ (live_source_top_eval_injective hw)).mpr
    (Polynomial.X_sub_C_ne_zero α)))

/-- TODO-COPIED from `OrdinaryOneTailOriginal` (private there). -/
theorem live_source_regular_not_live_corner {α : Low} {Q : CMat} (hw : 0 < w)
    (h : HasClearedLiveMatrix (noTailTopEval w) α Q 0) :
    Q 0 (Fin.last w) ≠ -(noTailTopEval w (X - C α))⁻¹ := by
  intro hc
  let e := noTailTopEval w
  let δ : Low[X] := X - C α
  have he : Function.Injective e := live_source_top_eval_injective hw
  have hδ : e δ ≠ 0 := (map_ne_zero_iff e he).mpr (Polynomial.X_sub_C_ne_zero α)
  obtain ⟨N, d, hd, hN, hρ⟩ := h
  have hP := congrArg (fun X : CMat => X 0 (Fin.last w)) hN
  change e (N 0 (Fin.last w)) = e d * (e δ * Q 0 (Fin.last w)) at hP
  change Q 0 (Fin.last w) = -(e δ)⁻¹ at hc
  have hn : N 0 (Fin.last w) = -d := by
    apply he
    rw [hP, hc, mul_neg, mul_inv_cancel₀ hδ, mul_neg, mul_one, map_neg]
  have hr := congrArg (fun X : Matrix Seat Seat Low => X 0 (Fin.last w)) hρ
  change (N 0 (Fin.last w)).eval α = d.eval α * 0 at hr
  rw [hn, eval_neg, mul_zero, neg_eq_zero] at hr
  exact hd hr

open Classical in
/-- **The residue of the live forward reading.** -/
theorem source_live_reading_forward {χ : Chart} {N : ℕ} {s : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hph : χ.ω.IsPhases s 0)
    (hNF : span (χ.ω.compose χ.D) = N + 1)
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (α : markedCapLowerField χ.ω.width)
    (hα : noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile χ.ω.W).2)
    (hlive : ordinarySourceLiveBit χ.D j = true) :
    ∃ S₁ : PowerSeries (markedCapLowerField χ.ω.width), PowerSeries.constantCoeff S₁ = 1 ∧
      (∀ i ≤ χ.ω.width, algebraMap (markedCapLowerField χ.ω.width) PhysicalCoframeField
          (PowerSeries.coeff i S₁) =
        (cellPhysicalCoframe χ.ω.W * cellPhysicalCoframe (rotate χ.ω.W)).coeff i) ∧
      ∃ L : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) PhysicalCoframeField,
        L.map positiveRawEmbedding = oneTailBand
          (oneTailOriginalRead (χ.ω.compose χ.D) (isConnectedSkew_of_isSourceMinimal hχ) hNF false)
          χ.ω.period.toNat χ.ω.width j ∧
        HasClearedLiveMatrix (markedCapRawEval χ.ω.width) α L (-coframeTensor χ.ω.width 1 S₁) := by
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hp : 2 ≤ χ.ω.period := by
    rw [← hω.1.period_toNat_cast]
    exact_mod_cast hχ.1.two_le_period
  have hD : IsConnectedSkew χ.D := hχ.1.1
  have hF : IsConnectedSkew (χ.ω.compose χ.D) := isConnectedSkew_of_isSourceMinimal hχ
  have hWc := hω.nonemptyMark.2.1
  have hw : 0 < χ.ω.width := by
    have h : (0 : ℤ) < (χ.ω.width : ℤ) := by
      have := hω.width_pos
      change 0 < χ.ω.widthZ
      omega
    exact_mod_cast h
  have hwp : χ.ω.width < χ.ω.period.toNat := by
    have h := hω.width_lt_period
    have h2 := hω.1.period_toNat_cast
    have : (χ.ω.width : ℤ) < (χ.ω.period.toNat : ℤ) := by rw [h2]; exact h
    exact_mod_cast this
  obtain ⟨hspan, cf, cfr⟩ := ordinary_ribbon_source_grid_cuts hω.1 hp hD hI
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := by omega
  have hMpos : 0 < span χ.D := by omega
  have hc₀ : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1) := by
    simpa using cf.2 0 hMpos
  have hc₁ : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1) := by
    simpa using cfr.2 0 hMpos
  obtain ⟨a, -, h₀, h₁, -, -⟩ := ordinary_one_tail_source_cap_flags hω hHH hp hD hph hNF
    (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hc₀)
    (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hc₁)
  have hcor := source_live_pin_corner hχ hW hHH hI hph hF hNF hN cf hj hjM hlive
  have hcorner : oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false)
      χ.ω.period.toNat χ.ω.width j 0 (Fin.last χ.ω.width) =
      -(noTailTopEval χ.ω.width (X - C α))⁻¹ := by rw [hcor.1, hα]
  have hwords := source_live_pin_words hχ hW hHH hI hph hj hjM hlive
  have hJ : j * χ.ω.period.toNat + (χ.ω.width + 1) ≤ N + 1 := by
    have hMul := Nat.mul_le_mul_right χ.ω.period.toNat (show j + 1 ≤ span χ.D by omega)
    rw [Nat.add_mul, one_mul] at hMul
    omega
  obtain ⟨Q, hQ, obs, -⟩ := ordinary_second_pole_actual_window_with_incidence
    (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false) hN hw hwp
    (by simpa [oneTailOriginalRead] using cf) hj hjM
    (OneTailActualCap.ofCut _ χ.ω.width (by simpa [oneTailOriginalRead] using hc₀)) α hJ
  cases obs with
  | regular hReg _ =>
    exact (live_source_regular_not_live_corner hw hReg hcorner).elim
  | occupied r l _ hPhys hcol hrow _ _ =>
    have hg := sourceHgCore (H := χ.ω.compose χ.D) (W := χ.ω.W) hw hwp hF hNF hN cf hc₀ α hj hjM
      Q hQ hcorner r l hrow hPhys hWc rfl hwords hα (OneTailClosedFlags.ofSpan χ.ω.W hWc rfl) a h₀
    have hS0 := sourceS0Core (H := χ.ω.compose χ.D) (W := χ.ω.W) hw hwp hF hNF hN cf hc₀ α hj hjM
      Q hQ hcorner r l hrow hPhys hWc rfl hwords
    have hres := native_live_reference_of_cap_eq (markedCapRawEval χ.ω.width) α Q _ r l (r * l) hg
      rfl hPhys
    have hconst : PowerSeries.constantCoeff (r * l) = 1 := by
      have h0 : PowerSeries.constantCoeff (liveCapGaugeResidue α
          (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hc₀).lowerInverse
          (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hc₀).no_zero :
            PowerSeries (markedCapLowerField χ.ω.width)) = PowerSeries.constantCoeff r := by
        have := congrArg (fun q => Polynomial.coeff q 0) hg
        simp only [PowerSeries.coeff_trunc, if_pos (Nat.succ_pos χ.ω.width),
          PowerSeries.coeff_zero_eq_constantCoeff_apply] at this
        exact this
      have hrow' : PowerSeries.constantCoeff (l * (liveCapGaugeResidue α
          (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hc₀).lowerInverse
          (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hc₀).no_zero :
            PowerSeries (markedCapLowerField χ.ω.width))) = 1 := hrow
      rw [map_mul] at hrow' ⊢
      rw [h0] at hrow'
      rw [mul_comm]; exact hrow'
    exact ⟨r * l, hconst, hS0, Q, hQ, hres⟩


open Classical in
/-- At a live pin of the turned source the top corner is occupied, with the exact value of the
half-turned mark. -/
theorem source_turned_live_pin_corner {χ : Chart} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) {s : ℤ} (hph : χ.ω.IsPhases s 0)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width)
    (cFr : OrdinaryRibbonGridCuts (rotate (χ.ω.compose χ.D)) (span χ.D) χ.ω.period.toNat
      χ.ω.width)
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hlive : ordinarySourceLiveBit (rotate χ.D) j = true) :
    oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true) χ.ω.period.toNat χ.ω.width j 0
        (Fin.last χ.ω.width) = -(noTailPanelMonic (cellProfile (rotate χ.ω.W)).2)⁻¹ ∧
    oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true) χ.ω.period.toNat χ.ω.width j 0
        (Fin.last χ.ω.width) ≠ 0 := by
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hWc : IsConnectedSkew χ.ω.W := hω.nonemptyMark.2.1
  have hp0 : 0 < χ.ω.period.toNat := by
    have h2 : 2 ≤ χ.ω.period.toNat := hχ.1.two_le_period
    omega
  have hjp : 0 < j * χ.ω.period.toNat := Nat.mul_pos hj hp0
  have hb : j * χ.ω.period.toNat + (χ.ω.width + 1) ≤ N + 1 := by
    have := Nat.mul_le_mul_right χ.ω.period.toNat (show j + 1 ≤ span χ.D by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  have hd : (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true).diagram =
      rotate (χ.ω.compose χ.D) := by simp [oneTailOriginalRead]
  have hq : oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true) χ.ω.period.toNat
      χ.ω.width j 0 (Fin.last χ.ω.width) =
      (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true).Q (strideWindow hb 0)
        (strideWindow hb (Fin.last _)) := by
    unfold oneTailBand noTailWindow
    rw [dif_pos hb]
    rfl
  have c₀ : HasPhysicalSquareCutBefore
      (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true).diagram (j * χ.ω.period.toNat) := by
    rw [hd]; exact cFr.1 j hj hjM.le
  have c₁ : HasPhysicalSquareCutBefore
      (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true).diagram
      (j * χ.ω.period.toNat + (χ.ω.width + 1)) := by
    rw [hd]
    have h := cFr.2 j hjM
    have e : j * χ.ω.period.toNat + χ.ω.width + 1 = j * χ.ω.period.toNat + (χ.ω.width + 1) := by
      omega
    rwa [e] at h
  have hwords := source_turned_live_pin_words hχ hW hHH hI hph hj hjM hlive (by omega)
  obtain ⟨hv, hne⟩ := live_window_corner (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true)
    (by rw [hd]; exact isConnectedSkew_rotate hF) hjp hb c₀ c₁ (isConnectedSkew_rotate hWc)
    span_rotate (by
      intro k hk
      rw [hd]
      exact hwords k hk)
  rw [hq]
  exact ⟨hv, hne⟩


open Classical in
/-- **The residue of the live turned reading.** -/
theorem source_live_reading_turned {χ : Chart} {N : ℕ} {s : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hph : χ.ω.IsPhases s 0)
    (hNF : span (χ.ω.compose χ.D) = N + 1)
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (α : markedCapLowerField χ.ω.width)
    (hα : noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile χ.ω.W).2)
    (hlive : ordinarySourceLiveBit (rotate χ.D) j = true) :
    ∃ S₁ : PowerSeries (markedCapLowerField χ.ω.width), PowerSeries.constantCoeff S₁ = 1 ∧
      (∀ i ≤ χ.ω.width, algebraMap (markedCapLowerField χ.ω.width) PhysicalCoframeField
          (PowerSeries.coeff i S₁) =
        (cellPhysicalCoframe χ.ω.W * cellPhysicalCoframe (rotate χ.ω.W)).coeff i) ∧
      ∃ L : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) PhysicalCoframeField,
        L.map positiveRawEmbedding = oneTailBand
          (oneTailOriginalRead (χ.ω.compose χ.D) (isConnectedSkew_of_isSourceMinimal hχ) hNF true)
          χ.ω.period.toNat χ.ω.width j ∧
        HasClearedLiveMatrix (markedCapRawEval χ.ω.width) α L (-coframeTensor χ.ω.width 1 S₁) := by
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hp : 2 ≤ χ.ω.period := by
    rw [← hω.1.period_toNat_cast]
    exact_mod_cast hχ.1.two_le_period
  have hD : IsConnectedSkew χ.D := hχ.1.1
  have hF : IsConnectedSkew (χ.ω.compose χ.D) := isConnectedSkew_of_isSourceMinimal hχ
  have hWc := hω.nonemptyMark.2.1
  have hw : 0 < χ.ω.width := by
    have h : (0 : ℤ) < (χ.ω.width : ℤ) := by
      have := hω.width_pos
      change 0 < χ.ω.widthZ
      omega
    exact_mod_cast h
  have hwp : χ.ω.width < χ.ω.period.toNat := by
    have h := hω.width_lt_period
    have h2 := hω.1.period_toNat_cast
    have : (χ.ω.width : ℤ) < (χ.ω.period.toNat : ℤ) := by rw [h2]; exact h
    exact_mod_cast this
  obtain ⟨hspan, cf, cfr⟩ := ordinary_ribbon_source_grid_cuts hω.1 hp hD hI
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := by omega
  have hMpos : 0 < span χ.D := by omega
  have hc₀ : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1) := by
    simpa using cf.2 0 hMpos
  have hc₁ : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1) := by
    simpa using cfr.2 0 hMpos
  obtain ⟨a, -, h₀, h₁, -, -⟩ := ordinary_one_tail_source_cap_flags hω hHH hp hD hph hNF
    (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hc₀)
    (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hc₁)
  have hWr : IsConnectedSkew (rotate χ.ω.W) := isConnectedSkew_rotate hWc
  have hMono' : noTailTopEval χ.ω.width (X - C α) =
      noTailPanelMonic (cellProfile (rotate χ.ω.W)).2 :=
    hα.trans (ordinary_one_tail_monic_of_whole hWc hWr (cellSchur_rotate χ.ω.W).symm)
  have hcor := source_turned_live_pin_corner hχ hW hHH hI hph hF hNF hN cfr hj hjM hlive
  have hcorner : oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true)
      χ.ω.period.toNat χ.ω.width j 0 (Fin.last χ.ω.width) =
      -(noTailTopEval χ.ω.width (X - C α))⁻¹ := by rw [hcor.1, hMono']
  have hwords := source_turned_live_pin_words hχ hW hHH hI hph hj hjM hlive (by omega)
  have hJ : j * χ.ω.period.toNat + (χ.ω.width + 1) ≤ N + 1 := by
    have hMul := Nat.mul_le_mul_right χ.ω.period.toNat (show j + 1 ≤ span χ.D by omega)
    rw [Nat.add_mul, one_mul] at hMul
    omega
  obtain ⟨Q, hQ, obs, -⟩ := ordinary_second_pole_actual_window_with_incidence
    (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true) hN hw hwp
    (by simpa [oneTailOriginalRead] using cfr) hj hjM
    (OneTailActualCap.ofCut _ χ.ω.width (by simpa [oneTailOriginalRead] using hc₁)) α hJ
  cases obs with
  | regular hReg _ =>
    exact (live_source_regular_not_live_corner hw hReg hcorner).elim
  | occupied r l _ hPhys hcol hrow _ _ =>
    have hg := sourceHgCore (H := rotate (χ.ω.compose χ.D)) (W := rotate χ.ω.W) hw hwp
      (isConnectedSkew_rotate hF) (span_rotate.trans hNF) hN cfr hc₁ α hj hjM Q hQ hcorner r l
      hrow hPhys hWr span_rotate hwords hMono'
      (OneTailClosedFlags.ofSpan (rotate χ.ω.W) hWr span_rotate) (Fin.last _) h₁
    have hS0 := sourceS0Core (H := rotate (χ.ω.compose χ.D)) (W := rotate χ.ω.W) hw hwp
      (isConnectedSkew_rotate hF) (span_rotate.trans hNF) hN cfr hc₁ α hj hjM Q hQ hcorner r l
      hrow hPhys hWr span_rotate hwords
    have hres := native_live_reference_of_cap_eq (markedCapRawEval χ.ω.width) α Q _ r l (r * l) hg
      rfl hPhys
    have hconst : PowerSeries.constantCoeff (r * l) = 1 := by
      have h0 : PowerSeries.constantCoeff (liveCapGaugeResidue α
          (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hc₁).lowerInverse
          (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hc₁).no_zero :
            PowerSeries (markedCapLowerField χ.ω.width)) = PowerSeries.constantCoeff r := by
        have := congrArg (fun q => Polynomial.coeff q 0) hg
        simp only [PowerSeries.coeff_trunc, if_pos (Nat.succ_pos χ.ω.width),
          PowerSeries.coeff_zero_eq_constantCoeff_apply] at this
        exact this
      have hrow' : PowerSeries.constantCoeff (l * (liveCapGaugeResidue α
          (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hc₁).lowerInverse
          (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hc₁).no_zero :
            PowerSeries (markedCapLowerField χ.ω.width))) = 1 := hrow
      rw [map_mul] at hrow' ⊢
      rw [h0] at hrow'
      rw [mul_comm]; exact hrow'
    refine ⟨r * l, hconst, ?_, Q, hQ, hres⟩
    intro i hi
    rw [hS0 i hi, SkewGluing.rotate_rotate, mul_comm]


end Regular

end SkewRestorationBash
