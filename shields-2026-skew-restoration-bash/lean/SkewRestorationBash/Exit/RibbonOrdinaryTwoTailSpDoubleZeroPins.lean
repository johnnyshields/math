/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpDoubleZero
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpMixedPins
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpSourceCorners
import SkewRestorationBash.Exit.RibbonOrdinaryAsymFlagWords
import SkewRestorationBash.Exit.RibbonOrdinaryAsymReflect

/-!
# The words of a double-zero pin

At a pin where both source bits are zero, the forward window of the mate has the closed words of the
forward window at one of the two asymmetric pins \(j\) and \(\operatorname{span}D-j\)
(`rs:asymmetric-two-tail`, the connected-zero clause at the double-zero pairs).
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- **The words of a double-zero pin.**  Here `F₁ F₂ Z₁ Z₂` are the constant live and zero bands of
the two readings of the source, which have equal live-minus-zero gaps, and `Lm σ` is the common
live band of the reading `σ` of the mate, whose two live bands add up to the two live bands of the
source. -/
theorem tts_double_zero_pins {χ : Chart} {s t : ℤ} {N : ℕ} {H : Diagram}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hEq : cellSchur (χ.ω.compose χ.D) = cellSchur H) (hph : χ.ω.IsPhases s t)
    (hTT : TwoTailSectorSp χ.ω s t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D))
    (hNF : span (χ.ω.compose χ.D) = N + 1) (hNH : span H = N + 1)
    {j₀ : ℕ} (hj₀ : 0 < j₀) (hj₀M : j₀ < span χ.D)
    (hAs : ordinarySourceLiveBit χ.D j₀ ≠ ordinarySourceLiveBit (rotate χ.D) j₀)
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hbf : ordinarySourceLiveBit χ.D j = false)
    (hbt : ordinarySourceLiveBit (rotate χ.D) j = false)
    (αW αZ : markedCapLowerField χ.ω.width)
    (hαW : noTailTopEval χ.ω.width (X - C αW) = noTailPanelMonic (cellProfile χ.ω.W).2)
    (hαZ : noTailTopEval χ.ω.width (X - C αZ) =
      noTailPanelMonic (cellProfile (spZ χ.ω s t hTT.2.2)).2)
    (F₁ Z₁ F₂ Z₂ : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField)
    (hsrc : ∀ k, 0 < k → k < span χ.D →
      oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false) χ.ω.period.toNat
          χ.ω.width k = (if ordinarySourceLiveBit χ.D k then F₁ else Z₁) ∧
      oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true) χ.ω.period.toNat
          χ.ω.width k = (if ordinarySourceLiveBit (rotate χ.D) k then F₂ else Z₂))
    (hgapeq : F₁ - Z₁ = F₂ - Z₂)
    (Lm : Bool → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField)
    (hLm : ∀ σ k, 0 < k → k < span χ.D →
      oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width k 0
        (Fin.last χ.ω.width) = -(noTailTopEval χ.ω.width (X - C αW))⁻¹ →
      oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width k = Lm σ)
    (href : F₁ + F₂ = Lm false + Lm true) :
    ∃ k : ℕ, (k = j₀ ∨ k = span χ.D - j₀) ∧
      ∀ x : Fin (χ.ω.width + 1),
        (Xw H ((j * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1 ↔
          Xw H ((k * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1) ∧
        (Yw H ((j * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1 ↔
          Yw H ((k * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1) := by
  obtain ⟨hM, hw0, hpw, hSF, hSH, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hEq
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := by rw [← hNF]; exact hSF
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hp2 : 2 ≤ χ.ω.period := by
    rw [← hω.1.period_toNat_cast]
    exact_mod_cast hχ.1.two_le_period
  have hWc : IsConnectedSkew χ.ω.W := hω.nonemptyMark.2.1
  have hD : IsConnectedSkew χ.D := hχ.1.1
  -- the mate's grid data
  have hJ : ∀ k, 0 < k → k < span χ.D →
      k * χ.ω.period.toNat + (χ.ω.width + 1) ≤ N + 1 := by
    intro k hk hkM
    have hMul := Nat.mul_le_mul_right χ.ω.period.toNat (show k + 1 ≤ span χ.D by omega)
    rw [Nat.add_mul, one_mul] at hMul
    omega
  have hcapH : HasPhysicalSquareCutBefore H (χ.ω.width + 1) := by
    simpa using cH.2 0 (by omega)
  have hcapHr : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1) := by
    simpa using cHr.2 0 (by omega)
  have hcapF : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1) := by
    simpa using cF.2 0 (by omega)
  have hcapFr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1) := by
    simpa using cFr.2 0 (by omega)
  let rdH : Bool → NoTailRead N := oneTailOriginalRead H hH hNH
  let rdF : Bool → NoTailRead N := oneTailOriginalRead (χ.ω.compose χ.D) hF hNF
  have cutsH : ∀ σ, OrdinaryRibbonGridCuts (rdH σ).diagram (span χ.D) χ.ω.period.toNat
      χ.ω.width := by
    intro σ; cases σ
    · exact cH
    · exact cHr
  have cutsF : ∀ σ, OrdinaryRibbonGridCuts (rdF σ).diagram (span χ.D) χ.ω.period.toNat
      χ.ω.width := by
    intro σ; cases σ
    · exact cF
    · exact cFr
  let capH : ∀ σ, OneTailActualCap (rdH σ).diagram χ.ω.width := fun σ =>
    OneTailActualCap.ofCut _ χ.ω.width (by cases σ; exact hcapH; exact hcapHr)
  let capF : ∀ σ, OneTailActualCap (rdF σ).diagram χ.ω.width := fun σ =>
    OneTailActualCap.ofCut _ χ.ω.width (by cases σ; exact hcapF; exact hcapFr)
  have hpair : ∀ k, 0 < k → k < span χ.D →
      oneTailBand (rdH false) χ.ω.period.toNat χ.ω.width k +
        oneTailBand (rdH true) χ.ω.period.toNat χ.ω.width k =
      oneTailBand (rdF false) χ.ω.period.toNat χ.ω.width k +
        oneTailBand (rdF true) χ.ω.period.toNat χ.ω.width k := by
    intro k hk hkM
    have := ordinary_one_tail_original_band_pair hF hH hEq hNF hNH hN hpw hkM
    dsimp only at this
    exact this
  -- the two poles
  have hne : -(noTailTopEval χ.ω.width (X - C αZ))⁻¹ ≠
      -(noTailTopEval χ.ω.width (X - C αW))⁻¹ := by
    rw [hαZ]
    exact tts_zero_corner_ne_live hω hχ.1.1 hHH hp2 hph hTT αW hαW
  have hZv : -(noTailPanelMonic (cellProfile (spZ χ.ω s t hTT.2.2)).2)⁻¹ =
      -(noTailTopEval χ.ω.width (X - C αZ))⁻¹ := by rw [hαZ]
  -- the corners of the mate at the two asymmetric pins
  have hSrc : TTSourceCornerBitsAreLive χ.ω.W (χ.ω.compose χ.D) χ.D hF hNF χ.ω.period.toNat
      χ.ω.width (span χ.D) :=
    tts_sourceCornerBitsAreLive_of_lower hχ hW hHH hI hph hTT hF hNF hN cF cFr
  have hm := (tts_ordinary_cornerBits_match χ.ω.W hF hH hEq hNF hNH hN hw0 hpw cF cFr cH cHr).congr_source
    (fun σ k hk hkM => hSrc σ k hk hkM)
  have hAs' : sourceBits χ.D false j₀ ≠ sourceBits χ.D true j₀ := by
    simpa [sourceBits] using hAs
  have hαt : αW = ttAlpha χ.ω.W χ.ω.width := root_unique hw0 hαW (ttAlpha_spec hWc hw0 rfl)
  have hcorner : ∀ σ k, ttReadingCornerBits χ.ω.W (oneTailOriginalRead H hH hNH)
      χ.ω.period.toNat χ.ω.width σ k = true ↔
      oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width k 0
        (Fin.last χ.ω.width) = -(noTailTopEval χ.ω.width (X - C αW))⁻¹ := by
    intro σ k
    unfold ttReadingCornerBits ttCornerBit
    rw [← hαt]
    exact decide_eq_true_iff
  have hlivePin : ∃ σ₀ : Bool,
      oneTailBand (rdH σ₀) χ.ω.period.toNat χ.ω.width j₀ 0 (Fin.last χ.ω.width) =
        -(noTailTopEval χ.ω.width (X - C αW))⁻¹ := by
    have hex : ∃ σ₀ : Bool, ttReadingCornerBits χ.ω.W (oneTailOriginalRead H hH hNH)
        χ.ω.period.toNat χ.ω.width σ₀ j₀ = true := by
      obtain ⟨σb, hσb⟩ : ∃ σ, sourceBits χ.D σ j₀ = true := by
        cases ha : sourceBits χ.D false j₀ <;> cases hb : sourceBits χ.D true j₀
        · exact absurd (ha.trans hb.symm) hAs'
        · exact ⟨true, hb⟩
        · exact ⟨false, ha⟩
        · exact ⟨false, ha⟩
      rcases hm j₀ hj₀ hj₀M with h | h
      · exact ⟨σb, by rw [h σb]; exact hσb⟩
      · exact ⟨!σb, by rw [h (!σb), Bool.not_not]; exact hσb⟩
    obtain ⟨σ₀, hσ⟩ := hex
    exact ⟨σ₀, (hcorner σ₀ j₀).mp hσ⟩
  obtain ⟨σ₀, hσ₀⟩ := hlivePin
  have hother := tts_other_corner hχ hW hHH hI hH hEq hph hTT hF hNF hNH hj₀ hj₀M hAs αW αZ hαW
    hαZ σ₀ hσ₀
  have hothers : oneTailBand (rdH (!σ₀)) χ.ω.period.toNat χ.ω.width j₀ 0 (Fin.last χ.ω.width) =
      -(noTailTopEval χ.ω.width (X - C αZ))⁻¹ := by
    rw [← hZv]; exact hother
  -- reflection of the corners
  have hrefl := ordinaryCornerReflection_of_grid hH hNH hN hw0 hpw cH cHr
  have hj₀' : 0 < span χ.D - j₀ := by omega
  have hj₀'M : span χ.D - j₀ < span χ.D := by omega
  have hrefl1 := hrefl j₀ hj₀ hj₀M
  have hrefl2 := hrefl (span χ.D - j₀) hj₀' hj₀'M
  have hsub : span χ.D - (span χ.D - j₀) = j₀ := by omega
  rw [hsub] at hrefl2
  -- the core
  have key : ∀ q₀ q₁ : ℕ, 0 < q₀ → q₀ < span χ.D → 0 < q₁ → q₁ < span χ.D →
      oneTailBand (rdH false) χ.ω.period.toNat χ.ω.width q₀ 0 (Fin.last χ.ω.width) =
        -(noTailTopEval χ.ω.width (X - C αZ))⁻¹ →
      oneTailBand (rdH true) χ.ω.period.toNat χ.ω.width q₁ 0 (Fin.last χ.ω.width) =
        -(noTailTopEval χ.ω.width (X - C αZ))⁻¹ →
      oneTailBand (rdH false) χ.ω.period.toNat χ.ω.width q₁ 0 (Fin.last χ.ω.width) =
        -(noTailTopEval χ.ω.width (X - C αW))⁻¹ →
      oneTailBand (rdH true) χ.ω.period.toNat χ.ω.width q₀ 0 (Fin.last χ.ω.width) =
        -(noTailTopEval χ.ω.width (X - C αW))⁻¹ →
      oneTailBand (rdF false) χ.ω.period.toNat χ.ω.width q₀ +
          oneTailBand (rdF true) χ.ω.period.toNat χ.ω.width q₀ =
        oneTailBand (rdF false) χ.ω.period.toNat χ.ω.width q₁ +
          oneTailBand (rdF true) χ.ω.period.toNat χ.ω.width q₁ →
      oneTailBand (rdF false) χ.ω.period.toNat χ.ω.width q₀ +
          oneTailBand (rdF true) χ.ω.period.toNat χ.ω.width q₀ +
          (oneTailBand (rdF false) χ.ω.period.toNat χ.ω.width q₁ +
            oneTailBand (rdF true) χ.ω.period.toNat χ.ω.width q₁) =
        F₁ + F₂ + (Z₁ + Z₂) →
      ∀ x : Fin (χ.ω.width + 1),
        (Xw H ((j * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1 ↔
          Xw H ((q₀ * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1) ∧
        (Yw H ((j * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1 ↔
          Yw H ((q₀ * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1) := by
    intro q₀ q₁ hq₀ hq₀M hq₁ hq₁M hc₀ hc₁ hl₁ hl₀ hE1 hS
    have hvals := tts_source_corner_values hχ hW hHH hI hph hTT hF hNF hN hj hjM
    rw [hbf, hbt] at hvals
    have hsf : oneTailBand (rdF false) χ.ω.period.toNat χ.ω.width j 0 (Fin.last χ.ω.width) =
        -(noTailTopEval χ.ω.width (X - C αZ))⁻¹ := by
      rw [← hZv]; simpa using hvals.1
    have hst : oneTailBand (rdF true) χ.ω.period.toNat χ.ω.width j 0 (Fin.last χ.ω.width) =
        -(noTailTopEval χ.ω.width (X - C αZ))⁻¹ := by
      rw [← hZv]; simpa using hvals.2
    have hsj : oneTailBand (rdF false) χ.ω.period.toNat χ.ω.width j +
        oneTailBand (rdF true) χ.ω.period.toNat χ.ω.width j = Z₁ + Z₂ := by
      rw [(hsrc j hj hjM).1, (hsrc j hj hjM).2, hbf, hbt]; simp
    have hlv : oneTailBand (rdH false) χ.ω.period.toNat χ.ω.width q₁ +
        oneTailBand (rdH true) χ.ω.period.toNat χ.ω.width q₀ = F₁ + F₂ := by
      rw [hLm false q₁ hq₁ hq₁M hl₁, hLm true q₀ hq₀ hq₀M hl₀, href]
    have hcore := tts_double_zero_core rdH rdF hN hw0 hpw cutsH cutsF capH capF αZ
      (-(noTailTopEval χ.ω.width (X - C αW))⁻¹) hne hJ hpair hj hjM hq₀ hq₀M hq₁ hq₁M hsf hst hc₀
      hc₁ hl₁ hl₀ hE1 (by
        rw [hsj, hlv, hS]; abel)
    have hTop := (rdH false).top
    have hwin : ∀ k (hk : 0 < k) (hkM : k < span χ.D) (x : Fin (χ.ω.width + 1)),
        (strideWindow (hJ k hk hkM) x ∈ Set.range
            (wholeProperRows (cellProfile (rdH false).diagram).2 (rdH false).top) ↔
          Xw H ((k * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1) ∧
        (strideWindow (hJ k hk hkM) x ∈ Set.range
            (wholeProperCols (cellProfile (rdH false).diagram).2 (rdH false).top) ↔
          Yw H ((k * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1) := by
      intro k hk hkM x
      have hb := hJ k hk hkM
      have hpos : 1 ≤ k * χ.ω.period.toNat + x.val := by
        have := Nat.mul_pos hk (show 0 < χ.ω.period.toNat by omega)
        omega
      have hxl := x.isLt
      exact ⟨proper_row_mem_iff_Xw H hH (rdH false).top (p := k * χ.ω.period.toNat + x.val)
          hpos (by omega) (by omega),
        proper_col_mem_iff_Yw H hH (rdH false).top (p := k * χ.ω.period.toNat + x.val)
          hpos (by omega) (by omega)⟩
    intro x
    exact ⟨(hwin j hj hjM x).1.symm.trans ((hcore x).1.trans (hwin q₀ hq₀ hq₀M x).1),
      (hwin j hj hjM x).2.symm.trans ((hcore x).2.trans (hwin q₀ hq₀ hq₀M x).2)⟩
  -- the two source sums
  have hrfl : ∀ k, 0 < k → k < span χ.D → ordinarySourceLiveBit (rotate χ.D) k =
      ordinarySourceLiveBit χ.D ((span χ.D - k : ℕ) : ℤ) := by
    intro k hk hkM
    rw [ordinary_source_live_bit_reflect hD hI hk hkM, Nat.cast_sub hkM.le]
  have hu := hrfl j₀ hj₀ hj₀M
  have hv := hrfl (span χ.D - j₀) hj₀' hj₀'M
  rw [hsub] at hv
  have hs1 := hsrc j₀ hj₀ hj₀M
  have hs2 := hsrc (span χ.D - j₀) hj₀' hj₀'M
  rw [hv, ← hu] at hs2
  have hSboth : (oneTailBand (rdF false) χ.ω.period.toNat χ.ω.width j₀ +
        oneTailBand (rdF true) χ.ω.period.toNat χ.ω.width j₀ =
      oneTailBand (rdF false) χ.ω.period.toNat χ.ω.width (span χ.D - j₀) +
        oneTailBand (rdF true) χ.ω.period.toNat χ.ω.width (span χ.D - j₀)) ∧
      (oneTailBand (rdF false) χ.ω.period.toNat χ.ω.width j₀ +
        oneTailBand (rdF true) χ.ω.period.toNat χ.ω.width j₀ +
      (oneTailBand (rdF false) χ.ω.period.toNat χ.ω.width (span χ.D - j₀) +
        oneTailBand (rdF true) χ.ω.period.toNat χ.ω.width (span χ.D - j₀)) =
        F₁ + F₂ + (Z₁ + Z₂)) := by
    rw [hs1.1, hs1.2, hs2.1, hs2.2]
    have hge : F₁ + Z₂ = Z₁ + F₂ := by
      have := (sub_eq_sub_iff_add_eq_add.mp hgapeq)
      rw [this]; exact add_comm _ _
    cases hb : ordinarySourceLiveBit χ.D j₀ <;> cases hb' : ordinarySourceLiveBit (rotate χ.D) j₀
    · exact absurd (hb.trans hb'.symm) hAs
    · simp only [Bool.false_eq_true, ite_false, ite_true]
      exact ⟨hge.symm, by abel⟩
    · simp only [Bool.false_eq_true, ite_false, ite_true]
      exact ⟨hge, by abel⟩
    · exact absurd (hb.trans hb'.symm) hAs
  cases σ₀
  · -- the forward reading has the live corner at `j₀`
    have e1 : oneTailBand (rdH true) χ.ω.period.toNat χ.ω.width j₀ 0 (Fin.last χ.ω.width) =
        -(noTailTopEval χ.ω.width (X - C αZ))⁻¹ := by simpa using hothers
    have e2 : oneTailBand (rdH false) χ.ω.period.toNat χ.ω.width (span χ.D - j₀) 0
        (Fin.last χ.ω.width) = -(noTailTopEval χ.ω.width (X - C αZ))⁻¹ := by
      rw [← hrefl1]; exact e1
    have e3 : oneTailBand (rdH true) χ.ω.period.toNat χ.ω.width (span χ.D - j₀) 0
        (Fin.last χ.ω.width) = -(noTailTopEval χ.ω.width (X - C αW))⁻¹ := by
      rw [hrefl2]; exact hσ₀
    exact ⟨span χ.D - j₀, Or.inr rfl, key (span χ.D - j₀) j₀ hj₀' hj₀'M hj₀ hj₀M e2 e1 hσ₀ e3
      hSboth.1.symm ((add_comm _ _).trans hSboth.2)⟩
  · have e1 : oneTailBand (rdH false) χ.ω.period.toNat χ.ω.width j₀ 0 (Fin.last χ.ω.width) =
        -(noTailTopEval χ.ω.width (X - C αZ))⁻¹ := by simpa using hothers
    have e2 : oneTailBand (rdH false) χ.ω.period.toNat χ.ω.width (span χ.D - j₀) 0
        (Fin.last χ.ω.width) = -(noTailTopEval χ.ω.width (X - C αW))⁻¹ := by
      rw [← hrefl1]; exact hσ₀
    have e3 : oneTailBand (rdH true) χ.ω.period.toNat χ.ω.width (span χ.D - j₀) 0
        (Fin.last χ.ω.width) = -(noTailTopEval χ.ω.width (X - C αZ))⁻¹ := by
      rw [hrefl2]; exact e1
    exact ⟨j₀, Or.inl rfl, key j₀ (span χ.D - j₀) hj₀ hj₀M hj₀' hj₀'M e1 e3 e2 hσ₀
      hSboth.1 hSboth.2⟩

end SkewRestorationBash
