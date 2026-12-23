/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymMateOutgoing
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSector
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSourceBits
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailCalibration
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailReferenceProducts
import SkewRestorationBash.Exit.TwoTailRibbonOrdinaryAsymSourceBits
import SkewRestorationBash.Exit.TwoTailRibbonOrdinaryAsymSourceTurn
import SkewRestorationBash.Exit.TwoTailRibbonOrdinaryAsymWeakLiftMate
import SkewRestorationBash.Exit.TwoTailRibbonOrdinaryAsymE5Chart
import SkewRestorationBash.Exit.TwoTailRibbonOrdinaryAsymPairSumChain
import SkewRestorationBash.Exit.RibbonOrdinaryAsymCreationProduct

/-!
TODO-COPIED: mechanical TwoTail copy of `Exit/RibbonOrdinaryAsymMateOutgoing.lean` in the nonspanning-zero two-tail sector
(phases `(s,t)` with `s < w`, `0 < t`, bundled as `TwoTailSector`); declarations are renamed with a
`tt_` prefix.
-/

/-!
# The pencil identity and the outgoing identity of the mate's zero references

At a pin where one reading of the mate is zero and the other live, the paired comparison of the
marked bands fixes the zero band.  The zero references of the two readings are then half-turn
conjugates in the product gauge, which is that of the source through degree `w`.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- The tensor row of the source decomposition is the last row of the product gauge.
TODO-COPIED from `tt_source_outgoing_common`. -/
theorem tt_source_rho_eq {χ : Chart} {N : ℕ} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hph : χ.ω.IsPhases s t) (hTT : TwoTailSector χ.ω s t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hSrc : SourceCornerBitsAreLive (χ.ω.compose χ.D) χ.D hF hNF χ.ω.period.toNat χ.ω.width
      (span χ.D))
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hAs : ordinarySourceLiveBit χ.D j ≠ ordinarySourceLiveBit (rotate χ.D) j)
    (α : markedCapLowerField χ.ω.width)
    (r : Fin (χ.ω.width + 1) → Polynomial (markedCapLowerField χ.ω.width))
    (hr : (fun i => noTailTopEval χ.ω.width (r i)) (Fin.last χ.ω.width) = 1)
    (ZF : Bool → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField)
    (hdec : OrdinarySourceBandDecomposition hF hNF (span χ.D) χ.ω.period.toNat χ.ω.width
      (poleTensor α r) ZF (sourceBits χ.D)) :
    ∀ k : Fin (χ.ω.width + 1), noTailTopEval χ.ω.width (r k) =
      Shields.convCoeff
        (wholeCreationCoefficients (cellProfile (χ.ω.compose χ.D)).2
          (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false).top)
        (wholeCreationCoefficients (cellProfile (rotate (χ.ω.compose χ.D))).2
          (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true).top) (χ.ω.width - k.val) := by
  have hD : IsConnectedSkew χ.D := hχ.1.1
  have hgrid := ordinary_one_tail_original_grid hχ hW hI (H := χ.ω.compose χ.D) hF rfl
  dsimp only at hgrid
  obtain ⟨hM, hw0, hpw, hSF, -, cF, cFr, -⟩ := hgrid
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := by omega
  obtain ⟨pl, pz, hpl, hpz, hbl, hbz⟩ := source_pins_exist hD hI hSrc hj hjM hAs false
  have hpl0 : 0 < pl ∧ pl < span χ.D := by rcases hpl with h | h <;> omega
  have hpz0 : 0 < pz ∧ pz < span χ.D := by rcases hpz with h | h <;> omega
  have hlive : ordinarySourceLiveBit χ.D pl = true := by
    have := hSrc false pl hpl0.1 hpl0.2
    have h2 : readingCornerBits (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF)
        χ.ω.period.toNat χ.ω.width false pl = true := hbl
    rw [this] at h2
    simpa [sourceBits] using h2
  have hzero : ordinarySourceLiveBit χ.D pz = false := by
    have := hSrc false pz hpz0.1 hpz0.2
    have h2 : readingCornerBits (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF)
        χ.ω.period.toNat χ.ω.width false pz = false := hbz
    rw [this] at h2
    simpa [sourceBits] using h2
  have tb : ∀ k, 0 < k → k < span χ.D →
      ordinarySourceLiveBit (rotate χ.D) ((span χ.D - k : ℕ) : ℕ) =
        ordinarySourceLiveBit χ.D k := by
    intro k hk hkM
    have := turned_bit_eq_forward hD hI (j := span χ.D - k) (by omega) (by omega)
    rw [this, Nat.sub_sub_self hkM.le]
  -- the decomposition at the four pins
  have f1 := (hdec false pl hpl0.1 hpl0.2).1 (by simpa [sourceBits] using hlive)
  have f0 := (hdec false pz hpz0.1 hpz0.2).2 (by simpa [sourceBits] using hzero)
  have t1 := (hdec true (span χ.D - pl) (by omega) (by omega)).1 (by
    simpa [sourceBits] using (tb pl hpl0.1 hpl0.2).trans hlive)
  have t0 := (hdec true (span χ.D - pz) (by omega) (by omega)).2 (by
    simpa [sourceBits] using (tb pz hpz0.1 hpz0.2).trans hzero)
  obtain ⟨hg1, hg1', E1, h1f, h1t⟩ := source_pin_duality hF hNF hN hpw cF cFr hpl0.1 hpl0.2
  obtain ⟨hg0, hg0', E0, h0f, h0t⟩ := source_pin_duality hF hNF hN hpw cF cFr hpz0.1 hpz0.2
  set ga := wholeCreationCoefficients (cellProfile (χ.ω.compose χ.D)).2
    (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false).top with hga
  set ga' := wholeCreationCoefficients (cellProfile (rotate (χ.ω.compose χ.D))).2
    (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true).top with hga'
  have df : normalizedInverse (toeplitzGaugeUnit (χ.ω.width + 1) hg1) E1 -
      normalizedInverse (toeplitzGaugeUnit (χ.ω.width + 1) hg1) E0 = -poleTensor α r := by
    rw [← h1f]
    have : normalizedInverse (toeplitzGaugeUnit (χ.ω.width + 1) hg1) E0 =
        normalizedInverse (toeplitzGaugeUnit (χ.ω.width + 1) hg0) E0 := rfl
    rw [this, ← h0f, f1, ← f0]; abel
  have dt : normalizedInverse (toeplitzGaugeUnit (χ.ω.width + 1) hg1') (wturn E1) -
      normalizedInverse (toeplitzGaugeUnit (χ.ω.width + 1) hg1') (wturn E0) =
      -poleTensor α r := by
    rw [← h1t]
    have : normalizedInverse (toeplitzGaugeUnit (χ.ω.width + 1) hg1') (wturn E0) =
        normalizedInverse (toeplitzGaugeUnit (χ.ω.width + 1) hg0') (wturn E0) := rfl
    rw [this, ← h0t, t1, ← t0]; abel
  have hrel := turn_relation hg1 hg1' E1 E0 _ _ df dt
  set Gf := toeplitzGaugeUnit (χ.ω.width + 1) hg1 with hGf
  set Gt := toeplitzGaugeUnit (χ.ω.width + 1) hg1' with hGt
  have hb : Shields.convCoeff ga ga' 0 = 1 := by simp [Shields.convCoeff, hg1, hg1']
  have hGv : (Gf * Gt).val = Shields.toeplitzLower (Shields.convCoeff ga ga') (χ.ω.width + 1) := by
    rw [Units.val_mul]; exact Shields.toeplitzLower_mul _ _ _
  -- the row `ρ`
  have hχne : noTailTopEval χ.ω.width (Polynomial.X - Polynomial.C α) ≠ 0 := by
    have hinj : Function.Injective (noTailTopEval χ.ω.width) :=
      positiveRawEmbedding.injective.comp (marked_cap_raw_eval_injective (by omega))
    exact (map_ne_zero_iff _ hinj).mpr (Polynomial.X_sub_C_ne_zero α)
  have hPT : poleTensor α r = Matrix.vecMulVec (Pi.single (0 : Fin (χ.ω.width + 1)) (1 : CohField))
      ((noTailTopEval χ.ω.width (Polynomial.X - Polynomial.C α))⁻¹ •
        fun i => noTailTopEval χ.ω.width (r i)) := by
    unfold poleTensor
    ext a b
    simp [Matrix.vecMulVec_apply]
    ring
  rw [hPT] at hrel
  have hy := rank_one_turn_formula _ hb (Gf * Gt) hGv _ hrel
  have hρ : ∀ k : Fin (χ.ω.width + 1),
      noTailTopEval χ.ω.width (r k) = Shields.convCoeff ga ga' (χ.ω.width - k.val) := by
    intro k
    have h := hy k
    simp only [Pi.smul_apply, smul_eq_mul] at h
    have hl : noTailTopEval χ.ω.width (r (Fin.last χ.ω.width)) = 1 := hr
    rw [hl, mul_one] at h
    have h2 : noTailTopEval χ.ω.width (r k) =
        noTailTopEval χ.ω.width (Polynomial.X - Polynomial.C α) *
          ((noTailTopEval χ.ω.width (Polynomial.X - Polynomial.C α))⁻¹ *
            noTailTopEval χ.ω.width (r k)) := by
      rw [← mul_assoc, mul_inv_cancel₀ hχne, one_mul]
    rw [h2, h, ← mul_assoc, mul_inv_cancel₀ hχne, one_mul]
  exact hρ

/-- **The pencil identity.**  At a pin where one reading is zero and the other live, the zero
reference of the zero reading is its band there. -/
theorem tt_zm_pencil_at_pin {χ : Chart} {s t : ℤ} {N : ℕ} {H : Diagram}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hEq : cellSchur (χ.ω.compose χ.D) = cellSchur H) (hph : χ.ω.IsPhases s t) (hTT : TwoTailSector χ.ω s t)
    (hNF : span (χ.ω.compose χ.D) = N + 1) (hNH : span H = N + 1)
    (α : markedCapLowerField χ.ω.width)
    (r : Fin (χ.ω.width + 1) → Polynomial (markedCapLowerField χ.ω.width))
    (ZF Zm : Bool → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField)
    (hF : IsConnectedSkew (χ.ω.compose χ.D))
    (hdec : OrdinarySourceBandDecomposition hF hNF (span χ.D) χ.ω.period.toNat χ.ω.width
      (poleTensor α r) ZF (sourceBits χ.D))
    (hsum : ZeroBitPairSum ZF Zm)
    (hKB : ∀ σ k, 0 < k → k < span χ.D →
      readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width σ k = true →
      oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width k =
        Zm σ - poleTensor α r)
    {k : ℕ} (hk : 0 < k) (hkM : k < span χ.D) :
    (readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width false k = false →
      readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width true k = true →
      Zm false =
        oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width k) ∧
    (readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width false k = true →
      readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width true k = false →
      Zm true =
        oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width k) := by
  obtain ⟨hM, hw0, hpw, hSF, hSH, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hEq
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := by rw [← hNF]; exact hSF
  have hSrc : SourceCornerBitsAreLive (χ.ω.compose χ.D) χ.D hF hNF χ.ω.period.toNat
      χ.ω.width (span χ.D) :=
    tt_sourceCornerBitsAreLive_of_lower hχ hW hHH hI hph hTT hF hNF hN cF cFr
  have hm := (ordinary_cornerBits_match hF hH hEq hNF hNH hN hw0 hpw cF cFr cH cHr).congr_source
    (fun σ k hk hkM => hSrc σ k hk hkM)
  have hcount := hm.count k hk hkM
  have hdecL := hDecF_of_decomposition hdec
  have hpair := ordinary_one_tail_original_band_pair hF hH hEq hNF hNH hN hpw hkM
  have hsF : oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false) χ.ω.period.toNat
        χ.ω.width k +
      oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true) χ.ω.period.toNat
        χ.ω.width k = ZF false + ZF true -
          (eloopBit (readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width
              false k) +
            eloopBit (readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat
              χ.ω.width true k)) • poleTensor α r := by
    rw [hdecL false k hk hkM, hdecL true k hk hkM, hcount, add_smul]
    abel
  have hZsum : Zm false + Zm true = ZF false + ZF true := hsum
  constructor
  · intro h0 h1
    have hlive := hKB true k hk hkM h1
    rw [h0, h1] at hsF
    simp only [eloopBit, Bool.false_eq_true, if_false, if_true, zero_add, one_smul] at hsF
    have e1 : oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width k =
        (oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false) χ.ω.period.toNat
          χ.ω.width k +
        oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true) χ.ω.period.toNat
          χ.ω.width k) -
          oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width k := by
      rw [← hpair]; abel
    rw [e1, hsF, hlive]
    calc Zm false = (ZF false + ZF true) - Zm true := by rw [← hZsum]; abel
      _ = _ := by abel
  · intro h0 h1
    have hlive := hKB false k hk hkM h0
    rw [h0, h1] at hsF
    simp only [eloopBit, Bool.false_eq_true, if_false, if_true, add_zero, one_smul] at hsF
    have e1 : oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width k =
        (oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false) χ.ω.period.toNat
          χ.ω.width k +
        oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true) χ.ω.period.toNat
          χ.ω.width k) -
          oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width k := by
      rw [← hpair]; abel
    rw [e1, hsF, hlive]
    calc Zm true = (ZF false + ZF true) - Zm false := by rw [← hZsum]; abel
      _ = _ := by abel

/-- **The forward outgoing identity of the mate's zero reference.** -/
theorem tt_zm_outgoing_false {χ : Chart} {s t : ℤ} {N : ℕ} {H : Diagram}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hEq : cellSchur (χ.ω.compose χ.D) = cellSchur H) (hph : χ.ω.IsPhases s t) (hTT : TwoTailSector χ.ω s t)
    (hNF : span (χ.ω.compose χ.D) = N + 1) (hNH : span H = N + 1)
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hAs : ordinarySourceLiveBit χ.D j ≠ ordinarySourceLiveBit (rotate χ.D) j)
    (α : markedCapLowerField χ.ω.width)
    (r : Fin (χ.ω.width + 1) → Polynomial (markedCapLowerField χ.ω.width))
    (hr : noTailTopEval χ.ω.width (r (Fin.last χ.ω.width)) = 1)
    (ZF Zm : Bool → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField)
    (hF : IsConnectedSkew (χ.ω.compose χ.D))
    (hdec : OrdinarySourceBandDecomposition hF hNF (span χ.D) χ.ω.period.toNat χ.ω.width
      (poleTensor α r) ZF (sourceBits χ.D))
    (hsum : ZeroBitPairSum ZF Zm)
    (hKB : ∀ σ k, 0 < k → k < span χ.D →
      readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width σ k = true →
      oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width k =
        Zm σ - poleTensor α r) :
    Matrix.vecMulVec (Pi.single (0 : Fin (χ.ω.width + 1)) (1 : CohField))
            (fun i => noTailTopEval χ.ω.width (r i)) *
              ordinaryStrideShift CohField (χ.ω.width + 1) χ.ω.width * Zm false +
            Matrix.vecMulVec (Pi.single (0 : Fin (χ.ω.width + 1)) (1 : CohField))
              (fun i => noTailTopEval χ.ω.width (r i)) * zeroConnection (Zm false) =
          Matrix.vecMulVec (Pi.single (0 : Fin (χ.ω.width + 1)) (1 : CohField))
            (fun i => noTailTopEval χ.ω.width (r i)) *
              ordinaryStrideShift CohField (χ.ω.width + 1) χ.ω.width * ZF false +
            Matrix.vecMulVec (Pi.single (0 : Fin (χ.ω.width + 1)) (1 : CohField))
              (fun i => noTailTopEval χ.ω.width (r i)) * zeroConnection (ZF false) := by
  have hωL : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  obtain ⟨hM, hw0, hpw, hSF, hSH, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hEq
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := by rw [← hNF]; exact hSF
  have hSrc : SourceCornerBitsAreLive (χ.ω.compose χ.D) χ.D hF hNF χ.ω.period.toNat
      χ.ω.width (span χ.D) :=
    tt_sourceCornerBitsAreLive_of_lower hχ hW hHH hI hph hTT hF hNF hN cF cFr
  have hm := (ordinary_cornerBits_match hF hH hEq hNF hNH hN hw0 hpw cF cFr cH cHr).congr_source
    (fun σ k hk hkM => hSrc σ k hk hkM)
  have hreflM := cornerBits_reflect_of_cornerReflection
    (ordinaryCornerReflection_of_grid hH hNH hN hw0 hpw cH cHr)
  have hAs' : sourceBits χ.D false j ≠ sourceBits χ.D true j := by
    simpa [sourceBits] using hAs
  have hneM : readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width false j ≠
      readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width true j := by
    rcases hm j hj hjM with h | h
    · rw [h, h]; exact hAs'
    · rw [h, h]; simpa using hAs'.symm
  obtain ⟨-, ⟨kt, hkt, hktM, hbt, hbt'⟩⟩ := single_live_pins hreflM hj hjM hneM
  have hkf : 0 < span χ.D - kt := by omega
  have hkfM : span χ.D - kt < span χ.D := by omega
  have hb1 : readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width false
      (span χ.D - kt) = true := by rw [← hreflM kt hkt hktM]; exact hbt
  have hb2 : readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width true
      (span χ.D - kt) = false := by
    rw [hreflM (span χ.D - kt) hkf hkfM, show span χ.D - (span χ.D - kt) = kt by omega]
    exact hbt'
  have hp1 := (tt_zm_pencil_at_pin hχ hW hHH hI hH hEq hph hTT hNF hNH α r ZF Zm hF hdec hsum hKB hkt
    hktM).1 hbt' hbt
  have hp2 := (tt_zm_pencil_at_pin hχ hW hHH hI hH hEq hph hTT hNF hNH α r ZF Zm hF hdec hsum hKB hkf
    hkfM).2 hb1 hb2
  -- the half-turn relation of the zero references
  obtain ⟨hg, hg', E, hEf, hEt⟩ := source_pin_duality hH hNH hN hpw cH cHr hkt hktM
  have hZt := turn_relation_single hg hg' E _ _ hEf.symm hEt.symm
  rw [← hp1, ← hp2] at hZt
  set Gf := toeplitzGaugeUnit (χ.ω.width + 1) hg with hGf
  set Gt := toeplitzGaugeUnit (χ.ω.width + 1) hg' with hGt
  -- the product gauge is that of the source through degree `w`
  have hp : 0 < χ.ω.period.toNat := by omega
  have cFp : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) χ.ω.period.toNat := by
    simpa using cF.1 1 one_pos (by omega)
  have cFrp : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) χ.ω.period.toNat := by
    simpa using cFr.1 1 one_pos (by omega)
  have cHp : HasPhysicalSquareCutBefore H χ.ω.period.toNat := by
    simpa using cH.1 1 one_pos (by omega)
  have cHrp : HasPhysicalSquareCutBefore (rotate H) χ.ω.period.toNat := by
    simpa using cHr.1 1 one_pos (by omega)
  have hS2 := creation_product_eq (F := χ.ω.compose χ.D) (H := H) hωL.1 (by
      have h := hχ.1.two_le_period
      have hpZ : (χ.ω.period.toNat : ℤ) = χ.ω.period := hχ.1.2.2.2.period_toNat_cast
      rw [← hpZ]; exact_mod_cast h) hχ.1.1 (by omega) hF hH rfl hEq.symm hNF hNH hpw
    (by have := Nat.le_mul_of_pos_left χ.ω.period.toNat (show 0 < span χ.D by omega); omega)
    cFp cFrp cHp cHrp
  have hρ := tt_source_rho_eq hχ hW hHH hI hph hTT hF hNF hSrc hj hjM hAs α r hr ZF hdec
  set b := Shields.convCoeff
    (wholeCreationCoefficients (cellProfile (χ.ω.compose χ.D)).2
      (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false).top)
    (wholeCreationCoefficients (cellProfile (rotate (χ.ω.compose χ.D))).2
      (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true).top) with hbdef
  have hb0 : b 0 = 1 := by
    calc b 0 = _ := hS2 0 (Nat.zero_le _)
      _ = 1 := by simp [Shields.convCoeff, hg, hg']
  have hGv : (Gf * Gt).val = Shields.toeplitzLower b (χ.ω.width + 1) := by
    rw [Units.val_mul]
    change Shields.toeplitzLower _ _ * Shields.toeplitzLower _ _ = _
    rw [Shields.toeplitzLower_mul]
    ext a c
    simp only [Shields.toeplitzLower_apply]
    split_ifs with hac
    · exact (hS2 (a.val - c.val) (by omega)).symm
    · rfl
  have hw1 : wturn (Gf * Gt).val = (Gf * Gt).val := by rw [hGv]; exact wturn_toeplitz _
  have hw2 := wturn_unit_inv (Gf * Gt) hw1
  have hZf : Zm false = (Gf * Gt)⁻¹.val * wturn (Zm true) * (Gf * Gt).val := by
    have hwt : wturn (Zm true) = (Gf * Gt).val * Zm false * (Gf * Gt)⁻¹.val := by
      rw [hZt, wturn_mul, wturn_mul, wturn_wturn, hw1, hw2]
      simp [Matrix.mul_assoc]
    rw [hwt]
    exact (conj_cancel' (Gf * Gt) _).symm
  have hO1 := outgoing_common_of_duality b hb0 (Gf * Gt) hGv (fun i => noTailTopEval χ.ω.width (r i))
    hρ (Zm false) (Zm true) hZt hZf
  have hOS := tt_source_outgoing_common hχ hW hHH hI hph hTT hF hNF hSrc hj hjM hAs α r hr ZF hdec
  -- combine with the pair sum and the source
  set u := Matrix.vecMulVec (Pi.single (0 : Fin (χ.ω.width + 1)) (1 : CohField))
    (fun i => noTailTopEval χ.ω.width (r i)) with hu
  set S := ordinaryStrideShift CohField (χ.ω.width + 1) χ.ω.width with hS
  have hΦ : ∀ A B : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField,
      u * S * (A + B) + u * zeroConnection (A + B) =
        (u * S * A + u * zeroConnection A) + (u * S * B + u * zeroConnection B) := by
    intro A B
    rw [zeroConnection_add, Matrix.mul_add, Matrix.mul_add]; abel
  have hZsum : Zm false + Zm true = ZF false + ZF true := hsum
  have h2 := hΦ (Zm false) (Zm true)
  rw [hZsum, hΦ (ZF false) (ZF true)] at h2
  have key : ∀ a a' z z' : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField,
      a = a' → z = z' → a + a' = z + z' → z = a := by
    intro a a' z z' h1 h2' h3
    subst h1
    subst h2'
    ext i j
    have h4 := congrFun (congrFun h3 i) j
    simp only [Matrix.add_apply] at h4
    have h5 : (2 : CohField) * z i j = 2 * a i j := by linear_combination -h4
    exact mul_left_cancel₀ two_ne_zero h5
  exact key _ _ _ _ hOS hO1 h2

/-- **The exit's `hX`, with the mate's zero references fully discharged.**  Only the words
conclusion remains in `hRest`. -/
theorem tt_hX_of_sources_zm_final {H : Diagram} {χ : Chart} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hH : IsConnectedSkew H)
    (hEq : cellSchur (χ.ω.compose χ.D) = cellSchur H) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hph : χ.ω.IsPhases s t) (hTT : TwoTailSector χ.ω s t) (hshort : s < χ.ω.widthZ)
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hAs : ordinarySourceLiveBit χ.D j ≠ ordinarySourceLiveBit (rotate χ.D) j)
    {N : ℕ} (hNF : span (χ.ω.compose χ.D) = N + 1) (hNH : span H = N + 1)
    (hRest : ∀ (α : markedCapLowerField χ.ω.width)
      (r : Fin (χ.ω.width + 1) → Polynomial (markedCapLowerField χ.ω.width))
      (ZF : Bool → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField)
      (hF : IsConnectedSkew (χ.ω.compose χ.D))
      (Zm : Bool → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField),
      noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile χ.ω.W).2 →
      noTailTopEval χ.ω.width (r (Fin.last χ.ω.width)) = 1 →
      OrdinarySourceBandDecomposition hF hNF (span χ.D) χ.ω.period.toNat χ.ω.width
        (poleTensor α r) ZF (sourceBits χ.D) →
      ZeroBitPairSum ZF Zm →
      (∀ σ k, 0 < k → k < span χ.D →
        readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width σ k = true →
        oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width k =
          Zm σ - poleTensor α r) →
      ∀ (X : ℕ → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField),
      MateDecomposition (M := span χ.D) (p := χ.ω.period.toNat) hH hNH α r Zm
        (readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width) X →
        ((∀ j, 0 < j → j < span χ.D → ∀ i k : Fin (χ.ω.width + 1), i ≤ k → X j i k = 0) →
          ∀ (U : Diagram) (x y : ℤ), IsConnectedSkew U → span U = χ.ω.width →
            OrdinaryCapCalibratedWords H U (span χ.D) χ.ω.period.toNat χ.ω.width x y →
            OrdinaryPinWords H U (span χ.D) χ.ω.period.toNat χ.ω.width x y)) :
    ∃ (α : markedCapLowerField χ.ω.width)
      (r : Fin (χ.ω.width + 1) → Polynomial (markedCapLowerField χ.ω.width))
      (_ : (fun i => noTailTopEval χ.ω.width (r i)) (Fin.last χ.ω.width) = 1)
      (_ : (fun i => (r i).eval α) (Fin.last χ.ω.width) = 1)
      (R : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField)
      (X : ℕ → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField),
      (∀ k, 0 < k → k < span χ.D → X k 0 (Fin.last χ.ω.width) = 0) ∧
      OrdinaryKnownSitesZeroDefect (span χ.D)
        (readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width) X ∧
      (OrdinaryKnownSitesZeroDefect (span χ.D)
          (readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width) X →
        ∃ X₀ : ℕ → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1))
            (markedCapLowerField χ.ω.width),
          (∀ k, 0 < k → k < span χ.D →
            RemoteMatrixValue (w := χ.ω.width) (noTailTopEval χ.ω.width) α (X k) (X₀ k)) ∧
          Nonempty (RemoteOriginalWeakLift (w := χ.ω.width) (span χ.D)
            (fun k => readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat
                χ.ω.width false k = true ∨
              readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width
                true k = true) X₀ X)) ∧
      (∀ (hF : IsConnectedSkew (χ.ω.compose χ.D)),
        OrdinaryCalibratedPinFrames (M := span χ.D) (p := χ.ω.period.toNat) hF hH hNF hNH
          (noTailTopEval χ.ω.width) α (fun i => noTailTopEval χ.ω.width (r i)) R
          (readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width)
          (sourceBits χ.D) X) ∧
      ((∀ j, 0 < j → j < span χ.D → ∀ i k : Fin (χ.ω.width + 1), i ≤ k → X j i k = 0) →
        ∀ (U : Diagram) (x y : ℤ), IsConnectedSkew U → span U = χ.ω.width →
          OrdinaryCapCalibratedWords H U (span χ.D) χ.ω.period.toNat χ.ω.width x y →
          OrdinaryPinWords H U (span χ.D) χ.ω.period.toNat χ.ω.width x y)   := by
  have hF : IsConnectedSkew (χ.ω.compose χ.D) :=
    SkewAreaInduction.isConnectedSkew_of_isSourceMinimal hχ
  obtain ⟨hM, hw0, hpw, hSF, hSH, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hEq
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := by rw [← hNF]; exact hSF
  have hSrc : ∀ (hF : IsConnectedSkew (χ.ω.compose χ.D)),
      SourceCornerBitsAreLive (χ.ω.compose χ.D) χ.D hF hNF χ.ω.period.toNat χ.ω.width
        (span χ.D) := fun hF' =>
    tt_sourceCornerBitsAreLive_of_lower hχ hW hHH hI hph hTT hF' hNF hN cF cFr
  refine tt_hX_of_sources_zm_words hχ hH hEq hI hW hHH hph hTT hj hjM hAs hNF hNH ?_ hRest
  intro α r ZF hF' hα hr hdec
  obtain ⟨Z0, hKB⟩ := tt_mate_live_band_const hχ hW hHH hI hH hEq hph hTT hNF hNH hSrc hj hjM hAs α hα r
  have hsum := tt_zeroBitPairSum_of_chain hχ hW hHH hI hH hEq hph hTT hshort hNF hNH hj hjM hAs α hα r ZF
    hF' hdec Z0 hKB
  have hZp := tt_source_zero_refs_poly hχ hW hHH hI hph hTT hF' hNF (hSrc hF') hj hjM hAs ZF _ hdec
  have hOutS := tt_source_outgoing_common hχ hW hHH hI hph hTT hF' hNF (hSrc hF') hj hjM hAs α r hr ZF
    hdec
  have hP : ∀ k₀, 0 < k₀ → k₀ < span χ.D →
      readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width false k₀ =
        false →
      readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width true k₀ =
        true →
      Z0 false =
        oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width k₀ :=
    fun k₀ hk hkM hb0 hb1 =>
      (tt_zm_pencil_at_pin hχ hW hHH hI hH hEq hph hTT hNF hNH α r ZF Z0 hF' hdec hsum hKB hk hkM).1
        hb0 hb1
  obtain ⟨Zpm, hpoly⟩ := tt_zm_poly_of_pencil hχ hW hHH hI hH hEq hph hTT hNF hNH hj hjM hAs ZF Z0 hsum
    hP hZp
  have hOf := tt_zm_outgoing_false hχ hW hHH hI hH hEq hph hTT hNF hNH hj hjM hAs α r hr ZF Z0 hF' hdec
    hsum hKB
  exact ⟨Z0, Zpm, hpoly, hsum, outgoing_true_of_false r ZF Z0 hOutS hsum hOf,
    tt_zm_false_corner hχ hW hHH hI hH hEq hph hTT hshort hNF hNH hj hjM hAs α hα r hr Z0 hKB, hKB, hP⟩

end SkewRestorationBash
