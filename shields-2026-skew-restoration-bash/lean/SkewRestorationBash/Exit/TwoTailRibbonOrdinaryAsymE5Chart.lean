/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymE5Chart
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSector
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSourceBits
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailCalibration
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailReferenceProducts
import SkewRestorationBash.Exit.RibbonOrdinaryAsymE5Row
import SkewRestorationBash.Exit.TwoTailRibbonOrdinaryAsymSourceTurn
import SkewRestorationBash.Exit.TwoTailRibbonOrdinaryAsymHXBuild

/-!
TODO-COPIED: mechanical TwoTail copy of `Exit/RibbonOrdinaryAsymE5Chart.lean` in the nonspanning-zero two-tail sector
(phases `(s,t)` with `s < w`, `0 < t`, bundled as `TwoTailSector`); declarations are renamed with a
`tt_` prefix.
-/

/-!
# The common outgoing row of the source

On the composed source in the asymmetric chart, the zero references of the two readings are
half-turn conjugates in the product gauge, and the tensor row is the last row of that gauge.  Hence
the outgoing rows agree.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- The zero references of a decomposition over the polynomial row satisfy the outgoing identity. -/
theorem tt_source_outgoing_common {χ : Chart} {N : ℕ} {s t : ℤ}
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
    OutgoingCommon r ZF := by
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
  -- the zero references
  have e0 : ZF false = oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false)
      χ.ω.period.toNat χ.ω.width pz := f0.symm
  have e1 : ZF true = oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true)
      χ.ω.period.toNat χ.ω.width (span χ.D - pz) := t0.symm
  have hZt := turn_relation_single hg0 hg0' E0 _ _ h0f.symm h0t.symm
  rw [← e0, ← e1] at hZt
  have hw1 : wturn (Gf * Gt).val = (Gf * Gt).val := by rw [hGv]; exact wturn_toeplitz _
  have hw2 := wturn_unit_inv (Gf * Gt) hw1
  have hZf : ZF false = (Gf * Gt)⁻¹.val * wturn (ZF true) * (Gf * Gt).val := by
    have hwt : wturn (ZF true) = (Gf * Gt).val * ZF false * (Gf * Gt)⁻¹.val := by
      rw [hZt, wturn_mul, wturn_mul, wturn_wturn, hw1, hw2]
      simp [Matrix.mul_assoc]
    rw [hwt]
    exact (conj_cancel' (Gf * Gt) _).symm
  exact outgoing_common_of_duality _ hb (Gf * Gt) hGv (fun i => noTailTopEval χ.ω.width (r i)) hρ
    (ZF false) (ZF true) hZt.symm.symm hZf |>.symm.symm

end SkewRestorationBash
