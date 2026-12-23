/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymTurnDuality
import SkewRestorationBash.Exit.RibbonOrdinaryAsymSourceDiff
import SkewRestorationBash.Exit.RibbonOrdinaryAsymSourceDecAssemble
import SkewRestorationBash.Exit.RibbonOrdinaryAsymSourcePins
import SkewRestorationBash.Exit.RibbonOrdinaryAsymSourceRow
import SkewRestorationBash.Exit.RibbonOrdinaryAsymZeroPoly

/-!
# The rows of the two readings of the source agree

The window of the turned source at `M - k` is the half-turn of the window of the source at `k`, in
the product gauge.  Consequently the row-zero gaps of the two readings coincide.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod
open SkewCoframeRigidity.Coframe (CohField)

/-- The pin `k` of the source and the pin `M - k` of the turned source share one embedded board. -/
theorem source_pin_duality {F : Diagram} {N M p w : ℕ} (hF : IsConnectedSkew F)
    (hNF : span F = N + 1) (hN : N + 1 = M * p + w) (hpw : w < p)
    (cF : OrdinaryRibbonGridCuts F M p w) (cFr : OrdinaryRibbonGridCuts (rotate F) M p w)
    {k : ℕ} (hk : 0 < k) (hkM : k < M) :
    ∃ (hg : wholeCreationCoefficients (cellProfile F).2
        (oneTailOriginalRead F hF hNF false).top 0 = 1)
      (hg' : wholeCreationCoefficients (cellProfile (rotate F)).2
        (oneTailOriginalRead F hF hNF true).top 0 = 1)
      (E : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField),
      oneTailBand (oneTailOriginalRead F hF hNF false) p w k =
        normalizedInverse (toeplitzGaugeUnit (w + 1) hg) E ∧
      oneTailBand (oneTailOriginalRead F hF hNF true) p w (M - k) =
        normalizedInverse (toeplitzGaugeUnit (w + 1) hg') (wturn E) := by
  have hfit : ∀ j, j < M → j * p + (w + 1) ≤ N + 1 := by
    intro j hj
    have hMul := Nat.mul_le_mul_right p (show j + 1 ≤ M by omega)
    rw [Nat.add_mul, one_mul] at hMul
    omega
  have hkM' : M - k < M := by omega
  have hk' : 0 < M - k := by omega
  have hsum : (M - k) * p + k * p + w = N + 1 := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hkM.le]; omega
  have hp0 : 0 < p := by omega
  have hkp : 1 ≤ k * p := Nat.mul_pos hk hp0
  have hkp' : 1 ≤ (M - k) * p := Nat.mul_pos hk' hp0
  have hTop : (cellProfile F).2.xi 0 = ((N + 1 : ℕ) : ℤ) := (oneTailOriginalRead F hF hNF false).top
  have hTopR : (cellProfile (rotate F)).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (oneTailOriginalRead F hF hNF true).top
  have cut1 : HasPhysicalSquareCutBefore F (k * p + (w + 1)) := by
    have := cF.2 k hkM; rwa [← Nat.add_assoc]
  have cut1' : HasPhysicalSquareCutBefore (rotate F) ((M - k) * p + (w + 1)) := by
    have := cFr.2 (M - k) hkM'; rwa [← Nat.add_assoc]
  obtain ⟨hg, hg', E, h1, h2⟩ := window_turn_duality F hF hTop hTopR (t := k * p)
    (t' := (M - k) * p) (w := w) hkp hkp' (hfit k hkM) (hfit (M - k) hkM') hsum
    (cF.1 k hk hkM.le) cut1 (cFr.1 (M - k) hk' hkM'.le) cut1'
  refine ⟨hg, hg', E, ?_, ?_⟩
  · rw [show oneTailBand (oneTailOriginalRead F hF hNF false) p w k =
        (emptyRibbonPhysicalQ F hTop).submatrix (strideWindow (hfit k hkM))
          (strideWindow (hfit k hkM)) from dite_eq_left (hfit k hkM)]
    exact h1
  · rw [show oneTailBand (oneTailOriginalRead F hF hNF true) p w (M - k) =
        (emptyRibbonPhysicalQ (rotate F) hTopR).submatrix (strideWindow (hfit (M - k) hkM'))
          (strideWindow (hfit (M - k) hkM')) from dite_eq_left (hfit (M - k) hkM')]
    exact h2

/-- Both readings of the source have the same row-zero gap, at mirror pins. -/
theorem source_rows_eq {χ : Chart} {N : ℕ} {s : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hph : χ.ω.IsPhases s 0)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    {k₁ k₀ : ℕ} (hk₁ : 0 < k₁) (hk₁M : k₁ < span χ.D) (hk₀ : 0 < k₀) (hk₀M : k₀ < span χ.D)
    (hlive : ordinarySourceLiveBit χ.D k₁ = true) (hzero : ordinarySourceLiveBit χ.D k₀ = false) :
    ∃ y : Fin (χ.ω.width + 1) → CohField,
      oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false) χ.ω.period.toNat
          χ.ω.width k₁ =
        oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false) χ.ω.period.toNat
          χ.ω.width k₀ - Matrix.vecMulVec (Pi.single (0 : Fin (χ.ω.width + 1)) (1 : CohField)) y ∧
      oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true) χ.ω.period.toNat
          χ.ω.width (span χ.D - k₁) =
        oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true) χ.ω.period.toNat
          χ.ω.width (span χ.D - k₀) -
          Matrix.vecMulVec (Pi.single (0 : Fin (χ.ω.width + 1)) (1 : CohField)) y := by
  have hD : IsConnectedSkew χ.D := hχ.1.1
  have hgrid := ordinary_one_tail_original_grid hχ hW hI (H := χ.ω.compose χ.D) hF rfl
  dsimp only at hgrid
  obtain ⟨hM, hw0, hpw, hSF, -, cF, cFr, -⟩ := hgrid
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := by omega
  have hXs := (source_zero_live_window hχ hW hHH hI hph hF hNF hk₁ hk₁M hk₀ hk₀M hlive hzero).1
  obtain ⟨yf, hf⟩ := source_band_diff_forward hχ hW hHH hI hph hF hNF hk₁ hk₁M hk₀ hk₀M hlive hzero
  have tb : ∀ k, 0 < k → k < span χ.D →
      ordinarySourceLiveBit (rotate χ.D) ((span χ.D - k : ℕ) : ℕ) =
        ordinarySourceLiveBit χ.D k := by
    intro k hk hkM
    have := turned_bit_eq_forward hD hI (j := span χ.D - k) (by omega) (by omega)
    rw [this, Nat.sub_sub_self hkM.le]
  obtain ⟨yt, ht⟩ := source_band_diff_turned hχ hW hHH hI hph hF hNF hXs (k₁ := span χ.D - k₁)
    (k₀ := span χ.D - k₀) (by omega) (by omega) (by omega) (by omega)
    (by rw [tb k₁ hk₁ hk₁M]; exact hlive) (by rw [tb k₀ hk₀ hk₀M]; exact hzero)
  obtain ⟨hg1, hg1', E1, h1f, h1t⟩ := source_pin_duality hF hNF hN hpw cF cFr hk₁ hk₁M
  obtain ⟨hg0, hg0', E0, h0f, h0t⟩ := source_pin_duality hF hNF hN hpw cF cFr hk₀ hk₀M
  have df : normalizedInverse (toeplitzGaugeUnit (χ.ω.width + 1) hg1) E1 -
      normalizedInverse (toeplitzGaugeUnit (χ.ω.width + 1) hg1) E0 =
      -Matrix.vecMulVec (Pi.single (0 : Fin (χ.ω.width + 1)) (1 : CohField)) yf := by
    rw [← h1f]
    have : normalizedInverse (toeplitzGaugeUnit (χ.ω.width + 1) hg1) E0 =
        normalizedInverse (toeplitzGaugeUnit (χ.ω.width + 1) hg0) E0 := rfl
    rw [this, ← h0f, hf]; abel
  have dt : normalizedInverse (toeplitzGaugeUnit (χ.ω.width + 1) hg1') (wturn E1) -
      normalizedInverse (toeplitzGaugeUnit (χ.ω.width + 1) hg1') (wturn E0) =
      -Matrix.vecMulVec (Pi.single (0 : Fin (χ.ω.width + 1)) (1 : CohField)) yt := by
    rw [← h1t]
    have : normalizedInverse (toeplitzGaugeUnit (χ.ω.width + 1) hg1') (wturn E0) =
        normalizedInverse (toeplitzGaugeUnit (χ.ω.width + 1) hg0') (wturn E0) := rfl
    rw [this, ← h0t, ht]; abel
  have hrel := turn_relation hg1 hg1' E1 E0 _ _ df dt
  set ga := wholeCreationCoefficients (cellProfile (χ.ω.compose χ.D)).2
    (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false).top with hga
  set ga' := wholeCreationCoefficients (cellProfile (rotate (χ.ω.compose χ.D))).2
    (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true).top with hga'
  have hb : Shields.convCoeff ga ga' 0 = 1 := by
    simp [Shields.convCoeff, hg1, hg1']
  have hGv : (toeplitzGaugeUnit (χ.ω.width + 1) hg1 * toeplitzGaugeUnit (χ.ω.width + 1) hg1').val =
      Shields.toeplitzLower (Shields.convCoeff ga ga') (χ.ω.width + 1) := by
    rw [Units.val_mul]
    exact Shields.toeplitzLower_mul _ _ _
  have hy := rank_one_turn_eq _ hb _ hGv yf yt hrel
  refine ⟨yf, hf, ?_⟩
  rw [ht, ← hy]

/-- The source band decomposition of the asymmetric case, with one row `y` for both readings. -/
theorem source_decomposition_of_asym {χ : Chart} {N : ℕ} {s : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hph : χ.ω.IsPhases s 0)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hSrc : SourceCornerBitsAreLive (χ.ω.compose χ.D) χ.D hF hNF χ.ω.period.toNat χ.ω.width
      (span χ.D))
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hAs : ordinarySourceLiveBit χ.D j ≠ ordinarySourceLiveBit (rotate χ.D) j) :
    ∃ y : Fin (χ.ω.width + 1) → CohField,
      ∃ ZF : Bool → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField,
        OrdinarySourceBandDecomposition hF hNF (span χ.D) χ.ω.period.toNat χ.ω.width
          (Matrix.vecMulVec (Pi.single (0 : Fin (χ.ω.width + 1)) (1 : CohField)) y) ZF
          (sourceBits χ.D) := by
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
  obtain ⟨y, hf, ht⟩ := source_rows_eq hχ hW hHH hI hph hF hNF hpl0.1 hpl0.2 hpz0.1 hpz0.2
    hlive hzero
  have tb : ∀ k, 0 < k → k < span χ.D →
      ordinarySourceLiveBit (rotate χ.D) ((span χ.D - k : ℕ) : ℕ) =
        ordinarySourceLiveBit χ.D k := by
    intro k hk hkM
    have := turned_bit_eq_forward hD hI (j := span χ.D - k) (by omega) (by omega)
    rw [this, Nat.sub_sub_self hkM.le]
  refine ⟨y, ?_⟩
  exact sourceBandDecomposition_of_pins hχ hW hHH hI hph hF hNF hN cF cFr _ (fun σ => by
    cases σ
    · exact ⟨pz, pl, hpz0.1, hpz0.2, hpl0.1, hpl0.2, by simpa [sourceBits] using hzero,
        by simpa [sourceBits] using hlive, hf⟩
    · refine ⟨span χ.D - pz, span χ.D - pl, by omega, by omega, by omega, by omega, ?_, ?_, ht⟩
      · simpa [sourceBits] using (tb pz hpz0.1 hpz0.2).trans hzero
      · simpa [sourceBits] using (tb pl hpl0.1 hpl0.2).trans hlive)

/-- The source band decomposition over the polynomial tensor row of the frames. -/
theorem source_decomposition_poly {χ : Chart} {N : ℕ} {s : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hph : χ.ω.IsPhases s 0)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hSrc : SourceCornerBitsAreLive (χ.ω.compose χ.D) χ.D hF hNF χ.ω.period.toNat χ.ω.width
      (span χ.D))
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hAs : ordinarySourceLiveBit χ.D j ≠ ordinarySourceLiveBit (rotate χ.D) j)
    (α : markedCapLowerField χ.ω.width)
    (hα : noTailTopEval χ.ω.width (Polynomial.X - Polynomial.C α) =
      noTailPanelMonic (cellProfile χ.ω.W).2) :
    ∃ r : Fin (χ.ω.width + 1) → Polynomial (markedCapLowerField χ.ω.width),
      (fun i => noTailTopEval χ.ω.width (r i)) (Fin.last χ.ω.width) = 1 ∧
      ∃ ZF : Bool → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField,
        OrdinarySourceBandDecomposition hF hNF (span χ.D) χ.ω.period.toNat χ.ω.width
          ((noTailTopEval χ.ω.width (Polynomial.X - Polynomial.C α))⁻¹ •
            Matrix.vecMulVec (Pi.single (0 : Fin (χ.ω.width + 1)) (1 : CohField))
              (fun i => noTailTopEval χ.ω.width (r i))) ZF (sourceBits χ.D) := by
  have hD : IsConnectedSkew χ.D := hχ.1.1
  obtain ⟨y, ZF, hdec⟩ := source_decomposition_of_asym hχ hW hHH hI hph hF hNF hSrc hj hjM hAs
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
  obtain ⟨r, hr, hrow⟩ := source_row_poly_forward hχ hW hHH hI hph hF hNF hpl0.1 hpl0.2 hpz0.1
    hpz0.2 hlive hzero α hα
  refine ⟨r, hr, ZF, ?_⟩
  have h1 := (hdec false pl hpl0.1 hpl0.2).1 (by simpa [sourceBits] using hlive)
  have h0 := (hdec false pz hpz0.1 hpz0.2).2 (by simpa [sourceBits] using hzero)
  have hU : Matrix.vecMulVec (Pi.single (0 : Fin (χ.ω.width + 1)) (1 : CohField)) y =
      (noTailTopEval χ.ω.width (Polynomial.X - Polynomial.C α))⁻¹ •
        Matrix.vecMulVec (Pi.single (0 : Fin (χ.ω.width + 1)) (1 : CohField))
          (fun i => noTailTopEval χ.ω.width (r i)) := by
    have e1 : ZF false - Matrix.vecMulVec (Pi.single (0 : Fin (χ.ω.width + 1)) (1 : CohField)) y =
        ZF false - (noTailTopEval χ.ω.width (Polynomial.X - Polynomial.C α))⁻¹ •
          Matrix.vecMulVec (Pi.single (0 : Fin (χ.ω.width + 1)) (1 : CohField))
            (fun i => noTailTopEval χ.ω.width (r i)) := by
      rw [← h1, hrow, h0]
    exact sub_right_injective e1
  rw [← hU]
  exact hdec

/-- The zero references of the source decomposition are polynomial matrices over the lower field. -/
theorem source_zero_refs_poly {χ : Chart} {N : ℕ} {s : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hph : χ.ω.IsPhases s 0)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hSrc : SourceCornerBitsAreLive (χ.ω.compose χ.D) χ.D hF hNF χ.ω.period.toNat χ.ω.width
      (span χ.D))
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hAs : ordinarySourceLiveBit χ.D j ≠ ordinarySourceLiveBit (rotate χ.D) j)
    (ZF : Bool → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField)
    (U : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField)
    (hdec : OrdinarySourceBandDecomposition hF hNF (span χ.D) χ.ω.period.toNat χ.ω.width U ZF
      (sourceBits χ.D)) :
    ∀ σ : Bool, ∃ Zp : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1))
        (Polynomial (markedCapLowerField χ.ω.width)), ZF σ = Zp.map (noTailTopEval χ.ω.width) := by
  have hD : IsConnectedSkew χ.D := hχ.1.1
  have hFr : IsConnectedSkew (rotate (χ.ω.compose χ.D)) := isConnectedSkew_rotate hF
  have hgrid := ordinary_one_tail_original_grid hχ hW hI (H := χ.ω.compose χ.D) hF rfl
  dsimp only at hgrid
  obtain ⟨hM, hw0, hpw, hSF, -, cF, cFr, -⟩ := hgrid
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := by omega
  have hM0 : 0 < span χ.D := by omega
  obtain ⟨pl, pz, hpl, hpz, hbl, hbz⟩ := source_pins_exist hD hI hSrc hj hjM hAs false
  have hpz0 : 0 < pz ∧ pz < span χ.D := by rcases hpz with h | h <;> omega
  have hzero : ordinarySourceLiveBit χ.D pz = false := by
    have := hSrc false pz hpz0.1 hpz0.2
    have h2 : readingCornerBits (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF)
        χ.ω.period.toNat χ.ω.width false pz = false := hbz
    rw [this] at h2
    simpa [sourceBits] using h2
  have hzc := source_zero_pin_corner hχ hW hHH hI hph hF hNF hN cF hpz0.1 hpz0.2 hzero
  have hcap : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cF.2 0 hM0
  have hcapr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cFr.2 0 hM0
  obtain ⟨Zp, hZp⟩ := band_poly_of_zero_corner hw0 hpw hF hNF hN cF hcap hpz0.1 hpz0.2 hzc
  have e0 := (hdec false pz hpz0.1 hpz0.2).2 (by simpa [sourceBits] using hzero)
  have tb : ordinarySourceLiveBit (rotate χ.D) ((span χ.D - pz : ℕ) : ℕ) = false := by
    have := turned_bit_eq_forward hD hI (j := span χ.D - pz) (by omega) (by omega)
    rw [this, Nat.sub_sub_self hpz0.2.le]; exact hzero
  have hzct : oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true)
      χ.ω.period.toNat χ.ω.width (span χ.D - pz) 0 (Fin.last χ.ω.width) = 0 := by
    have := hSrc true (span χ.D - pz) (by omega) (by omega)
    have h2 : cornerBit (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true)
        χ.ω.period.toNat χ.ω.width (span χ.D - pz) = false := by
      have h3 : readingCornerBits (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF)
          χ.ω.period.toNat χ.ω.width true (span χ.D - pz) = false := by
        rw [this]; simpa [sourceBits] using tb
      exact h3
    unfold cornerBit at h2
    simpa using h2
  obtain ⟨Zq, hZq⟩ := band_poly_of_zero_corner (H := rotate (χ.ω.compose χ.D)) hw0 hpw hFr
    (span_rotate.trans hNF) hN cFr hcapr (j := span χ.D - pz) (by omega) (by omega) hzct
  have e1 := (hdec true (span χ.D - pz) (by omega) (by omega)).2 (by
    simpa [sourceBits] using tb)
  intro σ
  cases σ
  · exact ⟨Zp, by rw [← e0, hZp]⟩
  · exact ⟨Zq, by rw [← e1]; exact hZq⟩

end SkewRestorationBash
