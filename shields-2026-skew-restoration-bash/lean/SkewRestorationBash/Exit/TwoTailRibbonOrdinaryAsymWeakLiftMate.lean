/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymWeakLiftMate
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSector
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSourceBits
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailCalibration
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailReferenceProducts
import SkewRestorationBash.Exit.TwoTailRibbonOrdinaryAsymSourceBits
import SkewRestorationBash.Exit.RibbonOrdinaryAsymWeakLiftBuild
import SkewRestorationBash.Exit.RibbonLiveWindowDichotomy
import SkewRestorationBash.Exit.RibbonOrdinaryAsymEmbedRange
import SkewRestorationBash.Exit.TwoTailRibbonOrdinaryAsymHXBuildZm
import SkewRestorationBash.Exit.RibbonOrdinaryAsymCornerRefl
import SkewRestorationBash.Exit.TwoTailRibbonOrdinaryAsymMateLiveIndep
import SkewRestorationBash.Exit.RibbonOrdinaryAsymPairSum

/-!
TODO-COPIED: mechanical TwoTail copy of `Exit/RibbonOrdinaryAsymWeakLiftMate.lean` in the nonspanning-zero two-tail sector
(phases `(s,t)` with `s < w`, `0 < t`, bundled as `TwoTailSector`); declarations are renamed with a
`tt_` prefix.
-/

/-!
# The weak lift of the mate's unknown heads

At a pin of the forward reading of the mate whose window has a zero corner, the window is a
normalized embedded inverse of a board of the physical raw matrix, and the board has a polynomial
inverse over the affine raw matrix.  The boards are indexed by `Fin m`, and the defects of the
unknown pins against one zero reference pin are weakly lifted.
-/

open scoped Matrix BigOperators Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction MarkedInner
open SkewCoframeRigidity.Coframe (CohField)

private theorem submatrix_reindex_mul {n s s' : Type*} [Fintype n] [Fintype s] [Fintype s']
    {K : Type*} [CommRing K] (A : Matrix n n K) (r c : s ↪ n) (e : s' ≃ s) (B : Matrix s s K) :
    A.submatrix (r ∘ e) (c ∘ e) * B.submatrix e e = (A.submatrix r c * B).submatrix e e := by
  rw [← Matrix.submatrix_mul_equiv (A.submatrix r c) B e e e]; rfl

/-- **The exit's `hX`, with the weak lift discharged.**  Only the words conclusion remains in
`hRest`. -/
theorem tt_hX_of_sources_zm_words {H : Diagram} {χ : Chart} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hH : IsConnectedSkew H)
    (hEq : cellSchur (χ.ω.compose χ.D) = cellSchur H) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hph : χ.ω.IsPhases s t) (hTT : TwoTailSector χ.ω s t)
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hAs : ordinarySourceLiveBit χ.D j ≠ ordinarySourceLiveBit (rotate χ.D) j)
    {N : ℕ} (hNF : span (χ.ω.compose χ.D) = N + 1) (hNH : span H = N + 1)
    (hMate : ∀ (α : markedCapLowerField χ.ω.width)
      (r : Fin (χ.ω.width + 1) → Polynomial (markedCapLowerField χ.ω.width))
      (ZF : Bool → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField)
      (hF : IsConnectedSkew (χ.ω.compose χ.D)),
      noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile χ.ω.W).2 →
      noTailTopEval χ.ω.width (r (Fin.last χ.ω.width)) = 1 →
      OrdinarySourceBandDecomposition hF hNF (span χ.D) χ.ω.period.toNat χ.ω.width
        (poleTensor α r) ZF (sourceBits χ.D) →
      ∃ (Zm : Bool → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField)
        (Zpm : Bool → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1))
          (Polynomial (markedCapLowerField χ.ω.width))),
        (∀ σ, Zm σ = (Zpm σ).map (noTailTopEval χ.ω.width)) ∧
        ZeroBitPairSum ZF Zm ∧
        (∀ σ, Matrix.vecMulVec (Pi.single (0 : Fin (χ.ω.width + 1)) (1 : CohField))
            (fun i => noTailTopEval χ.ω.width (r i)) *
              ordinaryStrideShift CohField (χ.ω.width + 1) χ.ω.width * Zm σ +
            Matrix.vecMulVec (Pi.single (0 : Fin (χ.ω.width + 1)) (1 : CohField))
              (fun i => noTailTopEval χ.ω.width (r i)) * zeroConnection (Zm σ) =
          Matrix.vecMulVec (Pi.single (0 : Fin (χ.ω.width + 1)) (1 : CohField))
            (fun i => noTailTopEval χ.ω.width (r i)) *
              ordinaryStrideShift CohField (χ.ω.width + 1) χ.ω.width * ZF false +
            Matrix.vecMulVec (Pi.single (0 : Fin (χ.ω.width + 1)) (1 : CohField))
              (fun i => noTailTopEval χ.ω.width (r i)) * zeroConnection (ZF false)) ∧
        Zm false 0 (Fin.last χ.ω.width) = 0 ∧
        (∀ σ k, 0 < k → k < span χ.D →
          readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width σ k = true →
          oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width k =
            Zm σ - poleTensor α r) ∧
        (∀ k₀, 0 < k₀ → k₀ < span χ.D →
          readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width false k₀ =
            false →
          readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width true k₀ =
            true →
          Zm false =
            oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width k₀))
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
          OrdinaryPinWords H U (span χ.D) χ.ω.period.toNat χ.ω.width x y) := by
  have hF : IsConnectedSkew (χ.ω.compose χ.D) :=
    SkewAreaInduction.isConnectedSkew_of_isSourceMinimal hχ
  have hgrid := ordinary_one_tail_original_grid hχ hW hI hH hEq
  dsimp only at hgrid
  obtain ⟨hM, hw0, hpw, hSF, hSH, cF, cFr, cH, cHr⟩ := hgrid
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := by omega
  have hSrc : SourceCornerBitsAreLive (χ.ω.compose χ.D) χ.D hF hNF χ.ω.period.toNat
      χ.ω.width (span χ.D) :=
    tt_sourceCornerBitsAreLive_of_lower hχ hW hHH hI hph hTT hF hNF hN cF cFr
  have hm := (ordinary_cornerBits_match hF hH hEq hNF hNH hN hw0 hpw cF cFr cH cHr).congr_source
    (fun σ k hk hkM => hSrc σ k hk hkM)
  have hAs' : sourceBits χ.D false j ≠ sourceBits χ.D true j := by
    simpa [sourceBits] using hAs
  obtain ⟨k₀, hk₀, hk₀M, hb₀, hbt₀⟩ := exists_zero_bit_pin
    (ordinaryCornerReflection_of_grid hH hNH hN hw0 hpw cH cHr) hm hj hjM hAs'
  refine tt_hX_of_sources_zm hχ hH hEq hI hW hHH hph hTT hj hjM hAs hNF hNH hMate ?_
  intro α r ZF hF' Zm hα hr hdec hsum hKB X hMD hZ0
  refine ⟨fun hKn => ?_, hRest α r ZF hF' Zm hα hr hdec hsum hKB X hMD⟩
  exact weak_lift_of_mate_decomp (by omega) hpw hH hNH hN cH
    (by simpa using cH.2 0 (by omega)) α r Zm X hMD hKn hk₀ hk₀M hb₀ (hZ0 k₀ hk₀ hk₀M hb₀ hbt₀)

/-- **The live band of each reading of the mate is one matrix.**  Every pin whose corner bit is
true in a reading carries the same band there, so the live band of the reading is a single matrix
`Lm σ`, and `Zm σ = Lm σ + poleTensor α r` satisfies the live-bit band equation. -/
theorem tt_mate_live_band_const {χ : Chart} {N : ℕ} {s t : ℤ} {H : Diagram}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hEq : cellSchur (χ.ω.compose χ.D) = cellSchur H) (hph : χ.ω.IsPhases s t) (hTT : TwoTailSector χ.ω s t)
    (hNF : span (χ.ω.compose χ.D) = N + 1) (hNH : span H = N + 1)
    (hSrc : ∀ (hF : IsConnectedSkew (χ.ω.compose χ.D)),
      SourceCornerBitsAreLive (χ.ω.compose χ.D) χ.D hF hNF χ.ω.period.toNat χ.ω.width
        (span χ.D))
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hAs : ordinarySourceLiveBit χ.D j ≠ ordinarySourceLiveBit (rotate χ.D) j)
    (α : markedCapLowerField χ.ω.width)
    (hα : noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile χ.ω.W).2)
    (r : Fin (χ.ω.width + 1) → Polynomial (markedCapLowerField χ.ω.width)) :
    ∃ Zm : Bool → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField,
      ∀ σ k, 0 < k → k < span χ.D →
        readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width σ k = true →
        oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width k =
          Zm σ - poleTensor α r := by
  classical
  let Lm : Bool → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField := fun σ =>
    if h : ∃ k, 0 < k ∧ k < span χ.D ∧
        readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width σ k = true
    then oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width h.choose
    else 0
  refine ⟨fun σ => Lm σ + poleTensor α r, fun σ k hk hkM hb => ?_⟩
  have hex : ∃ k, 0 < k ∧ k < span χ.D ∧
      readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width σ k = true :=
    ⟨k, hk, hkM, hb⟩
  have hne : ∀ k', readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width
      σ k' = true →
      oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width k' 0
        (Fin.last χ.ω.width) ≠ 0 := by
    intro k' h
    unfold readingCornerBits cornerBit at h
    simpa using h
  have hc := hex.choose_spec
  have := tt_mate_live_band_indep hχ hW hHH hI hH hEq hph hTT hNF hNH hSrc hj hjM hAs α hα σ
    hk hkM hc.1 hc.2.1 (hne k hb) (hne _ hc.2.2)
  simp only [Lm, dif_pos hex]
  rw [this]; abel

end SkewRestorationBash
