/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymHXBuildZm
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSector
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSourceBits
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailCalibration
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailReferenceProducts
import SkewRestorationBash.Exit.TwoTailRibbonOrdinaryAsymAllPins
import SkewRestorationBash.Exit.TwoTailRibbonOrdinaryAsymRoot
import SkewRestorationBash.Exit.TwoTailRibbonOrdinaryAsymSourceBits
import SkewRestorationBash.Exit.TwoTailRibbonOrdinaryAsymSourceTurn
import SkewRestorationBash.Exit.TwoTailRibbonOrdinaryAsymE5Chart

/-!
TODO-COPIED: mechanical TwoTail copy of `Exit/RibbonOrdinaryAsymHXBuildZm.lean` in the nonspanning-zero two-tail sector
(phases `(s,t)` with `s < w`, `0 < t`, bundled as `TwoTailSector`); declarations are renamed with a
`tt_` prefix.
-/

/-!
# The exit's defect and frame conclusion with the mate's own zero references

The common outgoing row of the source is proved; the mate enters through its own zero references
`Zm`, the band equality at its live-bit pins, the pair sum and the outgoing identity.  The weak lift
and the pin words remain as the last hypothesis.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- The defect and frame conclusion of the exit on the composed source, over the mate's own zero
references. -/
theorem tt_hX_of_sources_zm {H : Diagram} {χ : Chart} {s t : ℤ}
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
        (∀ k₀, 0 < k₀ → k₀ < span χ.D →
          readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width false k₀ =
            false →
          readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width true k₀ =
            true →
          Zm false =
            oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width k₀) →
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
  obtain ⟨α, hα⟩ := tt_calibrated_root_exists hχ hW hHH hI hH hEq hph hTT hj hjM hAs
  obtain ⟨r, hr, ZF, hdec⟩ := tt_source_decomposition_poly hχ hW hHH hI hph hTT hF hNF hSrc hj hjM hAs α hα
  choose Zp hZ using tt_source_zero_refs_poly hχ hW hHH hI hph hTT hF hNF hSrc hj hjM hAs ZF _ hdec
  have hm := (ordinary_cornerBits_match hF hH hEq hNF hNH hN hw0 hpw cF cFr cH cHr).congr_source
    (fun σ k hk hkM => hSrc σ k hk hkM)
  obtain ⟨Zm, Zpm, hZm, hsumZ, hOutM, hZm0, hKB, hZ0⟩ := hMate α r ZF hF hα hr hdec
  have hOutS := tt_source_outgoing_common hχ hW hHH hI hph hTT hF hNF hSrc hj hjM hAs α r hr ZF hdec
  obtain ⟨R, X, hfr, hXdec⟩ := frames_of_decomposition_mate hF hH hEq hNF hNH hN hpw α r ZF Zm Zp
    Zpm hZ hZm hsumZ _ _ hm hdec hOutS.symm hOutM
  have hlive := tt_ordinaryLiveCornerValue_all_pins hχ hW hHH hI hH hEq hph hTT hNF hNH
    (fun _ => hSrc) hj hjM hAs α hα
  have hcorner := mate_defect_corner (F := χ.ω.compose χ.D) (M := span χ.D)
    (p := χ.ω.period.toNat) hH hNH α r hr Zm hZm0
    (readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width)
    (fun k hk hkM => by simp [readingCornerBits, cornerBit])
    (fun k hk hkM hne => hlive false k hk hkM hne) X hXdec
  have hinj : Function.Injective (noTailTopEval χ.ω.width) :=
    positiveRawEmbedding.injective.comp (marked_cap_raw_eval_injective (by omega))
  have hr1 : r (Fin.last χ.ω.width) = 1 := hinj (by rw [map_one]; exact hr)
  have hKnown : OrdinaryKnownSitesZeroDefect (span χ.D)
      (readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width) X := by
    intro σ k hk hkM hb
    have h : Zm σ - poleTensor α r =
        Zm σ - eloopBit (readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat
          χ.ω.width σ k) • poleTensor α r + (if σ then -X k else X k) :=
      (hKB σ k hk hkM hb).symm.trans (hXdec σ k hk hkM)
    simp only [eloopBit, hb, if_true, one_smul] at h
    cases σ
    · simpa using h
    · simpa using h
  obtain ⟨hWk, hWd⟩ := hRest α r ZF hF Zm hα hr hdec hsumZ hKB X hXdec hZ0
  exact ⟨α, r, hr, by simp [hr1], R, X, hcorner, hKnown, hWk, fun _ => hfr, hWd⟩

end SkewRestorationBash
