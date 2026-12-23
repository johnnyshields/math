/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymHXBuild
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSector
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSourceBits
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailCalibration
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailReferenceProducts
import SkewRestorationBash.Exit.TwoTailRibbonOrdinaryAsymRoot
import SkewRestorationBash.Exit.TwoTailRibbonOrdinaryAsymSourceBits
import SkewRestorationBash.Exit.RibbonOrdinaryAsymFramesBuild
import SkewRestorationBash.Exit.TwoTailRibbonOrdinaryAsymSourceTurn
import SkewRestorationBash.Exit.TwoTailRibbonOrdinaryAsymAllPins
import SkewRestorationBash.Exit.TwoTailRibbonOrdinaryAsymLowerHH5

/-!
TODO-COPIED: mechanical TwoTail copy of `Exit/RibbonOrdinaryAsymHXBuild.lean` in the nonspanning-zero two-tail sector
(phases `(s,t)` with `s < w`, `0 < t`, bundled as `TwoTailSector`); declarations are renamed with a
`tt_` prefix.
-/

/-!
# The exit's defect and frame conclusion from the source data

The calibrated root, the polynomial tensor row, the calibrated frames and the corner defect, on the
composed source in the asymmetric chart.  The remaining inputs are the common outgoing row, and the
three conclusions that need the mate's live boards.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- The zero reference of the forward source has zero corner. -/
theorem tt_source_ZF_corner {χ : Chart} {N : ℕ} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hph : χ.ω.IsPhases s t) (hTT : TwoTailSector χ.ω s t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hSrc : SourceCornerBitsAreLive (χ.ω.compose χ.D) χ.D hF hNF χ.ω.period.toNat χ.ω.width
      (span χ.D))
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hAs : ordinarySourceLiveBit χ.D j ≠ ordinarySourceLiveBit (rotate χ.D) j)
    (ZF : Bool → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField)
    (U : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField)
    (hdec : OrdinarySourceBandDecomposition hF hNF (span χ.D) χ.ω.period.toNat χ.ω.width U ZF
      (sourceBits χ.D)) :
    ZF false 0 (Fin.last χ.ω.width) = 0 := by
  have hD : IsConnectedSkew χ.D := hχ.1.1
  have hgrid := ordinary_one_tail_original_grid hχ hW hI (H := χ.ω.compose χ.D) hF rfl
  dsimp only at hgrid
  obtain ⟨hM, hw0, hpw, hSF, -, cF, cFr, -⟩ := hgrid
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := by omega
  obtain ⟨pl, pz, hpl, hpz, hbl, hbz⟩ := source_pins_exist hD hI hSrc hj hjM hAs false
  have hpz0 : 0 < pz ∧ pz < span χ.D := by rcases hpz with h | h <;> omega
  have hzero : ordinarySourceLiveBit χ.D pz = false := by
    have := hSrc false pz hpz0.1 hpz0.2
    have h2 : readingCornerBits (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF)
        χ.ω.period.toNat χ.ω.width false pz = false := hbz
    rw [this] at h2
    simpa [sourceBits] using h2
  have hzc := tt_source_zero_pin_corner hχ hW hHH hI hph hTT hF hNF hN cF cFr hpz0.1 hpz0.2 hzero
  have e0 := (hdec false pz hpz0.1 hpz0.2).2 (by simpa [sourceBits] using hzero)
  rw [← e0]
  exact hzc

section Main

variable {w : ℕ}

end Main

/-- The defect and frame conclusion of the exit on the composed source, modulo the common outgoing
row (`hE5`) and the three conclusions about the mate's live boards (`hRest`). -/
theorem tt_hX_of_sources {H : Diagram} {χ : Chart} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hH : IsConnectedSkew H)
    (hEq : cellSchur (χ.ω.compose χ.D) = cellSchur H) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hph : χ.ω.IsPhases s t) (hTT : TwoTailSector χ.ω s t)
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hAs : ordinarySourceLiveBit χ.D j ≠ ordinarySourceLiveBit (rotate χ.D) j)
    {N : ℕ} (hNF : span (χ.ω.compose χ.D) = N + 1) (hNH : span H = N + 1)
    (hE5 : ∀ (α : markedCapLowerField χ.ω.width)
      (r : Fin (χ.ω.width + 1) → Polynomial (markedCapLowerField χ.ω.width))
      (ZF : Bool → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField)
      (hF : IsConnectedSkew (χ.ω.compose χ.D)),
      OrdinarySourceBandDecomposition hF hNF (span χ.D) χ.ω.period.toNat χ.ω.width
        (poleTensor α r) ZF (sourceBits χ.D) → OutgoingCommon r ZF)
    (hRest : ∀ (α : markedCapLowerField χ.ω.width)
      (r : Fin (χ.ω.width + 1) → Polynomial (markedCapLowerField χ.ω.width))
      (ZF : Bool → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField)
      (X : ℕ → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField)
      (hF : IsConnectedSkew (χ.ω.compose χ.D)),
      OrdinarySourceBandDecomposition hF hNF (span χ.D) χ.ω.period.toNat χ.ω.width
        (poleTensor α r) ZF (sourceBits χ.D) →
      MateDecomposition (M := span χ.D) (p := χ.ω.period.toNat) hH hNH α r ZF
        (readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width) X →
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
  have hF : IsConnectedSkew (χ.ω.compose χ.D) := SkewAreaInduction.isConnectedSkew_of_isSourceMinimal hχ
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
  obtain ⟨R, X, hfr, hXdec⟩ := frames_of_decomposition hF hH hEq hNF hNH hN hpw α r ZF Zp hZ
    _ _ hm hdec (hE5 α r ZF hF hdec)
  have hZ0 := tt_source_ZF_corner hχ hW hHH hI hph hTT hF hNF hSrc hj hjM hAs ZF _ hdec
  have hlive := tt_ordinaryLiveCornerValue_all_pins hχ hW hHH hI hH hEq hph hTT hNF hNH
    (fun _ => hSrc) hj hjM hAs α hα
  have hcorner := mate_defect_corner (F := χ.ω.compose χ.D) (M := span χ.D)
    (p := χ.ω.period.toNat) hH hNH α r hr ZF hZ0
    (readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width)
    (fun k hk hkM => by simp [readingCornerBits, cornerBit])
    (fun k hk hkM hne => hlive false k hk hkM hne) X hXdec
  have hinj : Function.Injective (noTailTopEval χ.ω.width) :=
    positiveRawEmbedding.injective.comp (marked_cap_raw_eval_injective (by omega))
  have hr1 : r (Fin.last χ.ω.width) = 1 := hinj (by rw [map_one]; exact hr)
  obtain ⟨hK, hWk, hWd⟩ := hRest α r ZF X hF hdec hXdec
  exact ⟨α, r, hr, by simp [hr1], R, X, hcorner, hK, hWk, fun _ => hfr, hWd⟩

end SkewRestorationBash
