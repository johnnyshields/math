/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymLowerHH5
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSector
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSourceBits
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailCalibration
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailReferenceProducts
import SkewRestorationBash.Exit.TwoTailRibbonOrdinaryAsymLowerHH2
import SkewRestorationBash.Exit.TwoTailRibbonOrdinaryAsymPaired
import SkewRestorationBash.Exit.TwoTailRibbonOrdinaryAsymRoot
import SkewRestorationBash.Exit.TwoTailRibbonOrdinaryOneTailAssembly
import SkewRestorationBash.Exit.TwoTailRibbonOrdinaryAsymLowerHH4

/-!
TODO-COPIED: mechanical TwoTail copy of `Exit/RibbonOrdinaryAsymLowerHH5.lean` in the nonspanning-zero two-tail sector
(phases `(s,t)` with `s < w`, `0 < t`, bundled as `TwoTailSector`); declarations are renamed with a
`tt_` prefix.
-/

/-!
# The lower-only HH exit on the composed source

The root row outgoing theorem, now also returning the pole equation, and the exit with the chain
statement asked only for the composed source `ω.compose D`: a translate of it has the same bands.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing
open SkewAreaInduction (PhysicalCoframeField)
open SkewCoframeRigidity.Coframe (CohField)
open SkewGluing.MarkedInner

/-- The root row outgoing theorem, with the pole equation returned. -/
theorem tt_ordinary_asym_root_row_outgoing'' {F H : Diagram} {χ : Chart} {s t : ℤ}
    (hχ : χ.IsSourceMinimal F) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hEq : cellSchur F = cellSchur H) (hph : χ.ω.IsPhases s t) (hTT : TwoTailSector χ.ω s t) (hshort : s < χ.ω.widthZ)
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hAs : ordinarySourceLiveBit χ.D j ≠ ordinarySourceLiveBit (rotate χ.D) j) :
    ∃ (α : markedCapLowerField χ.ω.width)
      (_ : noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile χ.ω.W).2)
      (r : Fin (χ.ω.width + 1) → (markedCapLowerField χ.ω.width)[X])
      (_ : (fun i => noTailTopEval χ.ω.width (r i)) (Fin.last χ.ω.width) = 1)
      (_ : (fun i => (r i).eval α) (Fin.last χ.ω.width) = 1)
      (R : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField),
      OrdinaryAsymCommonOutgoing α r R := by
  obtain ⟨α, hα⟩ := tt_calibrated_root_exists hχ hW hHH hI hH hEq hph hTT hj hjM hAs
  obtain ⟨hM, hw, hp, -, -, -, -, cH, cHr⟩ := ordinary_one_tail_original_grid hχ hW hI hH hEq
  obtain ⟨A, B, U, hU, hUw, a, b, ha, hb, hMark, -, -, -, -, -, hn, -, -⟩ :=
    two_tail_calibrated_original_caps hχ hW hHH hI hH hEq hph hshort hTT.2.1 hTT.2.2 hj hjM hAs
  have hWc : IsConnectedSkew χ.ω.W := (show χ.ω.IsLegalNonempty from
    ⟨hχ.1.2.2.2, hW⟩).nonemptyMark.2.1
  have hα' : noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile U).2 :=
    hα.trans (ordinary_one_tail_monic_of_whole hWc hU hMark)
  have hc : HasPhysicalSquareCutBefore H (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cH.2 0 (by omega)
  have hcr : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cHr.2 0 (by omega)
  obtain ⟨Ra, Rb, -, -, hL, hL', hq, hq', htL, htZ, htL', htZ', hcA, hsA, hcB, hsB⟩ :=
    tt_paired_readings_exist hχ hW hHH hI hH hEq hph hTT hshort rfl hU hUw hw A B hc hcr a b ha hb hn
      α hα'
  obtain ⟨r, R, h1, h2, hRa, hRb⟩ := paired_outgoing_exists hw α Ra Rb hL hL' htL htZ htL' htZ'
    hq hq' hcA hsA hcB hsB
  exact ⟨α, hα, r, h1, h2, R, Ra, Rb, hL, hL', hq, hq', htL, htZ, htL', htZ', hRa, hRb⟩

/-- The lower-only HH exit: `hX` is asked only for the composed source, with the pole equation. -/
theorem tt_ordinary_one_tail_lowerHH_exit_of_chain_compose
    (hX : ∀ (H : Diagram) (χ : Chart) (s t : ℤ), χ.IsSourceMinimal (χ.ω.compose χ.D) →
      IsConnectedSkew H → cellSchur (χ.ω.compose χ.D) = cellSchur H →
      SkewRibbonPeriod.interior χ.D = ∅ → χ.ω.W.Nonempty →
      χ.ω.case = .a → χ.ω.IsPhases s t → TwoTailSector χ.ω s t →
      ∀ (j : ℕ), 0 < j → j < span χ.D →
        ordinarySourceLiveBit χ.D j ≠ ordinarySourceLiveBit (rotate χ.D) j →
      ∀ (N : ℕ) (hNF : span (χ.ω.compose χ.D) = N + 1) (hH : IsConnectedSkew H)
        (hNH : span H = N + 1)
        (α : markedCapLowerField χ.ω.width)
        (_ : noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile χ.ω.W).2)
        (r : Fin (χ.ω.width + 1) → (markedCapLowerField χ.ω.width)[X])
        (_ : (fun i => noTailTopEval χ.ω.width (r i)) (Fin.last χ.ω.width) = 1)
        (_ : (fun i => (r i).eval α) (Fin.last χ.ω.width) = 1)
        (R : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField),
        OrdinaryAsymCommonOutgoing α r R →
        ∃ (X : ℕ → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField),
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
              OrdinaryPinWords H U (span χ.D) χ.ω.period.toNat χ.ω.width x y)) :
    tt_RibbonOrdinaryOneTailLowerHHExit := by
  apply tt_ordinary_one_tail_lowerHH_exit_of_chain'
  intro F H χ s t hχ hH hEq hI hW hHH hph hTT j hj hjM hAs N hNF hH' hNH
  have hshort := hTT.1
  obtain ⟨v, hv⟩ := hχ.2.1
  have ht : F = translate v (χ.ω.compose χ.D) := hv
  have hχ₀ : χ.IsSourceMinimal (χ.ω.compose χ.D) :=
    (Chart.isSourceMinimal_translate_iff χ (χ.ω.compose χ.D) v).mp (by rwa [← ht])
  have hF₀ : IsConnectedSkew (χ.ω.compose χ.D) := SkewAreaInduction.isConnectedSkew_of_isSourceMinimal hχ₀
  subst ht
  have hEq₀ : cellSchur (χ.ω.compose χ.D) = cellSchur H := by
    rwa [cellSchur_translate] at hEq
  have hNF₀ : span (χ.ω.compose χ.D) = N + 1 := by
    rwa [span_translate] at hNF
  obtain ⟨α, hα, r, hr, hr₀, R, hco⟩ := tt_ordinary_asym_root_row_outgoing'' hχ hW hHH hI hH hEq hph hTT
    hshort hj hjM hAs
  obtain ⟨X, h1, h2, h3, h4, h5⟩ := hX H χ s t hχ₀ hH hEq₀ hI hW hHH hph hTT j hj hjM hAs N hNF₀
    hH' hNH α hα r hr hr₀ R hco
  refine ⟨α, r, hr, hr₀, R, X, h1, h2, h3, fun hF => ?_, h5⟩
  obtain ⟨A, AF, c1, c2, c3, c4⟩ := h4 hF₀
  exact ⟨A, AF, c1, c2, c3, fun σ k hk hkM =>
    (oneTailBand_translate hF₀ v hF hNF₀ hNF σ _ _ k).trans (c4 σ k hk hkM)⟩

/-- The lower-only HH exit with the root, the tensor row and the outgoing matrix chosen by `hX`
from the source data, on the composed source. -/
theorem tt_ordinary_one_tail_lowerHH_exit_of_chain_free
    (hX : ∀ (H : Diagram) (χ : Chart) (s t : ℤ), χ.IsSourceMinimal (χ.ω.compose χ.D) →
      IsConnectedSkew H → cellSchur (χ.ω.compose χ.D) = cellSchur H →
      SkewRibbonPeriod.interior χ.D = ∅ → χ.ω.W.Nonempty →
      χ.ω.case = .a → χ.ω.IsPhases s t → TwoTailSector χ.ω s t →
      ∀ (j : ℕ), 0 < j → j < span χ.D →
        ordinarySourceLiveBit χ.D j ≠ ordinarySourceLiveBit (rotate χ.D) j →
      ∀ (N : ℕ) (hNF : span (χ.ω.compose χ.D) = N + 1) (hH : IsConnectedSkew H)
        (hNH : span H = N + 1),
        ∃ (α : markedCapLowerField χ.ω.width)
          (r : Fin (χ.ω.width + 1) → (markedCapLowerField χ.ω.width)[X])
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
              OrdinaryPinWords H U (span χ.D) χ.ω.period.toNat χ.ω.width x y)) :
    tt_RibbonOrdinaryOneTailLowerHHExit := by
  apply tt_ordinary_one_tail_lowerHH_exit_of_chain'
  intro F H χ s t hχ hH hEq hI hW hHH hph hTT j hj hjM hAs N hNF hH' hNH
  have hshort := hTT.1
  obtain ⟨v, hv⟩ := hχ.2.1
  have ht : F = translate v (χ.ω.compose χ.D) := hv
  have hχ₀ : χ.IsSourceMinimal (χ.ω.compose χ.D) :=
    (Chart.isSourceMinimal_translate_iff χ (χ.ω.compose χ.D) v).mp (by rwa [← ht])
  have hF₀ : IsConnectedSkew (χ.ω.compose χ.D) := SkewAreaInduction.isConnectedSkew_of_isSourceMinimal hχ₀
  subst ht
  have hEq₀ : cellSchur (χ.ω.compose χ.D) = cellSchur H := by
    rwa [cellSchur_translate] at hEq
  have hNF₀ : span (χ.ω.compose χ.D) = N + 1 := by
    rwa [span_translate] at hNF
  obtain ⟨α, r, hr, hr₀, R, X, h1, h2, h3, h4, h5⟩ := hX H χ s t hχ₀ hH hEq₀ hI hW hHH hph hTT j hj
    hjM hAs N hNF₀ hH' hNH
  refine ⟨α, r, hr, hr₀, R, X, h1, h2, h3, fun hF => ?_, h5⟩
  obtain ⟨A, AF, c1, c2, c3, c4⟩ := h4 hF₀
  exact ⟨A, AF, c1, c2, c3, fun σ k hk hkM =>
    (oneTailBand_translate hF₀ v hF hNF₀ hNF σ _ _ k).trans (c4 σ k hk hkM)⟩

end SkewRestorationBash
