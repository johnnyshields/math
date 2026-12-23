/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymLowerHH4
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSector
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSourceBits
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailCalibration
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailReferenceProducts
import SkewRestorationBash.Exit.TwoTailRibbonOrdinaryAsymLowerHH2
import SkewRestorationBash.Exit.TwoTailRibbonOrdinaryAsymPaired
import SkewRestorationBash.Exit.TwoTailRibbonOrdinaryAsymRoot
import SkewRestorationBash.Exit.TwoTailRibbonOrdinaryOneTailAssembly
import SkewRestorationBash.Exit.TwoTailRibbonOrdinaryAsymLowerHH3
import SkewRestorationBash.OrdinaryOneTailBootstrap

/-!
TODO-COPIED: mechanical TwoTail copy of `Exit/RibbonOrdinaryAsymLowerHH4.lean` in the nonspanning-zero two-tail sector
(phases `(s,t)` with `s < w`, `0 < t`, bundled as `TwoTailSector`); declarations are renamed with a
`tt_` prefix.
-/

/-!
# The lower-only HH exit with the contact data derived

The actual caps of the mate and its rotation, the omitted seats of the literal boards of the
whole diagram and the nonspanning zero reference come from the original calibrated caps, and the
physical cuts from the original grid.  What remains is the defect and frame conclusion `hX`.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing
open SkewAreaInduction (PhysicalCoframeField)
open SkewCoframeRigidity.Coframe (CohField)

/-- The calibrated root, tensor row and outgoing matrix, with the contact data derived. -/
theorem tt_ordinary_asym_root_row_outgoing' {F H : Diagram} {χ : Chart} {s t : ℤ}
    (hχ : χ.IsSourceMinimal F) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hEq : cellSchur F = cellSchur H) (hph : χ.ω.IsPhases s t) (hTT : TwoTailSector χ.ω s t) (hshort : s < χ.ω.widthZ)
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hAs : ordinarySourceLiveBit χ.D j ≠ ordinarySourceLiveBit (rotate χ.D) j) :
    ∃ (α : markedCapLowerField χ.ω.width)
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
  exact ⟨α, r, h1, h2, R, Ra, Rb, hL, hL', hq, hq', htL, htZ, htL', htZ', hRa, hRb⟩

/-- The lower-only HH exit: only the defect and frame conclusion `hX` remains. -/
theorem tt_ordinary_one_tail_lowerHH_exit_of_chain'''
    (hX : ∀ (F H : Diagram) (χ : Chart) (s t : ℤ), χ.IsSourceMinimal F → IsConnectedSkew H →
      cellSchur F = cellSchur H → SkewRibbonPeriod.interior χ.D = ∅ → χ.ω.W.Nonempty →
      χ.ω.case = .a → χ.ω.IsPhases s t → TwoTailSector χ.ω s t →
      ∀ (j : ℕ), 0 < j → j < span χ.D →
        ordinarySourceLiveBit χ.D j ≠ ordinarySourceLiveBit (rotate χ.D) j →
      ∀ (N : ℕ) (hNF : span F = N + 1) (hH : IsConnectedSkew H) (hNH : span H = N + 1)
        (α : markedCapLowerField χ.ω.width)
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
          (∀ (hF : IsConnectedSkew F),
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
  obtain ⟨α, r, hr, hr₀, R, hco⟩ := tt_ordinary_asym_root_row_outgoing' hχ hW hHH hI hH hEq hph hTT hshort
    hj hjM hAs
  obtain ⟨X, h⟩ := hX F H χ s t hχ hH hEq hI hW hHH hph hTT j hj hjM hAs N hNF hH' hNH α r hr hr₀
    R hco
  exact ⟨α, r, hr, hr₀, R, X, h⟩

end SkewRestorationBash
