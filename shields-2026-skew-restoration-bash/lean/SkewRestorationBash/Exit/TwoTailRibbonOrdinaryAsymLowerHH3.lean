/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymLowerHH3
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSector
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSourceBits
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailCalibration
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailReferenceProducts
import SkewRestorationBash.Exit.TwoTailRibbonOrdinaryOneTailAssembly
import SkewRestorationBash.Exit.TwoTailRibbonOrdinaryAsymLowerHH2
import SkewRestorationBash.Exit.RibbonOrdinaryAsymOutRow
import SkewRestorationBash.Exit.TwoTailRibbonOrdinaryAsymPaired
import SkewRestorationBash.Exit.TwoTailRibbonOrdinaryAsymRoot

/-!
TODO-COPIED: mechanical TwoTail copy of `Exit/RibbonOrdinaryAsymLowerHH3.lean` in the nonspanning-zero two-tail sector
(phases `(s,t)` with `s < w`, `0 < t`, bundled as `TwoTailSector`); declarations are renamed with a
`tt_` prefix.
-/

/-!
# The lower-only HH exit with the calibrated root, tensor row and outgoing row derived

Compared with `tt_ordinary_one_tail_lowerHH_exit_of_chain'`, the calibrated root \(\alpha\), the
polynomial row \(r\) of the tensor and the common outgoing matrix \(R\) are produced from the paired
native readings.  What remains as hypotheses is

* `OrdinaryAsymReadSetup`: the two actual caps, their physical cuts and the omitted seats of the
  literal boards, which are the contact data of the original chart; and
* the bundle of the defect and frame conclusions at the produced \(\alpha, r, R\), which rests on
  the known-site zero defect and the source decomposition of the band.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing
open SkewAreaInduction (PhysicalCoframeField)
open SkewCoframeRigidity.Coframe (CohField)

/-- A calibrated root, a polynomial tensor row and a common outgoing matrix, from the setup. -/
theorem tt_ordinary_asym_root_row_outgoing {F H : Diagram} {χ : Chart} {s t : ℤ}
    (hχ : χ.IsSourceMinimal F) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hEq : cellSchur F = cellSchur H) (hph : χ.ω.IsPhases s t) (hTT : TwoTailSector χ.ω s t) (hshort : s < χ.ω.widthZ)
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hAs : ordinarySourceLiveBit χ.D j ≠ ordinarySourceLiveBit (rotate χ.D) j)
    (hSetup : OrdinaryAsymReadSetup H χ.ω.W χ.ω.width) :
    ∃ (α : markedCapLowerField χ.ω.width)
      (r : Fin (χ.ω.width + 1) → (markedCapLowerField χ.ω.width)[X])
      (_ : (fun i => noTailTopEval χ.ω.width (r i)) (Fin.last χ.ω.width) = 1)
      (_ : (fun i => (r i).eval α) (Fin.last χ.ω.width) = 1)
      (R : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField),
      OrdinaryAsymCommonOutgoing α r R := by
  obtain ⟨α, hα⟩ := tt_calibrated_root_exists hχ hW hHH hI hH hEq hph hTT hj hjM hAs
  obtain ⟨hU, hUw, hw, A, B, cH, cHr, a, b, ha, hb, hn⟩ := hSetup
  have hP := tt_paired_readings_exist hχ hW hHH hI hH hEq hph hTT hshort rfl hU hUw hw A B cH cHr a b ha hb
    hn α hα
  obtain ⟨Ra, Rb, hP⟩ := hP
  obtain ⟨-, -, hL, hP⟩ := hP
  obtain ⟨hL', hP⟩ := hP
  obtain ⟨hq, hP⟩ := hP
  obtain ⟨hq', hP⟩ := hP
  obtain ⟨htL, hP⟩ := hP
  obtain ⟨htZ, hP⟩ := hP
  obtain ⟨htL', hP⟩ := hP
  obtain ⟨htZ', hcA, hsA, hcB, hsB⟩ := hP
  obtain ⟨r, R, h1, h2, hRa, hRb⟩ := paired_outgoing_exists hw α Ra Rb hL hL' htL htZ htL' htZ'
    hq hq' hcA hsA hcB hsB
  exact ⟨α, r, h1, h2, R, Ra, Rb, hL, hL', hq, hq', htL, htZ, htL', htZ', hRa, hRb⟩

/-- The lower-only HH exit.  `hSetup` supplies the contact data of the original chart, and `hX`
the defect and frame conclusions at the root, row and outgoing matrix produced above. -/
theorem tt_ordinary_one_tail_lowerHH_exit_of_chain''
    (hSetup : ∀ (F H : Diagram) (χ : Chart) (s t : ℤ), χ.IsSourceMinimal F → IsConnectedSkew H →
      cellSchur F = cellSchur H → SkewRibbonPeriod.interior χ.D = ∅ → χ.ω.W.Nonempty →
      χ.ω.case = .a → χ.ω.IsPhases s t → TwoTailSector χ.ω s t →
      ∀ (j : ℕ), 0 < j → j < span χ.D →
        ordinarySourceLiveBit χ.D j ≠ ordinarySourceLiveBit (rotate χ.D) j →
      OrdinaryAsymReadSetup H χ.ω.W χ.ω.width)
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
  obtain ⟨α, r, hr, hr₀, R, hco⟩ := tt_ordinary_asym_root_row_outgoing hχ hW hHH hI hH hEq hph hTT hshort
    hj hjM hAs (hSetup F H χ s t hχ hH hEq hI hW hHH hph hTT j hj hjM hAs)
  obtain ⟨X, h⟩ := hX F H χ s t hχ hH hEq hI hW hHH hph hTT j hj hjM hAs N hNF hH' hNH α r hr hr₀
    R hco
  exact ⟨α, r, hr, hr₀, R, X, h⟩

end SkewRestorationBash
