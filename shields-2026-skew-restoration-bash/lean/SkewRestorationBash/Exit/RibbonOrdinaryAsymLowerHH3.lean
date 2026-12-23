/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymLowerHH2
import SkewRestorationBash.Exit.RibbonOrdinaryAsymOutRow
import SkewRestorationBash.Exit.RibbonOrdinaryAsymPaired
import SkewRestorationBash.Exit.RibbonOrdinaryAsymRoot

/-!
# The lower-only HH exit with the calibrated root, tensor row and outgoing row derived

Compared with `ordinary_one_tail_lowerHH_exit_of_chain'`, the calibrated root \(\alpha\), the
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

/-- The actual caps of a diagram and its rotation, their physical cuts, and the omitted seats of
the literal boards of the whole diagram \(U\) of the chart. -/
def OrdinaryAsymReadSetup (H U : Diagram) (w : ℕ) : Prop :=
  ∃ (hU : IsConnectedSkew U) (hUw : span U = w) (_ : 0 < w)
    (A : OneTailActualCap H w) (B : OneTailActualCap (rotate H) w)
    (_ : HasPhysicalSquareCutBefore H (w + 1)) (_ : HasPhysicalSquareCutBefore (rotate H) (w + 1))
    (a b : Fin (w + 1)),
    (OneTailClosedFlags.ofSpan U hU hUw).OmitsRow A.physicalBoard a ∧
    (OneTailClosedFlags.ofSpan (rotate U) (isConnectedSkew_rotate hU)
      (span_rotate.trans hUw)).OmitsRow B.physicalBoard b ∧
    ¬ OrdinaryZeroSpans U (a.val : ℤ) ((w : ℤ) - b.val)

/-- The data a row \(r\) and a matrix \(R\) carry once they come from the two paired readings. -/
def OrdinaryAsymCommonOutgoing {w : ℕ} (α : markedCapLowerField w)
    (r : Fin (w + 1) → (markedCapLowerField w)[X])
    (R : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) : Prop :=
  ∃ Ra Rb : OrdinaryBalancedReading (rawBeforePole w : Matrix (Fin (w + 1)) (Fin (w + 1))
      PhysicalCoframeField) (ordinaryBalancedRaw w α),
    Ra.left = Rb.center ∧ Rb.left = Ra.center ∧
    (∀ n ≤ w, PowerSeries.coeff n (Ra.slope * Rb.slope) = 0) ∧
    (∀ n ≤ w, PowerSeries.coeff n (Rb.slope * Ra.slope) = 0) ∧
    ordinaryCapTurn Rb.live.physicalInverse = Ra.live.physicalInverse ∧
    ordinaryCapTurn Rb.zero.physicalInverse = Ra.zero.physicalInverse ∧
    ordinaryCapTurn Ra.live.physicalInverse = Rb.live.physicalInverse ∧
    ordinaryCapTurn Ra.zero.physicalInverse = Rb.zero.physicalInverse ∧
    Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : CohField))
          (fun i => noTailTopEval w (r i)) *
        ordinaryStrideShift CohField (w + 1) w *
        (Ra.normalized Ra.zero.physicalInverse).map positiveRawEmbedding +
      Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : CohField))
          (fun i => noTailTopEval w (r i)) *
        Shields.toeplitzLower (columnCoefficients
          ((Ra.normalized Ra.zero.physicalInverse).map positiveRawEmbedding *ᵥ
            (Pi.single (Fin.last w) (1 : CohField) : Fin (w + 1) → CohField))) (w + 1) = R ∧
    Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : CohField))
          (fun i => noTailTopEval w (r i)) *
        ordinaryStrideShift CohField (w + 1) w *
        (Rb.normalized Rb.zero.physicalInverse).map positiveRawEmbedding +
      Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : CohField))
          (fun i => noTailTopEval w (r i)) *
        Shields.toeplitzLower (columnCoefficients
          ((Rb.normalized Rb.zero.physicalInverse).map positiveRawEmbedding *ᵥ
            (Pi.single (Fin.last w) (1 : CohField) : Fin (w + 1) → CohField))) (w + 1) = R

/-- A calibrated root, a polynomial tensor row and a common outgoing matrix, from the setup. -/
theorem ordinary_asym_root_row_outgoing {F H : Diagram} {χ : Chart} {s : ℤ}
    (hχ : χ.IsSourceMinimal F) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hEq : cellSchur F = cellSchur H) (hph : χ.ω.IsPhases s 0) (hshort : s < χ.ω.widthZ)
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hAs : ordinarySourceLiveBit χ.D j ≠ ordinarySourceLiveBit (rotate χ.D) j)
    (hSetup : OrdinaryAsymReadSetup H χ.ω.W χ.ω.width) :
    ∃ (α : markedCapLowerField χ.ω.width)
      (r : Fin (χ.ω.width + 1) → (markedCapLowerField χ.ω.width)[X])
      (_ : (fun i => noTailTopEval χ.ω.width (r i)) (Fin.last χ.ω.width) = 1)
      (_ : (fun i => (r i).eval α) (Fin.last χ.ω.width) = 1)
      (R : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField),
      OrdinaryAsymCommonOutgoing α r R := by
  obtain ⟨α, hα⟩ := calibrated_root_exists hχ hW hHH hI hH hEq hph hj hjM hAs
  obtain ⟨hU, hUw, hw, A, B, cH, cHr, a, b, ha, hb, hn⟩ := hSetup
  have hP := paired_readings_exist hχ hW hHH hI hH hEq hph hshort rfl hU hUw hw A B cH cHr a b ha hb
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
theorem ordinary_one_tail_lowerHH_exit_of_chain''
    (hSetup : ∀ (F H : Diagram) (χ : Chart) (s : ℤ), χ.IsSourceMinimal F → IsConnectedSkew H →
      cellSchur F = cellSchur H → SkewRibbonPeriod.interior χ.D = ∅ → χ.ω.W.Nonempty →
      χ.ω.case = .a → χ.ω.IsPhases s 0 → s < χ.ω.widthZ →
      ∀ (j : ℕ), 0 < j → j < span χ.D →
        ordinarySourceLiveBit χ.D j ≠ ordinarySourceLiveBit (rotate χ.D) j →
      OrdinaryAsymReadSetup H χ.ω.W χ.ω.width)
    (hX : ∀ (F H : Diagram) (χ : Chart) (s : ℤ), χ.IsSourceMinimal F → IsConnectedSkew H →
      cellSchur F = cellSchur H → SkewRibbonPeriod.interior χ.D = ∅ → χ.ω.W.Nonempty →
      χ.ω.case = .a → χ.ω.IsPhases s 0 → s < χ.ω.widthZ →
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
    RibbonOrdinaryOneTailLowerHHExit := by
  apply ordinary_one_tail_lowerHH_exit_of_chain'
  intro F H χ s hχ hH hEq hI hW hHH hph hshort j hj hjM hAs N hNF hH' hNH
  obtain ⟨α, r, hr, hr₀, R, hco⟩ := ordinary_asym_root_row_outgoing hχ hW hHH hI hH hEq hph hshort
    hj hjM hAs (hSetup F H χ s hχ hH hEq hI hW hHH hph hshort j hj hjM hAs)
  obtain ⟨X, h⟩ := hX F H χ s hχ hH hEq hI hW hHH hph hshort j hj hjM hAs N hNF hH' hNH α r hr hr₀
    R hco
  exact ⟨α, r, hr, hr₀, R, X, h⟩

end SkewRestorationBash
