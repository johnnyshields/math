/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymCorner
import SkewRestorationBash.Exit.RibbonOrdinaryAsymAllocation
import SkewRestorationBash.OrdinaryRemoteComplete

/-!
# The ordinary one-tail chain with its unbuilt inputs named

The chart of the specified mate in the ordinary one-tail case with an asymmetric pair follows from
the remote return on the original marked grid, then from the pin words.  The derived steps are
proved here; each input that has no producer in the tree is a named hypothesis whose comment says
where it would come from.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing
open SkewCoframeRigidity.Coframe (CohField)
open SkewAreaInduction (isConnectedSkew_of_isSourceMinimal)

/-- The source's reading bits at the coarse steps: forward and turned. -/
noncomputable def sourceBits (D : Diagram) : Bool → ℕ → Bool :=
  fun σ j => ordinarySourceLiveBit (if σ then rotate D else D) j

/-- The source's asymmetric pair gives a nonzero signed source allocation. -/
theorem sourceBits_asymmetric {D : Diagram} {j : ℕ}
    (h : ordinarySourceLiveBit D j ≠ ordinarySourceLiveBit (rotate D) j) :
    eloopSignedBit (sourceBits D) j ≠ 0 := by
  unfold eloopSignedBit sourceBits
  simp only [Bool.false_eq_true, ite_false, ite_true]
  cases h1 : ordinarySourceLiveBit D j <;> cases h2 : ordinarySourceLiveBit (rotate D) j <;>
    simp_all [eloopBit]

/-- The ordinary one-tail chart of the specified mate, from an asymmetric reflected pair, with every
input that is not yet derived from the original as a named hypothesis. -/
theorem ordinary_one_tail_chart_of_asymmetric {F H : Diagram} {χ : Chart} {w : ℕ}
    {L : Type*} [Field L]
    (hχ : χ.IsSourceMinimal F) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hEq : cellSchur F = cellSchur H) {s : ℤ} (hph : χ.ω.IsPhases s 0)
    (hshort : s < χ.ω.widthZ) {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hAs : ordinarySourceLiveBit χ.D j ≠ ordinarySourceLiveBit (rotate χ.D) j)
    (hw : χ.ω.width = w)
    -- the pole embedding and the tensor of the calibrated frames
    (e : L[X] →+* CohField) (he : Function.Injective e) (α : L)
    (ρ : Fin (w + 1) → CohField) (ρ₀ : Fin (w + 1) → L)
    (hρ : ρ (Fin.last w) = 1) (hρ₀ : ρ₀ (Fin.last w) = 1) (R : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    -- the mate's bit allocation and the defect
    (b : Bool → ℕ → Bool) (X : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    -- source of the mate's allocation: the top-corner dichotomy at each pin, with the corner
    -- identified with the bit
    (hBits : OrdinaryBitPairsMatch (span χ.D) b (sourceBits χ.D))
    -- the mate's own bits are reflected by the stride reflection: reflection of `rotate H` at `k`
    -- against `H` at `M - k`
    (hMateRefl : ∀ k, 0 < k → k < span χ.D → b true k = b false (span χ.D - k))
    -- the remote pole value of the tensor
    (hU : RemoteMatrixValue (w := w) e α (Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) 1) ρ)
      (Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) 1) ρ₀))
    -- the corner of the defect at every interior pin: the corner of a bit-zero source band is the
    -- corner of the zero reference, and `ordinary_one_tail_original_top_inventory` transports it
    (hCornerLink : OrdinaryBitPairsMatch (span χ.D) b (sourceBits χ.D) →
      ∀ k, 0 < k → k < span χ.D → X k 0 (Fin.last w) = 0)
    -- the weak-board data at the pole: `ordinary_remote_actual_weak_lift` from the known-site
    -- zero defect, the zero reference of `remote_zero_value_of_cap`, and the band decomposition
    (hKnown : OrdinaryKnownSitesZeroDefect (span χ.D) b X)
    (hWeakOfKnown : OrdinaryKnownSitesZeroDefect (span χ.D) b X →
      ∃ X₀ : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) L,
        (∀ k, 0 < k → k < span χ.D → RemoteMatrixValue (w := w) e α (X k) (X₀ k)) ∧
        Nonempty (RemoteOriginalWeakLift (w := w) (span χ.D)
          (fun k => b false k = true ∨ b true k = true) X₀ X))
    -- the calibrated native edge frames over the mate's and the source's bands
    (hFrames : ∀ (hF : IsConnectedSkew F) (N : ℕ) (hNF : span F = N + 1) (hNH : span H = N + 1),
      OrdinaryCalibratedPinFrames (M := span χ.D) (p := χ.ω.period.toNat) hF hH hNF hNH e α ρ R b
        (sourceBits χ.D) X)
    -- from a vanishing northeast defect to the words of the mate at the interior pins
    (hWords : (∀ j, 0 < j → j < span χ.D → ∀ i k : Fin (w + 1), i ≤ k → X j i k = 0) →
      ∀ (U : Diagram) (x y : ℤ), IsConnectedSkew U → span U = χ.ω.width →
        OrdinaryCapCalibratedWords H U (span χ.D) χ.ω.period.toNat χ.ω.width x y →
        OrdinaryPinWords H U (span χ.D) χ.ω.period.toNat χ.ω.width x y) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H := by
  subst hw
  have hF : IsConnectedSkew F := isConnectedSkew_of_isSourceMinimal hχ
  have hgrid := ordinary_one_tail_original_grid hχ hW hI hH hEq
  dsimp only at hgrid
  obtain ⟨hM, hw0, hp, hSF, hSH, cF, cFr, cH, cHr⟩ := hgrid
  have hspan := span_pos hF
  obtain ⟨N, hN⟩ : ∃ N, span F = N + 1 := ⟨span F - 1, by omega⟩
  have hNH : span H = N + 1 := by omega
  have hN' : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := by omega
  have hCount := hBits.count
  have hAsb : eloopSignedBit b j ≠ 0 :=
    (hBits.asymmetric_iff hj hjM).mpr (sourceBits_asymmetric hAs)
  have hReflect := mate_signed_odd_of_bit_reflection hMateRefl
  obtain ⟨X₀, hValues, ⟨hWeak⟩⟩ := hWeakOfKnown hKnown
  have hUpper := ordinary_remote_return_of_calibrated_frames (M := span χ.D)
    (p := χ.ω.period.toNat) (a := j) hF hH hEq hN hNH hN' hp cF cFr cH cHr e he α b
    (sourceBits χ.D) X₀ X ρ ρ₀ hρ hρ₀ R (hFrames hF N hN hNH) hU hValues (hCornerLink hBits) hj hjM
    hAsb hReflect hCount hWeak
  exact ordinary_one_tail_chart_of_pin_words hχ hW hHH hI hH hEq hph hshort hj hjM hAs
    (hWords hUpper)

end SkewRestorationBash
