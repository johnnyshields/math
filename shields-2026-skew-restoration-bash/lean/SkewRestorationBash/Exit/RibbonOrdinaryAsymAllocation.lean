/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymOutgoing
import SkewRestorationBash.Exit.RibbonOrdinaryAsymReflect
import SkewRestorationBash.OrdinaryBalancedCalibration
import SkewAreaInduction.HalfBand

/-!
# The mate's bit allocation and the regularity of the zero reference

The mate's allocation \(b\) is, at every interior step, the source's pair of bits in the same or
in the opposite order.  This gives the count and the asymmetry, and the oddness of the mate's
signed allocation follows from the reflection of its own bits.  The regularity of the normalized
nonspanning zero reference at the pole is stated as a proposition.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohField)
open SkewAreaInduction (PhysicalCoframeField)

/-- At every interior step the mate's bit pair is the source's, in the same or the opposite
order. -/
def OrdinaryBitPairsMatch (M : ℕ) (b bF : Bool → ℕ → Bool) : Prop :=
  ∀ k, 0 < k → k < M → (∀ σ, b σ k = bF σ k) ∨ (∀ σ, b σ k = bF (!σ) k)

/-- Matching bit pairs have the source's pair counts. -/
theorem OrdinaryBitPairsMatch.count {M : ℕ} {b bF : Bool → ℕ → Bool}
    (h : OrdinaryBitPairsMatch M b bF) :
    ∀ k, 0 < k → k < M →
      eloopBit (b false k) + eloopBit (b true k) =
        eloopBit (bF false k) + eloopBit (bF true k) := by
  intro k hk hkM
  rcases h k hk hkM with h | h
  · rw [h false, h true]
  · rw [h false, h true]
    simp only [Bool.not_false, Bool.not_true]
    ring

/-- Matching bit pairs are asymmetric exactly where the source's are. -/
theorem OrdinaryBitPairsMatch.asymmetric_iff {M : ℕ} {b bF : Bool → ℕ → Bool}
    (h : OrdinaryBitPairsMatch M b bF) {k : ℕ} (hk : 0 < k) (hkM : k < M) :
    eloopSignedBit b k ≠ 0 ↔ eloopSignedBit bF k ≠ 0 := by
  unfold eloopSignedBit
  rcases h k hk hkM with h | h
  · rw [h false, h true]
  · rw [h false, h true]
    simp only [Bool.not_false, Bool.not_true]
    constructor <;> intro hne heq <;> apply hne <;> linear_combination -heq

/-- If the mate's bits are reflected by the stride reflection, its signed allocation is odd. -/
theorem mate_signed_odd_of_bit_reflection {M : ℕ} {b : Bool → ℕ → Bool}
    (hrefl : ∀ k, 0 < k → k < M → b true k = b false (M - k)) :
    ∀ t, 0 < t → t < M → eloopSignedBit b (M - t) = -eloopSignedBit b t := by
  intro t ht htM
  have h1 := hrefl t ht htM
  have h2 := hrefl (M - t) (by omega) (by omega)
  have e : M - (M - t) = t := by omega
  rw [e] at h2
  unfold eloopSignedBit
  rw [h1, h2]
  ring

section Zero

variable {w : ℕ}
local notation "Kp" => PhysicalCoframeField

/-- The normalized zero reference of a nonspanning reading of the physical raw matrix, with the
center and slope of an actual cap, is regular at the pole.  For an abstract reading with
arbitrary center and slope series the statement is false, since the gauge is then
unconstrained.  `normalized_zero_regular_of_missing_extreme` proves it when the zero board omits
the initial column or the terminal row; the zero-cut case is the remaining one. -/
def NormalizedZeroRegular (D : SkewGluing.Diagram) (α : markedCapLowerField w)
    (A : OrdinaryBalancedReading (rawBeforePole w : Matrix (Fin (w + 1)) (Fin (w + 1)) Kp)
      (ordinaryBalancedRaw w α))
    (_hc : A.center = ordinaryMappedCapCenter D w α)
    (_hs : A.slope = ordinaryMappedCapSlope D w) : Prop :=
  ∃ Z₀ : Matrix (Fin (w + 1)) (Fin (w + 1)) (markedCapLowerField w),
    RemoteMatrixValue (markedCapRawEval w) α (A.normalized A.zero.physicalInverse) Z₀

end Zero

end SkewRestorationBash
