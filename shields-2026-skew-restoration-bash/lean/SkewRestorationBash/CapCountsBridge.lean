/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.CapMultiplicityPlaced
import SkewRestorationBash.BalancedReadingBridge

/-!
# The cap multiplicities of the mate are its placed counts

The two cap determinants of the mate, each the selected prime to a power times a factor the prime
does not divide, have exponents equal to the placed counts of the two readings of the mate in the
cap window.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate
open SkewCoframeRigidity.Coframe (CohField)

/-- The exponent of a prime in a factorization `π ^ a * K`, `π ∤ K`, is unique. -/
theorem prime_pow_mul_unique {R : Type*} [CommRing R] [IsDomain R] {π : R} (hπ : Prime π)
    {a b : ℕ} {K K' : R} (hK : ¬ π ∣ K) (hK' : ¬ π ∣ K') (h : π ^ a * K = π ^ b * K') : a = b := by
  have key : ∀ {a b : ℕ} {K K' : R}, ¬ π ∣ K' → π ^ a * K = π ^ b * K' → a ≤ b := by
    intro a b K K' hK' h
    by_contra hab
    push Not at hab
    obtain ⟨d, rfl⟩ : ∃ d, a = b + d + 1 := ⟨a - b - 1, by omega⟩
    have h0 : π ^ b ≠ 0 := pow_ne_zero _ hπ.ne_zero
    have h1 : π ^ b * (π ^ (d + 1) * K) = π ^ b * K' := by rw [← h]; ring
    have h2 := mul_left_cancel₀ h0 h1
    exact hK' ⟨π ^ d * K, by rw [← h2]; ring⟩
  exact le_antisymm (key hK' h) (key hK h.symm)

/-- **The cap multiplicities of the mate are its placed counts.**  If the determinants of the two
mapped actual caps of the mate are `π ^ rK * K'` and `π ^ rL * L'` with `π ∤ K', L'`, then `rK` and
`rL` are the placed counts of the false and the true reading of the mate in the cap window. -/
theorem cap_exponents_eq_placed {N w : ℕ} {H : Diagram} (hH : IsConnectedSkew H)
    (hNH : span H = N + 1) (hd₀ : HasPhysicalSquareCutBefore H (w + 1))
    (hd₁ : HasPhysicalSquareCutBefore (rotate H) (w + 1))
    {P : CornerGluing.Diagram} {hP : CornerGluing.IsConnectedSkew P}
    (hBw : CornerGluing.span P ≤ w) {rK rL : ℕ} {K' L' : Lambda}
    (hK : capRational ((((OneTailActualCap.ofCut H w hd₀).physicalBoard).mapBy
        (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
        (one_tail_raw_before_pole_map w)).toBias.coherentDet) =
      CornerGluing.cellSchur P hP.1 ^ rK * K')
    (hK' : ¬ CornerGluing.cellSchur P hP.1 ∣ K')
    (hL : capRational ((((OneTailActualCap.ofCut (rotate H) w hd₁).physicalBoard).mapBy
        (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
        (one_tail_raw_before_pole_map w)).toBias.coherentDet) =
      CornerGluing.cellSchur P hP.1 ^ rL * L')
    (hL' : ¬ CornerGluing.cellSchur P hP.1 ∣ L') :
    rK = placedCount (oneTailOriginalRead H hH hNH false) (CornerGluing.cellSchur P hP.1)
        (w - CornerGluing.span P) ∧
      rL = placedCount (oneTailOriginalRead H hH hNH true) (CornerGluing.cellSchur P hP.1)
        (w - CornerGluing.span P) := by
  have hπ : Prime (CornerGluing.cellSchur P hP.1) := (CornerGluing.irreducible_cellSchur hP).prime
  obtain ⟨K, hKe, hKn⟩ := cap_multiplicity_eq_placed (hD := hP)
    (oneTailOriginalRead H hH hNH false) hH hd₀ hBw
  obtain ⟨L, hLe, hLn⟩ := cap_multiplicity_eq_placed (hD := hP)
    (oneTailOriginalRead H hH hNH true) (isConnectedSkew_rotate hH) hd₁ hBw
  exact ⟨prime_pow_mul_unique hπ hK' hKn (hK.symm.trans hKe),
    prime_pow_mul_unique hπ hL' hLn (hL.symm.trans hLe)⟩

end SkewRestorationBash
