/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedOccGap

/-!
# The exclusion of the private gradient on the mixed (c) covered charts

`BalancedGradientExcluded` for the average of the two outer-stride first-row connection differences,
for the mixed (c) mate with either owner order.  The product birth of the terminal prime
(`private_birth_sides_of_owner`) takes the owner data of the mixed chain: the owner package, the
exact
occupancy counts derived from the cap-head relation and the start lists, the corner regularity
and the connection data at the second outer site.

Sorry-free.
-/

open scoped Matrix
open MvPolynomial

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod SkewCornerDescent.Matrix
  SkewCornerDescent.Matrix.SelectedCoordinate
open SkewCoframeRigidity.Coframe (CohField)

/-- The connection at the first stride and index `d` is the corner entry of the first window. -/
theorem conn_eq_window {N : ℕ} {H : Diagram} (hH : IsConnectedSkew H) (hNH : span H = N + 1)
    (τ : Bool) {p w d : ℕ} (hfit : p + (w + 1) ≤ N + 1) (hdw : d < w + 1) :
    noTailConnection (oneTailOriginalRead H hH hNH τ) (1 * p) d 0 =
      noTailWindow (oneTailOriginalRead H hH hNH τ) p (w + 1) 0 ⟨d, hdw⟩ := by
  have hlt : 1 * p + d < N + 1 := by omega
  rw [noTailConnection_eq_Q _ hlt, noTailWindow_apply' _ hfit 0 ⟨_, hdw⟩]
  congr 1 <;> exact Fin.ext (by simp [strideWindow])

/-- **The exclusion of the private gradient, from the owner data.** -/
theorem private_excluded_of_owner {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (g : BalancedGridData χ.ω χ.D H hH hNH)
    (hwhole : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    {d : ℕ} (hd0 : 0 < d) (hdw : d < χ.ω.width + 1)
    (U : Diagram) (hU : IsConnectedSkew U) (hspanU : span U = d) (cU : SelectedCoordinate U hU)
    (σ : Bool)
    (hex : occCount (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat d (cellSchur U)
        χ.ω.width 0 =
      occCount (oneTailOriginalRead H hH hNH (!σ)) χ.ω.period.toNat d (cellSchur U)
        χ.ω.width 0 + 1)
    (hnorm0 : ∀ (P : CornerGluing.Diagram) (hP : CornerGluing.IsConnectedSkew P)
      (cS : SelectedCoordinate P hP),
      CornerGluing.cellSchur P hP.1 ≠ CornerGluing.cellSchur U hU.1 →
      ∃ z : cS.RegularRing, positiveRawEmbedding (cS.regularEmbedding z) =
        noTailConnection (oneTailOriginalRead H hH hNH false) (1 * χ.ω.period.toNat) d 0 -
          noTailConnection (oneTailOriginalRead H hH hNH true) (1 * χ.ω.period.toNat) d 0)
    (hsite1 : ∃ z : cU.RegularRing,
      privatePhysicalLocal cU z = privatePhysicalLocal cU (selectedBirthMonic cU) *
        (noTailConnection (oneTailOriginalRead H hH hNH false) (1 * χ.ω.period.toNat) d 0 -
          noTailConnection (oneTailOriginalRead H hH hNH true) (1 * χ.ω.period.toNat) d 0) ∧
      cU.regularResidue z = if σ = true then (-1 : OtherField cU.top) else 1)
    (hzero : ∀ s, 1 ≤ s → s ≤ span χ.D - 1 → ∀ q, d < q →
      noTailConnection (oneTailOriginalRead H hH hNH false) (s * χ.ω.period.toNat) q 0 -
        noTailConnection (oneTailOriginalRead H hH hNH true) (s * χ.ω.period.toNat) q 0 = 0)
    (hnz : (noTailConnection (oneTailOriginalRead H hH hNH false) (1 * χ.ω.period.toNat) d 0 -
          noTailConnection (oneTailOriginalRead H hH hNH true) (1 * χ.ω.period.toNat) d 0) +
        (noTailConnection (oneTailOriginalRead H hH hNH false)
            ((span χ.D - 1) * χ.ω.period.toNat) d 0 -
          noTailConnection (oneTailOriginalRead H hH hNH true)
            ((span χ.D - 1) * χ.ω.period.toNat) d 0) ≠ 0) :
    BalancedGradientExcluded χ.ω χ.D H hH hNH (privateAvgGradient χ H hH hNH) := by
  classical
  intro B hB hdB hab hUpper j hj i k hik
  by_contra hne
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hwp : (χ.ω.width : ℤ) < χ.ω.period := hω.width_lt_period
  obtain ⟨hB0, h⟩ := private_birth_sides_of_owner hχ hW hI hF hNF hH hs hNH g hwhole hd0 hdw U hU
    hspanU cU σ hex hnorm0 hsite1 hzero hnz B hB hdB hab hUpper j hj i k hik hne
  have hBz : (0 : ℤ) < (B : ℤ) := by exact_mod_cast hB0
  have hw0 : (0 : ℤ) ≤ (χ.ω.width : ℤ) := by positivity
  rcases h with h | h
  · exact balanced_birth_side_false hF hH hs hNH hw0 hwp hBz h
  · exact balanced_birth_side_false (isConnectedSkew_rotate hF) (isConnectedSkew_rotate hH)
      (by rw [cellSchur_rotate, cellSchur_rotate]; exact hs) (span_rotate.trans hNH) hw0 hwp hBz h

end SkewRestorationBash
