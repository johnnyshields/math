/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.BalancedZeroGradient
import SkewRestorationBash.BalancedBirthTarget

/-!
# The exclusion for the cap log-gradient, from the product birth of a changing prime

`BalancedGradientExcluded` for the cap log-gradient of the actual caps of `H` and its rotation
follows from `BalancedChangingPrimeBirth` and the equality of the ranks of the two cap boards:
the greatest nonzero index is positive by Euler's identity, and the product birth excludes a
change at a positive offset.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewGluing.MarkedInner SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- **The exclusion for the cap log-gradient.** -/
theorem balanced_cap_gradient_excluded {N : ℕ} {ω : MarkedInner} {D H : Diagram}
    (hH : IsConnectedSkew H) (hNH : span H = N + 1)
    (hd₀ : HasPhysicalSquareCutBefore H (ω.width + 1))
    (hd₁ : HasPhysicalSquareCutBefore (rotate H) (ω.width + 1))
    (hF : IsConnectedSkew (ω.compose D)) (hwhole : cellSchur (ω.compose D) = cellSchur H)
    (hwp : (ω.width : ℤ) < ω.period)
    (hrank : (((OneTailActualCap.ofCut H ω.width hd₀).physicalBoard).mapBy
        (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
        (one_tail_raw_before_pole_map ω.width)).rank =
      (((OneTailActualCap.ofCut (rotate H) ω.width hd₁).physicalBoard).mapBy
        (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
        (one_tail_raw_before_pole_map ω.width)).rank)
    (hlink : ∀ B (hB : B ≤ ω.width), 0 < B →
      capLogGradient (OneTailActualCap.ofCut H ω.width hd₀).physicalBoard
        (OneTailActualCap.ofCut (rotate H) ω.width hd₁).physicalBoard ⟨B, by omega⟩ ≠ 0 →
      (∀ q (hq : q ≤ ω.width), B < q →
        capLogGradient (OneTailActualCap.ofCut H ω.width hd₀).physicalBoard
          (OneTailActualCap.ofCut (rotate H) ω.width hd₁).physicalBoard ⟨q, by omega⟩ = 0) →
      noTailConnection (oneTailOriginalRead H hH hNH false) (1 * ω.period.toNat) B 0 -
          noTailConnection (oneTailOriginalRead H hH hNH true) (1 * ω.period.toNat) B 0 =
        capLogGradient (OneTailActualCap.ofCut H ω.width hd₀).physicalBoard
          (OneTailActualCap.ofCut (rotate H) ω.width hd₁).physicalBoard ⟨B, by omega⟩)
    (hgrid : BalancedGridData ω D H hH hNH)
    (hbirth : BalancedChangingPrimeBirth ω D H hH hNH
      (fun q => capLogGradient (OneTailActualCap.ofCut H ω.width hd₀).physicalBoard
        (OneTailActualCap.ofCut (rotate H) ω.width hd₁).physicalBoard q)) :
    BalancedGradientExcluded ω D H hH hNH
      (fun q => capLogGradient (OneTailActualCap.ofCut H ω.width hd₀).physicalBoard
        (OneTailActualCap.ofCut (rotate H) ω.width hd₁).physicalBoard q) := by
  refine balanced_gradient_excluded_of_birth hH hNH _ hF hwhole hwp hlink hgrid hbirth ?_
  intro h0 hpos
  apply h0
  exact capLogGradient_zero_of_pos_zero _ _ hrank (fun q hq => hpos q.val (by omega) hq)

end SkewRestorationBash
