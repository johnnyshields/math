/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymBands

/-!
# The source band decomposition over the reference boards

The source's band at an interior pin is its zero reference board of the direction, minus the live
board when the pin is live.  The zero reference does not depend on the pin.  This is exactly the
hypothesis `hDecF` of `ordinary_mate_band_decomposition`, split into its live and zero halves.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- At a live pin the source band is the reference zero board minus the live board; at a zero pin
it is the reference zero board. -/
def OrdinarySourceBandDecomposition {F : Diagram} {N : ℕ} (hF : IsConnectedSkew F)
    (hNF : span F = N + 1) (M p w : ℕ) (U : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (ZF : Bool → Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) (bF : Bool → ℕ → Bool) : Prop :=
  ∀ σ k, 0 < k → k < M →
    (bF σ k = true → oneTailBand (oneTailOriginalRead F hF hNF σ) p w k = ZF σ - U) ∧
    (bF σ k = false → oneTailBand (oneTailOriginalRead F hF hNF σ) p w k = ZF σ)

/-- The two halves are `hDecF`. -/
theorem hDecF_of_decomposition {F : Diagram} {N : ℕ} {hF : IsConnectedSkew F}
    {hNF : span F = N + 1} {M p w : ℕ} {U : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField}
    {ZF : Bool → Matrix (Fin (w + 1)) (Fin (w + 1)) CohField} {bF : Bool → ℕ → Bool}
    (h : OrdinarySourceBandDecomposition hF hNF M p w U ZF bF) :
    ∀ σ k, 0 < k → k < M →
      oneTailBand (oneTailOriginalRead F hF hNF σ) p w k = ZF σ - eloopBit (bF σ k) • U := by
  intro σ k hk hkM
  cases hb : bF σ k
  · rw [(h σ k hk hkM).2 hb]; simp [eloopBit]
  · rw [(h σ k hk hkM).1 hb]; simp [eloopBit]

end SkewRestorationBash
