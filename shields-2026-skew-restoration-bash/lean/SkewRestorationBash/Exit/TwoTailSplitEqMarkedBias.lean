/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TwoTailSplitMarkExit

/-!
# The marked bias and its vanishing above the width, at any reader starts

The marked gradient of the split-zero mate is half the sum of the two outer-stride first-row
connection differences.  Its definition gives the outer-stride bias identity, and it vanishes above
the width because the square cuts of both readings lie beyond the window.  Neither fact depends on
the reader starts, so both hold at `cf = ct`.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod
open SkewCoframeRigidity.Coframe (CohField)

/-- **The marked bias and its vanishing above the width.**  The gradient `grad` is half the sum of
the two outer-stride first-row connection differences of the mate; the bias identity holds by
definition, and `grad q = 0` for `q` above the width. -/
theorem tts_marked_bias_exists {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) :
    ∃ grad : ℕ → CohField,
      (∀ q, (noTailConnection (oneTailOriginalRead H hH hNH false) (1 * χ.ω.period.toNat) q 0 -
            noTailConnection (oneTailOriginalRead H hH hNH true) (1 * χ.ω.period.toNat) q 0) +
          (noTailConnection (oneTailOriginalRead H hH hNH false)
              ((span χ.D - 1 - 1) * χ.ω.period.toNat) q 0 -
            noTailConnection (oneTailOriginalRead H hH hNH true)
              ((span χ.D - 1 - 1) * χ.ω.period.toNat) q 0) = 2 * grad q) ∧
      (∀ q, χ.ω.width < q → grad q = 0) := by
  classical
  obtain ⟨hM, hw, hwp, hFspan, -, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  refine ⟨fun q =>
    ((noTailConnection (oneTailOriginalRead H hH hNH false) (1 * χ.ω.period.toNat) q 0 -
        noTailConnection (oneTailOriginalRead H hH hNH true) (1 * χ.ω.period.toNat) q 0) +
      (noTailConnection (oneTailOriginalRead H hH hNH false)
          ((span χ.D - 1 - 1) * χ.ω.period.toNat) q 0 -
        noTailConnection (oneTailOriginalRead H hH hNH true)
          ((span χ.D - 1 - 1) * χ.ω.period.toNat) q 0)) / 2, ?_, ?_⟩
  · intro q
    field_simp
  · intro q hq
    have hz : ∀ (e : ℕ), (∀ τ : Bool, HasPhysicalSquareCutBefore
        (oneTailOriginalRead H hH hNH τ).diagram (e + χ.ω.width + 1)) →
        noTailConnection (oneTailOriginalRead H hH hNH false) e q 0 -
          noTailConnection (oneTailOriginalRead H hH hNH true) e q 0 = 0 := by
      intro e he
      rw [noTailConnection_zero_of_cut _ hq (he false), noTailConnection_zero_of_cut _ hq (he true),
        sub_zero]
    have hGrid : ∀ τ : Bool,
        OrdinaryRibbonGridCuts (oneTailOriginalRead H hH hNH τ).diagram (span χ.D)
          χ.ω.period.toNat χ.ω.width := by
      intro τ; cases τ
      · exact cH
      · exact cHr
    simp only
    rw [hz (1 * χ.ω.period.toNat) (fun τ => by simpa using (hGrid τ).2 1 (by omega)),
      hz ((span χ.D - 1 - 1) * χ.ω.period.toNat)
        (fun τ => (hGrid τ).2 (span χ.D - 1 - 1) (by omega))]
    simp

end SkewRestorationBash
