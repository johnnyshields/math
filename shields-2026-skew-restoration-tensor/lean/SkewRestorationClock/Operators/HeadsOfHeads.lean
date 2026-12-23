/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/HeadsOfHeads.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.HeadsNeighborsBoth

/-!
# The head split of a family of heads

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `eq:head-split`): the plus heads `B_i^+` and minus heads `B_i^-` of the internal
indices, a reference `A`, and the paired sums `B_i^+ + B_i^- = A + A^* + μ_i E_0`.

`HeadSplit.ofHeads` builds the `HeadSplit` of `eq:head-split`: the actual corners are
`λ_i^+ = [B_i^+ - A]_{0,w} / W(0)` and `λ_i^- = μ_i - λ_i^+`, and `X_i = B_i^+ - A - λ_i^+ E_0` has
zero corner by construction.  The only structure used is the paired-sum identity.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open PowerSeries Matrix

variable {K : Type*} [Field K] {w : ℕ}

/-- **The head split of a family of heads** with paired sums `A + A^* + μ_i E_0`. -/
noncomputable def HeadSplit.ofHeads {W : K⟦X⟧} (hW : constantCoeff W ≠ 0) (M : ℕ)
    (A : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (Bp Bm : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) K) (μ : ℕ → K)
    (hpair : ∀ i, Bp i + Bm i = A + adj (gram w W) A + μ i • E0 w W) : HeadSplit w W M where
  A := A
  Bp := Bp
  Bm := Bm
  lamP i := corner (Bp i - A) / constantCoeff W
  lamM i := μ i - corner (Bp i - A) / constantCoeff W
  X i := Bp i - A - (corner (Bp i - A) / constantCoeff W) • E0 w W
  corner_X i := by
    rw [corner_sub, corner_smul, corner_E0, div_mul_cancel₀ _ hW, sub_self]
  plus i := by
    simp only [add_assoc]; abel
  minus i := by
    have := hpair i
    have h2 : Bm i = A + adj (gram w W) A + μ i • E0 w W - Bp i := by rw [← this]; abel
    rw [h2]
    simp only [sub_smul]
    module

end SkewRestorationClock.Operators
