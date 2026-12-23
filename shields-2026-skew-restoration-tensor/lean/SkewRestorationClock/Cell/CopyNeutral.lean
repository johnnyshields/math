/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/CopyNeutral.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Cell.CopyInputs
import SkewRestorationClock.Compensation.Comp2Caps

/-!
# The neutral-head step of the paired sum, from the caps

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal
head» (`eq:free-first`): "On the source a free neutral head and the terminal head act alike on
`R_0`, and the terminal sum is common by `lem:paired`."

`sum_on_R0_of_caps`: the four initial caps and the common initial sum give `(A + B) x = (A' + B') x`
for `x` in `R_0` (`two_frames_of_caps`; `E_0` has image `K e_0` and `R_0` is the kernel of
`ρ`).  `hneut_of_caps` writes this as the `hneut` input of `hsrc_of_profiles`: the head sum of the
source border is the neutral pair `A + B`, and `A' + B'` is the sum of the terminal blocks of the
source profile.  The heads of the two readings are in the gauges of their own boards; the caps
and the identification of the head sum with `A + B` are hypotheses.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Compensation Matrix PowerSeries

/-- **The neutral pair and the common sum agree on `R_0`.** -/
theorem sum_on_R0_of_caps {K : Type*} [Field K] {w : ℕ} {W : K⟦X⟧} (hW : constantCoeff W ≠ 0)
    (A B A' B' I J I' J' : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (hBA : B = adj (gram w W) A) (hBA' : B' = adj (gram w W) A')
    (hsum : I + J = I' + J')
    (cA : InitialCap I A) (cB : InitialCap J B) (cA' : InitialCap I' A') (cB' : InitialCap J' B')
    (x : Fin (w + 1) → K) (hx : rhoRow w W ⬝ᵥ x = 0) :
    (A + B) *ᵥ x = (A' + B') *ᵥ x := by
  obtain ⟨α, hα⟩ := two_frames_of_caps hW A B A' B' I J I' J' hBA hBA' hsum cA cB cA' cB'
  have hE : E0 w W *ᵥ x = 0 := by
    unfold E0
    rw [Matrix.vecMulVec_mulVec, hx]
    simp
  have h := congrArg (fun M => M *ᵥ x) hα
  simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, hE, smul_zero] at h
  rw [Matrix.add_mulVec, Matrix.add_mulVec]
  exact sub_eq_zero.mp (by simpa [sub_sub] using h)

/-- **`hneut` of `hsrc_of_profiles` from the caps.** -/
theorem hneut_of_caps {m n₁ t₁ s₁ p w : ℕ} [NeZero n₁] {W : LambdaField⟦X⟧}
    (hW : constantCoeff W ≠ 0) (B₁ : BorderHeads jtSeries m n₁ t₁ s₁) (hpt : p + w ≤ t₁)
    (hps : p + w ≤ s₁)
    (A B A' B' I J I' J' T : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
    (hBA : B = adj (gram w W) A) (hBA' : B' = adj (gram w W) A')
    (hsum : I + J = I' + J')
    (cA : InitialCap I A) (cB : InitialCap J B) (cA' : InitialCap I' A') (cB' : InitialCap J' B')
    (hhs : B₁.headSum p w hpt hps = A + B) (hT : T = A' + B')
    (b : Fin (w + 1) → LambdaField) (hb : rhoRow w W ⬝ᵥ b = 0) :
    B₁.headSum p w hpt hps *ᵥ b = T *ᵥ b := by
  rw [hhs, hT]
  exact sum_on_R0_of_caps hW A B A' B' I J I' J' hBA hBA' hsum cA cB cA' cB' b hb

end SkewRestorationClock.Cell
