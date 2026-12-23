-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/SplTauWave.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/SplTauWave.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/SplTauWave.lean (dependency closure of the cell admission)
import Mathlib

/-!
# The wave contact is zero for a private input

For an outside `G` input `g` with `v < g - δ < r`, and `Q = M r + δ`, a contact pair
`(β, τ)` with `β < r`, `τ ≤ 1` and `Q + β = (M + τ) r + g` has `τ = 0` and `β = g - δ`
(`tau_wave_zero_of_private`).  This is the `τ₀ = τ₁ = 0` the `q = 1` identity needs for the
inputs `g₀, g₁`; it is not the contact `τ = [s < δ]` of the whole chart.

Sorry-free.
-/

namespace SkewRibbonRecognition

theorem tau_wave_zero_of_private {M r Q β τ g : ℕ} {δ : ℤ} (hQ : (Q : ℤ) = M * r + δ)
    (hβ : β < r) (hτ : τ ≤ 1) (hQβ : Q + β = (M + τ) * r + g) (hlo : 0 ≤ (g : ℤ) - δ)
    (hhi : (g : ℤ) - δ < r) : τ = 0 ∧ (β : ℤ) = (g : ℤ) - δ := by
  have h : (Q : ℤ) + β = (M + τ) * r + g := by exact_mod_cast hQβ
  rcases Nat.eq_zero_or_pos τ with h0 | h0
  · refine ⟨h0, ?_⟩
    subst h0
    push_cast at h
    nlinarith
  · exfalso
    have h1 : τ = 1 := by omega
    subst h1
    push_cast at h
    nlinarith

end SkewRibbonRecognition
