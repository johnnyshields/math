/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# The arithmetic of the protected band (`a22repeat:protected-band`)

A response top `K = ℓ p + w` that lies strictly above the span `S = t p + w` of a high prime
(`t ≥ 1`) satisfies `K ≥ S + p`.  Every regular component of the proper coefficient has span either
below `p` or of the form `u p + w` below `K`; its span is then at most `(ℓ - 1) p + w`, so it lies
below every raw index of the open band `((ℓ - 1) p + w, ℓ p + w)`.

The statement that the coefficient is a function of the raws up to its component spans (the
dependence of a proper coefficient on the raws), the phase `K ≡ w (mod p)` and the strict
inequality `K > S` are inputs.
-/

namespace SkewRestorationBash

/-- **The protected band.**  With `K = ℓ p + w > S = t p + w`, `t ≥ 1`: `K ≥ S + p`, and every
component span below `K`, low or of the phase `w`, lies below each raw of the band
`((ℓ - 1) p + w, ℓ p + w)`. -/
theorem protected_band_arith {p w t ℓ : ℕ} (ht : 1 ≤ t)
    (hKS : t * p + w < ℓ * p + w) :
    t * p + w + p ≤ ℓ * p + w ∧
      ∀ σ : ℕ, σ < ℓ * p + w → (σ < p ∨ ∃ u, σ = u * p + w) →
        ∀ j : ℕ, (ℓ - 1) * p + w < j → σ < j := by
  have hl : t < ℓ := by
    by_contra h
    push Not at h
    have : ℓ * p ≤ t * p := Nat.mul_le_mul_right p h
    omega
  refine ⟨?_, ?_⟩
  · have : (t + 1) * p ≤ ℓ * p := Nat.mul_le_mul_right p hl
    nlinarith
  · intro σ hσ hspan j hj
    rcases hspan with hlow | ⟨u, rfl⟩
    · have : p ≤ (ℓ - 1) * p := by
        have h1 : 1 ≤ ℓ - 1 := by omega
        nlinarith
      omega
    · have hu : u < ℓ := by
        by_contra h
        push Not at h
        have : ℓ * p ≤ u * p := Nat.mul_le_mul_right p h
        omega
      have : u ≤ ℓ - 1 := by omega
      have : u * p ≤ (ℓ - 1) * p := Nat.mul_le_mul_right p this
      omega

end SkewRestorationBash
