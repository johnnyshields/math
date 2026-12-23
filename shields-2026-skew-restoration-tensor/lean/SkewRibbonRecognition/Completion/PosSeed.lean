-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/PosSeed.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/PosSeed.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/PosSeed.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.PosKernel

/-!
# The seed-square cancellation, conditional on the record bridge

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:self-positive-scalar`: if the global
scalar of each board `X ∈ {V, V'}` has the form `𝒢_X · π = κ (relP(c^X, e^X) + S_X)` with a common
nonzero `κ`, a common `π`, and a seed `S_X` depending only on the Schur function of `X`, then equal
scalars and equal Schur functions give `relP(c^V - c^{V'}, e^V - e^{V'}) = 0` (`pos_relP_delta`).
`relP` is linear in the weights (`relP_sub`).  The bridge hypothesis is what the record
identification supplies; this lemma is its last step.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Finset

variable {S : Type*} [CommRing S]

theorem relP_sub (r v t : ℕ) (τ : ℤ) (B0 C0 : Finset ℕ) (Z : ℕ → S) (M : ℕ)
    (c c' : ℕ → ℕ → S) (e e' : ℕ → S) (q g : ℕ → ℕ → S) :
    relP r v t τ B0 C0 Z M (fun i j => c i j - c' i j) (fun i => e i - e' i) q g =
      relP r v t τ B0 C0 Z M c e q g - relP r v t τ B0 C0 Z M c' e' q g := by
  unfold relP
  simp only [sub_mul, Finset.sum_sub_distrib]
  ring

/-- **The seed square cancels.** -/
theorem pos_relP_delta {K : Type*} [Field K] (r v t : ℕ) (τ : ℤ) (B0 C0 : Finset ℕ) (Z : ℕ → K)
    (M : ℕ) (c c' : ℕ → ℕ → K) (e e' : ℕ → K) (q g : ℕ → ℕ → K) (G G' π κ seed : K)
    (hκ : κ ≠ 0) (hGG : G = G')
    (hV : G * π = κ * (relP r v t τ B0 C0 Z M c e q g + seed))
    (hV' : G' * π = κ * (relP r v t τ B0 C0 Z M c' e' q g + seed)) :
    relP r v t τ B0 C0 Z M (fun i j => c i j - c' i j) (fun i => e i - e' i) q g = 0 := by
  rw [relP_sub]
  subst hGG
  have h := hV.symm.trans hV'
  have := add_right_cancel (mul_left_cancel₀ hκ h)
  exact sub_eq_zero.2 this

end SkewRibbonRecognition
