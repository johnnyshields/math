-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/PrefixLowLetters.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/PrefixLowLetters.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/PrefixLowLetters.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Children.StationaryPrefix

/-!
# Precision of the stationary packet: only the letters `H_1, …, H_{M-1}` enter

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:stationary-packet`.

**The precision concern.** The stationary identity is stated through `z^{2M-1}` with the whole
moving homomorphism sending `ϑ` to `H = ϑ + ∑_{i ≤ 2M} H_i z^i`, whereas a landing carries the
returned letters `R_1, …, R_M` only (the series `R(u) = ϑ + ∑_{ℓ ≤ M} R_ℓ u^ℓ`).

**Resolution.** Every coefficient of the identity that is not already zero by order involves only
the letters `H_1, …, H_{M-2}`.  The prefix sum `C(a,D) = -∑_{j-k=D,k ≥ a} ΔA(j,k)` runs over
`k ∈ [max a 0, M - D]`, so it vanishes unless `D + a ≤ M`; the letter it multiplies in
`J_b = ∑_D C(b,D) H_{D+b-1}` has index `D + b - 1 ≤ M - 1`, and in the second-response term
`[z^{D+a-2}] f(H)` the series `f(H)` is read only through `z^{M-2}`.  The clipped operator
`G [uC]_{<M} - C [uG]_{<M}` reads `u` only through `z^{M-1}` and the potential term
`[z D 𝓡ψ₀]` reads `𝓡ψ₀` through `z^{M-3}` (the order of `D` is at least `M+1`).  So the
landing at horizon `M` determines the packet identity exactly; the letters `H_ℓ`, `ℓ > M`,
do not occur, and no amplified landing is needed.  The identity transports along the field
embedding `R_ℓ ↦ H_ℓ` (`coordMap Sum.inl`) which is the identity on the letters that occur.

* `keyedPrefix_eq_zero_of_gt`: `C(a,D) = 0` for `D + a > M`.
* `jPrefix_low_letters`: `J_b` depends only on the letters `H_n`, `n ≤ M - 1`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewRibbonRecognition.Comparison

variable {R : Type*} [CommRing R]

theorem keyedPrefix_eq_zero_of_gt (A : ℤ → ℤ → R) (M a D : ℤ) (ha : 0 ≤ a) (h : M < D + a) :
    keyedPrefix A M a D = 0 := by
  unfold keyedPrefix
  have : Finset.Icc (max a 0) (M - D) = ∅ := by
    apply Finset.Icc_eq_empty
    rw [not_le]
    omega
  rw [this]
  simp

/-- `J_b` reads the letter sequence only below `M`. -/
theorem jPrefix_low_letters (A : ℤ → ℤ → R) (M : ℕ) (H : ℕ → R) (b : ℕ) :
    jPrefix A M H b = jPrefix A M (fun l => if l < M then H l else 0) b := by
  unfold jPrefix
  refine Finset.sum_congr rfl fun D _ => ?_
  by_cases hD : (M : ℤ) < D + b
  · rw [keyedPrefix_eq_zero_of_gt A M b D (by positivity) hD]
    simp
  · congr 1
    by_cases h0 : 0 ≤ D + b - 1
    · rw [if_pos h0, if_pos h0]
      have : (D + b - 1).toNat < M := by omega
      show H (D + b - 1).toNat = (fun l => if l < M then H l else 0) (D + b - 1).toNat
      beta_reduce
      rw [if_pos this]
    · rw [if_neg h0, if_neg h0]

end SkewRibbonRecognition
