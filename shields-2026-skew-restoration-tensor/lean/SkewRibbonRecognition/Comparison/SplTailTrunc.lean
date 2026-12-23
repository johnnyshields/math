-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SplTailTrunc.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SplTailTrunc.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SplTailTrunc.lean (dependency closure of the cell admission)
import Mathlib

/-!
# The truncation algebra of the tail identity

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:endpoint-splice`: if `P' = [F]_{<N}`
(`F = H G'`), then the tail `F - P'` starts in degree `N`, so against any series `Q` the
coefficient at `K = N + δ` only sees the part of `Q` of degree at most `δ`:
`[z^{N+δ}] (F - P') Q = [z^{N+δ}] F · Q_{≤δ}` (`tail_truncation`).

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries Finset

variable {R : Type*} [CommRing R]

/-- **The tail against a series sees only its low part.** -/
theorem tail_truncation (F P Q : PowerSeries R) (N δ : ℕ)
    (hP : ∀ n, PowerSeries.coeff n P = if n < N then PowerSeries.coeff n F else 0) :
    PowerSeries.coeff (N + δ) ((F - P) * Q)
      = PowerSeries.coeff (N + δ) (F * ((PowerSeries.trunc (δ + 1) Q : Polynomial R) :
          PowerSeries R)) := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  obtain ⟨u, a⟩ := p
  simp only at hp' ⊢
  rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc, map_sub, hP u]
  by_cases ha : a < δ + 1
  · have hu : ¬ u < N := by omega
    rw [if_neg hu, if_pos ha]; ring
  · have hu : u < N := by omega
    rw [if_pos hu, if_neg ha]; ring

end SkewRibbonRecognition.Comparison
