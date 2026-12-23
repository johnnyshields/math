/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinLocDer.lean (dependency closure of the cell admission)
import SkewRestorationClock.Windows.BordersWinVariation

/-!
# The variation `varDer` preserves regularity at the prime

`locDer_varDer`: if the coefficients `[z^k](𝓗 g)`, `0 < k < N`, are integral at the prime `f`
(`FLoc f`), then `FLoc f (varDer N g (algebraMap a))` for every `a ∈ Λ`: the derivation `varDer N g`
of `Frac Λ` maps `Λ` into the local ring at `f` (`LocDer f`).

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon PowerSeries

theorem locDer_varDer {f : Lambda} (hf : Prime f) (N : ℕ) (g : LambdaField⟦X⟧)
    (hc : ∀ k, 0 < k → k < N → FLoc f (coeff k (jtSeries * g))) (a : Lambda) :
    FLoc f (varDer N g (algebraMap Lambda LambdaField a)) := by
  rw [varDer_algebraMap]
  refine Subring.sum_mem (Sloc hf) fun k hk => ?_
  have hkN := Finset.mem_range.1 hk
  by_cases hk0 : 0 < k
  · rw [if_pos hk0]
    exact FLoc.mul hf (hc k hk0 hkN) (FLoc.algebraMap' hf _)
  · rw [if_neg hk0, zero_mul]; exact FLoc.zero hf

end SkewRestorationClock.Windows
