/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# The wave-support premise cannot hold at a wrapped wave contact

`mixed_q1_raw` takes, for each input `g`, the premise
`∀ k < M, M r + v < k r + ((M - a) r + g) → M + τ' ≤ (M - a) + k`.
For an unwrapped contact this follows from the clipping bound
(`cutoff_level_of_wave`). For `g - δ ≥ r` the contact wraps and `τ' = 1`;
the premise is false at cutoff `a = 0`, `k = 0` (`no_hwave_wrapped`).

Sorry-free.
-/

namespace SkewRibbonRecognition

theorem no_hwave_wrapped {M r v g : ℕ} (hM : 1 ≤ M) (hg : v < g) :
    ¬ ∀ k : Fin M, M * r + v < k.val * r + ((M - 0) * r + g) → M + 1 ≤ (M - 0) + k.val := by
  intro h
  have := h ⟨0, by omega⟩ (by simp; omega)
  simp at this

end SkewRibbonRecognition
