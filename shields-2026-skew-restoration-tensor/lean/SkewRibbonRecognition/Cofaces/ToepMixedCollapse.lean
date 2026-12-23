-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ToepMixedCollapse.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ToepMixedCollapse.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ToepMixedCollapse.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.ToepMixedActive
import SkewRibbonRecognition.Cofaces.ToepMixedLam

/-!
# The active row read against the waves collapses to the active column

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:first-response`: when the first row of an
active mixed pair has a single nonzero entry, at the denominator input `g_k`, the sum
`∑_j a_j c_{wave j}` of `mixed_active_relation` is `a_{g_k} · g(r + g_k)`, with `g` the right-null
vector of the amplified point.

* `active_sum_collapse`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Comparison

variable {L : LandingData}

theorem active_sum_collapse (hM2 : 2 ≤ L.M) {K : Type*} [Field K]
    (a : OutIn L → ℚ) (gk : OutsideG L.μ.E L.μ.width)
    (hunique : ∀ j, j ≠ (Sum.inr gk : OutIn L) → a j = 0)
    (c0 : AmpCoords L.μ 2 → K) (g : ℤ → K)
    (hwave : ∀ o : OutsideG L.μ.E L.μ.width,
      c0 (.inr (.inl (⟨1, by omega⟩, .inr o))) = g ((L.μ.period.toNat : ℤ) + o.val)) :
    ∑ j, (a j : K) * ampEmbed L hM2 c0 (.inr (.inl (⟨L.M - 1, by omega⟩, j))) =
      (a (Sum.inr gk) : K) * g ((L.μ.period.toNat : ℤ) + gk.val) := by
  classical
  rw [Finset.sum_eq_single (Sum.inr gk : OutIn L)]
  · congr 1
    simp only [ampEmbed]
    rw [if_pos (by show L.M - 1 + 1 = L.M; omega), hwave]
  · intro j _ hj
    rw [hunique j hj]; simp
  · intro h; exact absurd (Finset.mem_univ _) h

end SkewRibbonRecognition
