/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinOuterWords.lean (private return on a chart source (privateReturnFinal_chart_source), N3 adapter)
import SkewRestorationClock.Windows.BordersWinOccComposite
import SkewRestorationClock.Strip.WordsPairsNew

/-!
# The words of a composite are determined by the outer words, and only by them

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`): a composite `ω ∘ D` has the words of `ω ∘ D'` exactly when the outers have the
same closed words (at the ports, `compose_ports_words`).

* `composite_words_eq_of_outer_words`: for one legal mark `ω`, connected outers `D`, `D'` of one
  span with the same words, `ω ∘ D` and `ω ∘ D'` have the same words at every position
  (`composite_words_window` at `a = 0`).
* `composite_words_ne_of_outer_words_ne`: the converse fails for two outers of one span with
  different words: for `ω = markP4W1`, the outers `srcP4` and `matP4` (span `4`, both connected)
  give composites of span `17` whose words differ at `4`.  So a statement that two composites over
  a common mark read the same words for every connected outer of the same span is false.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Strip

variable {ω : MarkedInner} {p : ℕ}

/-- **Equal outer words give equal composite words**, over one mark. -/
theorem composite_words_eq_of_outer_words (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    {D D' : Diagram} (hD : IsConnectedSkew D) (hD' : IsConnectedSkew D')
    (hs : span D' = span D)
    (hw : ∀ j, j ≤ span D → wordX D' j = wordX D j ∧ wordY D' j = wordY D j) :
    ∀ k, k ≤ span D * p + ω.width →
      wordX (ω.compose D') k = wordX (ω.compose D) k ∧
        wordY (ω.compose D') k = wordY (ω.compose D) k := by
  intro k hk
  have hC := hω.isConnectedSkew_compose hD
  have hC' := hω.isConnectedSkew_compose hD'
  have hsp := span_compose_nat hω hp hD
  have hsp' := span_compose_nat hω hp hD'
  rw [hs] at hsp'
  rcases hk.lt_or_eq with hlt | heq
  · have := composite_words_window hω hp hf hD hD' (a := 0) (l := span D)
      (by omega) hs (fun j hj => by simpa using hw j hj) (k := k) hlt
    simpa using this
  · have e1 : span (ω.compose D) = k := by omega
    have e2 : span (ω.compose D') = k := by omega
    rw [← e1, wordX_span hC, wordY_span hC, ← e2.trans e1.symm, wordX_span hC', wordY_span hC']
    exact ⟨rfl, rfl⟩

/-- **Two outers of one span with different words give different composite words**: over
`markP4W1`, `srcP4` and `matP4` differ at the position `4`. -/
theorem composite_words_ne_of_outer_words_ne :
    span srcP4 = span matP4 ∧ IsConnectedSkew srcP4 ∧ IsConnectedSkew matP4 ∧
      ¬ ∀ k, k ≤ span srcP4 * 4 + markP4W1.width →
        wordX (markP4W1.compose matP4) k = wordX (markP4W1.compose srcP4) k := by
  have hs := outers_span
  refine ⟨by rw [hs.1, hs.2.1], outers_connected.1, outers_connected.2.1, fun h => ?_⟩
  have h4 := h 4 (by rw [hs.1, markP4W1_width]; norm_num)
  have a := (p4w1_src_words.2.1 4 (by norm_num)).2 (by decide)
  have b := p4w1_mat_words.2.1 4 (by norm_num)
  rw [h4, a] at b
  exact absurd (b.1 rfl) (by decide)

end SkewRestorationClock.Windows
