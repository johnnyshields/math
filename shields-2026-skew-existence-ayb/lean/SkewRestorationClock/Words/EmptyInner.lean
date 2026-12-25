/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Words/EmptyInner.lean (the cited two-slot proposition)
import SkewRestorationClock.Words.InnerWord

/-!
# The marked inner at empty overlap

Formalizes `shields-2026-skew-restoration-clock.tex`, «Composition from the closed boundary
words» (`sec:words`, `prop:two-slots`, the empty-overlap case of the construction of `K` and
its mark).

* `emptyInner_isLegal`: for a connected skew diagram `K` of span at least one, the horizontal
  empty mark `(E, W, v, case) = (K, ∅, v_H, a)` satisfies Hypotheses I–IV, with period `N_K`.
* `exists_emptyInner`: for a connected skew diagram `B` of span `M p`, `p, M ≥ 2`, with at most
  two varying labeled residues modulo `p`, there is a legal empty marked inner `ω` of period `p`
  with `N_E = p`, whose closed words are the inner words `innerSel` of `B` (so they repeat those
  of `B` at every nonvariable position of `[1, p - 1]`), and with at least two cells.

The decoder that reads the outer from `B` and `ω` is not part of this module.

Sorry-free.
-/

namespace SkewRestorationClock.Words

open SkewGluing

/-- The horizontal empty mark on a diagram `E`: no copies, displacement `v_H`, case (a). -/
def emptyInner (E : Diagram) : MarkedInner where
  E := E
  W := ∅
  v := vH E
  case := .a

theorem emptyInner_isEmptyMark (E : Diagram) : (emptyInner E).IsEmptyMark := ⟨rfl, rfl, rfl⟩

/-- The period of the horizontal empty mark on a connected skew diagram is its span. -/
theorem emptyInner_period {E : Diagram} (h : IsConnectedSkew E) :
    (emptyInner E).period = (span E : ℤ) := by
  have hne : E.Nonempty := h.2.1
  have := span_eq_of_isConnectedSkew h
  unfold MarkedInner.period emptyInner vH
  simp only
  rw [content_add, MarkedInner.content_sub, content_ne hne, content_sw hne]
  simp [content]
  omega

/-- **The horizontal empty mark is legal.**  For a connected skew diagram `K`, the data
`(K, ∅, v_H, a)` satisfy I–IV. -/
theorem emptyInner_isLegal {E : Diagram} (h : IsConnectedSkew E) :
    (emptyInner E).IsLegal := by
  have hW : (emptyInner E).W = ∅ := rfl
  refine ⟨⟨h, Or.inl (emptyInner_isEmptyMark E)⟩, MarkedInner.isMaximal_of_empty hW, ?_, ?_,
    MarkedInner.noHatAdjacency_of_empty hW⟩
  · have hw : (emptyInner E).width = 0 := by simp [MarkedInner.width, emptyInner, span, contents]
    have hp := emptyInner_period h
    have hs : 0 < span E := by
      have := span_eq_of_isConnectedSkew h
      have h' := isConnectedSkew_iff_diagonal.mp h
      have := minContent_le (maxContent_mem h'.1)
      omega
    unfold MarkedInner.IsNarrow
    rw [hw, hp]
    exact ⟨le_rfl, by exact_mod_cast hs⟩
  · refine ⟨by simpa [emptyInner] using h, ?_⟩
    simpa [MarkedInner.upper, emptyInner, translate] using h

/-- **The construction of `K` and its mark at empty overlap** (`prop:two-slots`, `w = 0`).
For a connected `B` of span `N = M p`, `p, M ≥ 2`, with at most two varying labeled residues
modulo `p`, the horizontal empty mark on a connected skew diagram `K` with the inner words of `B`
is legal, of period `p`, with `N_K = p` and at least two cells. -/
theorem exists_emptyInner {B : Diagram} (hB : IsConnectedSkew B) {p M : ℕ} (hp : 2 ≤ p)
    (hM : 2 ≤ M) (hN : span B = M * p)
    (hV : (diagramVariesSet B p).card ≤ 2) :
    ∃ ω : MarkedInner, ω.IsLegal ∧ ω.IsEmptyMark ∧ ω.period = p ∧ span ω.E = p ∧
      2 ≤ ω.E.card ∧
      ∀ k, k ≤ p → wordX ω.E k = innerSel p M (wordX B) k ∧
        wordY ω.E k = innerSel p M (wordY B) k := by
  have hcw := closedWord_wordX_wordY hB
  have hin := closedWord_inner (w := 0) hcw hp hM (by omega) (by omega) hV
  obtain ⟨K, hK, hspan, hwords, -⟩ := exists_connectedSkew_of_closedWord hin
  simp only [Nat.add_zero] at hspan hwords
  refine ⟨emptyInner K, emptyInner_isLegal hK, emptyInner_isEmptyMark K, ?_, hspan, ?_, hwords⟩
  · rw [← Int.natCast_inj] at *
    have := emptyInner_period hK
    rw [hspan] at this
    exact this
  · have : (contents K).card ≤ K.card := Finset.card_image_le
    have h2 : span K = (contents K).card := rfl
    change 2 ≤ K.card
    omega

/-! ## Non-vacuity

The row of four cells has span `4 = 2 · 2` and two varying labeled residues modulo `2`. -/

example : ∃ ω : MarkedInner, ω.IsLegal ∧ ω.IsEmptyMark ∧ ω.period = 2 ∧ span ω.E = 2 := by
  have hB : IsConnectedSkew (skewOf [4] []) := by decide +kernel
  have hN : span (skewOf [4] []) = 2 * 2 := by decide +kernel
  have hV : (diagramVariesSet (skewOf [4] []) 2).card ≤ 2 := by decide +kernel
  obtain ⟨ω, h1, h2, h3, h4, -⟩ := exists_emptyInner hB (p := 2) (M := 2) le_rfl le_rfl hN hV
  exact ⟨ω, h1, h2, h3, h4⟩

end SkewRestorationClock.Words
