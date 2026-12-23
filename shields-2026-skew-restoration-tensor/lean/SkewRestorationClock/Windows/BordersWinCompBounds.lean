/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinCompBounds.lean (full module, needed by a sibling lane in addition to `freeHeadIsNative_twoMark`)
import SkewRestorationClock.Windows.BordersWinProperRestriction
import SkewRestorationClock.Windows.BordersWinSeamFlags

/-!
# A positive component of a composite profile never touches an end of the outer

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`, first paragraph): "At span `l p + w` with `l ≥ 2` the source has a proper chart on
that component."

A positive component `[d, b]` of the proper flags of a profile `P` has `d` a proper column, so
`d ≥ 1`, and `b` a proper row, so `b < span P`.  For a composite `P = ω ∘ A` with `d = a p` and
`b = (a + l) p + w` this gives `1 ≤ a` and `a + l < span A`
(`posComp_bounds_composite`): a component cannot start at the beginning of the outer or end at its
last diagonal.  So the hypotheses `1 ≤ a`, `a + l < span A` of `exists_proper_composite_comp` hold
for every component, and `exists_proper_composite_comp'` omits them.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Words

variable {ω : MarkedInner} {p : ℕ}

/-- **A positive component of a composite profile starts after the first diagonal of the outer and
ends before its last.** -/
theorem posComp_bounds_composite {n : ℕ} (P : Profile n) {A : Diagram} {v : ℤ × ℤ}
    (hω : ω.IsLegal) (hp : ω.period = p) (hA : IsConnectedSkew A)
    (hcells : P.cells = translate v (ω.compose A)) {a l d b : ℕ}
    (h : IsPosComp (profRows P, profCols P) d b) (hd : d = a * p)
    (hb : b = (a + l) * p + ω.width) : 1 ≤ a ∧ a + l < span A := by
  have hspan := span_profile_composite P hω hp hA hcells
  have hdpos : 0 < d := cols_pos P (posComp_a h).1
  have hbs : b < Prof.span P := rows_lt_span P (posComp_b h).1
  constructor
  · rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp at hd; omega
    · exact ha
  · rw [hspan, hb] at hbs
    have : (a + l) * p < span A * p := by omega
    exact Nat.lt_of_mul_lt_mul_right this

/-- **A positive component of span `l p + width`, `2 ≤ l`, of a composite profile is the parent of
a proper legal chart of the same pitch**, with no hypothesis on the position of the component. -/
theorem exists_proper_composite_comp' {n : ℕ} (P : Profile n) (hω : ω.IsLegal)
    (hp : ω.period = p) (hf : 2 ≤ p) {A : Diagram} {v : ℤ × ℤ} {a l d b : ℕ}
    (hA : IsConnectedSkew A) (hχ : (Chart.mk A ω).IsProperLegal)
    (hcells : P.cells = translate v (ω.compose A)) (hl : 2 ≤ l)
    (h : IsPosComp (profRows P, profCols P) d b) (hd : d = a * p)
    (hb : b = (a + l) * p + ω.width) :
    ∃ D : Diagram, ∃ u, IsProperLegalOfPitch (Chart.mk D ω) p ∧
      (compProfile h).cells = translate u (Chart.mk D ω).parent := by
  obtain ⟨ha1, hal⟩ := posComp_bounds_composite P hω hp hA hcells h hd hb
  exact exists_proper_composite_comp P hω hp hf hA hχ hcells ha1 hl hal h hd hb

end SkewRestorationClock.Windows
