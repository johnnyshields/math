/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Windows.BordersWinMatePrivate

/-!
# The private words of a mate from a chart of a trailing component

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:private-return`): "every private interval has its prescribed bits from `K`".

If the trailing component `C = [d, b]`, `d = i p + w + 1`, of a cut of the mate is a translate of a
composite `ω' ∘ D'` (a chart of `C`), its words at `1 ≤ j < p` are those of the inner `ω'.E`
(`compose_first_words`).  `hK_of_chart_shift`: the hypothesis `hK` of `private_words_of_trailing`
follows from the identity `E'(r - w - 1) = K(r)` for the private phases `w < r < p`, `E' = ω'.E`.
`private_words_of_trailing_chart` is the resulting words of the mate.  The identity is the content
of the reading shift: it is not a consequence of the equality of the last windows of `E'` and `K`
(take `E' = K`), so it is the one input left for a component whose chart is not that of the mate.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Words
  SkewRestorationClock.Strip

variable {n : ℕ}

/-- **`hK` from a chart of the component and the reading shift.** -/
theorem hK_of_chart_shift {C D' K : Diagram} {ω' : MarkedInner} {v : ℤ × ℤ} {p w : ℕ}
    (hω : ω'.IsLegal) (hp : ω'.period = p) (hD : IsConnectedSkew D')
    (hC : C = translate v (ω'.compose D')) (hwid : ω'.width = w)
    (hshift : ∀ r, w < r → r < p →
      wordX ω'.E (r - w - 1) = wordX K r ∧ wordY ω'.E (r - w - 1) = wordY K r) :
    ∀ r, w < r → r < p →
      wordX C (r - w - 1) = wordX K r ∧ wordY C (r - w - 1) = wordY K r := by
  intro r h1 h2
  have hCc := hω.isConnectedSkew_compose hD
  have hsp := span_compose_nat hω hp hD
  have hpos := Words.span_pos hD
  have h3 : p ≤ span D' * p := Nat.le_mul_of_pos_left p hpos
  have hle : r - w - 1 ≤ span (ω'.compose D') := by omega
  rw [hC, wordX_translate hCc v hle, wordY_translate hCc v hle]
  obtain ⟨s1, s2⟩ := hshift r h1 h2
  rcases Nat.eq_zero_or_pos (r - w - 1) with h0 | h0
  · rw [h0] at s1 s2 ⊢
    rw [wordX_zero, wordY_zero] at *
    exact ⟨s1, s2⟩
  · obtain ⟨c1, c2⟩ := compose_first_words hω hp hD h0 (by omega : r - w - 1 < p)
    exact ⟨c1.trans s1, c2.trans s2⟩

/-- **The private words of a mate from a chart of the trailing component** and the reading
shift. -/
theorem private_words_of_trailing_chart (P : Profile n) {d b i p w : ℕ}
    (h : IsPosComp (profRows P, profCols P) d b) (hd : d = i * p + w + 1)
    (hbd : p - w - 2 ≤ b - d) {D' K : Diagram} {ω' : MarkedInner} {v : ℤ × ℤ}
    (hω : ω'.IsLegal) (hp : ω'.period = p) (hD : IsConnectedSkew D')
    (hC : (compProfile h).cells = translate v (ω'.compose D')) (hwid : ω'.width = w)
    (hshift : ∀ r, w < r → r < p →
      wordX ω'.E (r - w - 1) = wordX K r ∧ wordY ω'.E (r - w - 1) = wordY K r) :
    ∀ r, w < r → r < p → wordX P.cells (i * p + r) = wordX K r ∧
      wordY P.cells (i * p + r) = wordY K r :=
  private_words_of_trailing P h hd hbd (hK_of_chart_shift hω hp hD hC hwid hshift)

end SkewRestorationClock.Windows
