/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinMatePrivate.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Windows.BordersWinTrailing
import SkewRestorationClock.Strip.WordsPrivate

/-!
# The private words of a mate that is a composite

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:private-return`): "every private interval has its prescribed bits from `K`".

If the mate is a translate of a composite `ω ∘ A` (the chart `⟨A, ω⟩`), the words of the mate at the
private phases `w < r < p` of every block `i < span A` are those of the inner `ω.E`
(`mate_private_words`, from `privateWindowWords_translate`).  Consequently the trailing component
of a cut carries the private words of `K = ω.E` (`hK_of_composite`), which is the named input of
`private_words_of_trailing`: no `UAgreeBelow` is needed.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Words

variable {n : ℕ}

/-- **The words of a mate that is a composite, at the private phases of every block.** -/
theorem mate_private_words {PH : Profile n} {ω : MarkedInner} {A : Diagram} {p w i : ℕ}
    {v : ℤ × ℤ} (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p) (hA : IsConnectedSkew A)
    (hcells : PH.cells = SkewGluing.translate v (ω.compose A)) (hwid : ω.width = w)
    (hi : i < span A) :
    ∀ r, w < r → r < p → wordX PH.cells (i * p + r) = wordX ω.E r ∧
      wordY PH.cells (i * p + r) = wordY ω.E r := by
  obtain ⟨s, t, hph⟩ := hω.exists_hasPhases
  obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts hω hph
  lift s to ℕ using hs0
  lift t to ℕ using ht0
  have := Strip.privateWindowWords_translate hω hp hf hph hA v hi
  rw [hcells, ← hwid]
  exact this

/-- **The trailing component carries the private words of `K = ω.E`** when the mate is a
composite: the hypothesis `hK` of `private_words_of_trailing`. -/
theorem hK_of_composite {PH : Profile n} {ω : MarkedInner} {A : Diagram} {p w i d b : ℕ}
    {v : ℤ × ℤ} (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p) (hA : IsConnectedSkew A)
    (hcells : PH.cells = SkewGluing.translate v (ω.compose A)) (hwid : ω.width = w)
    (hi : i < span A) (h : IsPosComp (profRows PH, profCols PH) d b) (hd : d = i * p + w + 1)
    (hbd : p - w - 2 ≤ b - d) :
    ∀ r, w < r → r < p →
      wordX (compProfile h).cells (r - w - 1) = wordX ω.E r ∧
        wordY (compProfile h).cells (r - w - 1) = wordY ω.E r := by
  intro r h1 h2
  have hm := mate_private_words hω hp hf hA hcells hwid hi r h1 h2
  have ht := trailing_window_words PH h (j := r - w - 1) (by omega)
  have e : d + (r - w - 1) = i * p + r := by omega
  rw [e] at ht
  exact ⟨ht.1.symm.trans hm.1, ht.2.symm.trans hm.2⟩

end SkewRestorationClock.Windows
