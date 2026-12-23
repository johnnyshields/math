/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/HeadsOneRead.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Operators.HeadsCornerStat

/-!
# Exactly one read of the mate spans at a window where the source has one spanning color

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:neighbors`, third case, tex line 423): "at `s` exactly one read on each board
spans, with the same monic `χ`", and the sentence before `lem:span-head` ("Otherwise there is one
spanning source color with monic `χ` and one nonspanning choice").

The unordered pair of corners of the two mate reads at a window is the unordered pair of corners of
the
two source reads (`mate_corner_pair`).  If the source pair has exactly one nonzero member, so has
the
mate pair: `one_read_spans_of_pair`; `one_read_spans` states it for the boards of
`mate_corner_pair`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon

/-- **A pair equal to a pair with exactly one nonzero member has exactly one nonzero member.** -/
theorem one_read_spans_of_pair {K : Type*} [Field K] {a b c d : K}
    (h : (c = a ∧ d = b) ∨ (c = b ∧ d = a)) (hone : (c = 0 ∧ d ≠ 0) ∨ (c ≠ 0 ∧ d = 0)) :
    (a = 0 ∧ b ≠ 0) ∨ (a ≠ 0 ∧ b = 0) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hone
  · rcases hone with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩

/-- **Exactly one read of the mate spans at the window `a`** when exactly one read of the source
does. -/
theorem one_read_spans {m a w : ℕ} (hw0 : 0 < w) (hw : a + (w + 1) ≤ m + 1)
    {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : (0 : Fin (m + 1)) ∉ CF) (h0H : (0 : Fin (m + 1)) ∉ CH)
    (hlF : Fin.last m ∉ IF) (hlH : Fin.last m ∉ IH)
    (hK : kOp LF (unitU m LF jtSeries) (unitU m (antiT LF) jtSeries) +
        kOp (antiT LF) (unitU m (antiT LF) jtSeries) (unitU m LF jtSeries) =
      kOp LH (unitU m LH jtSeries) (unitU m (antiT LH) jtSeries) +
        kOp (antiT LH) (unitU m (antiT LH) jtSeries) (unitU m LH jtSeries))
    (cF : IsCut LF a) (cF' : IsCut LF (a + (w + 1))) (cFa : IsCut (antiT LF) a)
    (cFa' : IsCut (antiT LF) (a + (w + 1)))
    (cH : IsCut LH a) (cH' : IsCut LH (a + (w + 1))) (cHa : IsCut (antiT LH) a)
    (cHa' : IsCut (antiT LH) (a + (w + 1)))
    (hone : (blk LF a a (w + 1) 0 (Fin.last w) = 0 ∧ blk (antiT LF) a a (w + 1) 0 (Fin.last w) ≠ 0)
    ∨
      (blk LF a a (w + 1) 0 (Fin.last w) ≠ 0 ∧ blk (antiT LF) a a (w + 1) 0 (Fin.last w) = 0)) :
    (blk LH a a (w + 1) 0 (Fin.last w) = 0 ∧ blk (antiT LH) a a (w + 1) 0 (Fin.last w) ≠ 0) ∨
      (blk LH a a (w + 1) 0 (Fin.last w) ≠ 0 ∧ blk (antiT LH) a a (w + 1) 0 (Fin.last w) = 0) := by
  have h := mate_corner_pair hw0 hw hF hH h0F h0H hlF hlH hK cF cF' cFa cFa' cH cH' cHa cHa'
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact one_read_spans_of_pair (Or.inl ⟨h1, h2⟩) hone
  · exact one_read_spans_of_pair (Or.inr ⟨h1, h2⟩) hone

end SkewRestorationClock.Operators
