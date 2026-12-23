/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/DominoWordsOut.lean (neutral strip)
import SkewRestorationClock.Domino.DominoWords
import SkewRestorationClock.Domino.PeriodSumAny

/-!
# An output-seat domino strip from the closed words

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two-copy comparisons and prime pitch»
(`sec:domino`).  The analog of `DominoStrip.ofWords` when the restored seat is the row `r` of block
`1` that is missing from block `0`: the word facts `hY`, `hX`, `hz` are those of
`slot_word_facts_out`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset

/-- **An output-seat domino strip from words.** -/
noncomputable def DominoStripOut.ofWords {n : ℕ} (P : Profile n) {p : ℕ} (hp : 0 < p)
    (hm : 2 * p ≤ Prof.span P) (L : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) (r : Fin p)
    (hL : IsPaddedInverse (phaseMat p jtSeries) L (neutralC P p) (neutralI P p))
    (hY : ∀ k, k < 2 * p → wordY P.cells k = 1 → k ≠ 0 → wordY P.cells (p + k % p) = 1)
    (hX : ∀ i : Fin p, wordX P.cells (p + i) = 1 → i ≠ r → wordX P.cells i = 1)
    (hz : wordY P.cells p = 1) :
    DominoStripOut LambdaField p jtSeries where
  m := Prof.span P
  hm := by omega
  Lf := Prof.properPaddedInverse P
  Cf := Finset.univ.image (Prof.properCol P)
  If := Finset.univ.image (Prof.properRow P)
  hLf := Prof.isPaddedInverse_properPaddedInverse P
  h0 := Prof.properPadded_zero_notMem P
  L := L
  C := neutralC P p
  I := neutralI P p
  hL := hL
  r := r
  hCf := by
    intro k hk hkC
    obtain ⟨hy, hne⟩ := (mem_properCol_iff P k).mp hkC
    have hk0 : (k : ℕ) ≠ 0 := fun h => hne (Fin.ext h)
    refine ⟨⟨(k : ℕ) % p, Nat.mod_lt _ hp⟩, ?_, rfl⟩
    simpa [neutralC] using hY k hk hy hk0
  hzero := ⟨⟨0, hp⟩, by simpa [neutralC] using hz, rfl⟩
  hIf := by
    intro i hi j hj hne
    have hi' : wordX P.cells (p + i) = 1 := by simpa [neutralI] using hi
    have hpi := i.2
    interval_cases j
    · have hir : i ≠ r := fun h => hne ⟨rfl, h⟩
      refine ⟨⟨i, by omega⟩, (mem_properRow_iff P _).mpr ⟨hX i hi' hir, ?_⟩, by simp⟩
      intro e; have := congrArg Fin.val e; simp at this; omega
    · refine ⟨⟨p + i, by omega⟩, (mem_properRow_iff P _).mpr ⟨hi', ?_⟩, by simp⟩
      intro e; have := congrArg Fin.val e; simp at this; omega

end SkewRestorationClock.Domino
