/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/DominoWords.lean (neutral strip)
import SkewRestorationClock.Domino.WordCut
import SkewRestorationClock.Domino.PeriodSumDomino

/-!
# A domino strip from the closed words of a profile

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two-copy comparisons and prime pitch»
(`sec:domino`): the neutral phases are read from the second block of the closed words.

For a profile `P` of span `m ≥ 2p`, put `C = {i < p : Y_{p+i} = 1}`, `I = {i < p : X_{p+i} = 1}`
(block `1` of the words of `P.cells`).  `DominoStrip.ofWords` builds the `DominoStrip` over the
generic heat from four word facts about the first two blocks (the difference of the blocks is the
restored seat `s`):

* `hY`: `Y_k = 1` for `k < 2p` implies `Y_{p + k mod p} = 1` or `k = s`;
* `hX`: `X_{p+i} = 1` implies `X_i = 1`;
* `hs`: `Y_{p+s} ≠ 1`;
* `hz`: `Y_p = 1` or `s = 0`;

together with a cyclic padded inverse `L` of the phase square.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset

/-- The neutral allowed input phases read from block `1` of the words. -/
noncomputable def neutralC {n : ℕ} (P : Profile n) (p : ℕ) : Finset (Fin p) :=
  open Classical in Finset.univ.filter fun i : Fin p => wordY P.cells (p + i) = 1

/-- The neutral prohibited output phases read from block `1` of the words. -/
noncomputable def neutralI {n : ℕ} (P : Profile n) (p : ℕ) : Finset (Fin p) :=
  open Classical in Finset.univ.filter fun i : Fin p => wordX P.cells (p + i) = 1

/-- **A domino strip from words.** -/
noncomputable def DominoStrip.ofWords {n : ℕ} (P : Profile n) {p : ℕ} (hp : 0 < p)
    (hm : 2 * p ≤ Prof.span P) (L : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) (s : Fin p)
    (hL : IsPaddedInverse (phaseMat p jtSeries) L (neutralC P p) (neutralI P p))
    (hY : ∀ k, k < 2 * p → wordY P.cells k = 1 → k ≠ 0 →
      wordY P.cells (p + k % p) = 1 ∨ k = s)
    (hX : ∀ i : Fin p, wordX P.cells (p + i) = 1 → wordX P.cells i = 1)
    (hs : wordY P.cells (p + s) ≠ 1) (hz : wordY P.cells p = 1 ∨ (s : ℕ) = 0) :
    DominoStrip LambdaField p jtSeries where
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
  s := s
  hs := by simpa [neutralC] using hs
  hCf := by
    intro k hk hkC
    obtain ⟨hy, hne⟩ := (mem_properCol_iff P k).mp hkC
    have hk0 : (k : ℕ) ≠ 0 := fun h => hne (Fin.ext h)
    rcases hY k hk hy hk0 with h | h
    · left
      refine ⟨⟨(k : ℕ) % p, Nat.mod_lt _ hp⟩, ?_, rfl⟩
      simpa [neutralC] using h
    · right; exact h
  hzero := by
    rcases hz with h | h
    · left
      refine ⟨⟨0, hp⟩, ?_, rfl⟩
      simpa [neutralC] using h
    · right; exact h.symm
  hIf := by
    intro i hi j hj
    have hi' : wordX P.cells (p + i) = 1 := by simpa [neutralI] using hi
    have hi0 := hX i hi'
    have hpi := i.2
    interval_cases j
    · refine ⟨⟨i, by omega⟩, (mem_properRow_iff P _).mpr ⟨hi0, ?_⟩, by simp⟩
      intro e; have := congrArg Fin.val e; simp at this; omega
    · refine ⟨⟨p + i, by omega⟩, (mem_properRow_iff P _).mpr ⟨hi', ?_⟩, by simp⟩
      intro e; have := congrArg Fin.val e; simp at this; omega

end SkewRestorationClock.Domino
