/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/CoveredHeadLarge.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2CoveredWords
import SkewRestorationClock.Compensation.Comp2ComponentWindows
import SkewRestorationClock.Probes.Pitch

/-!
# The covered heads of a large component with `l ≥ 2` from the induction hypothesis

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`): "At span `l p + w` with `l ≥ 2` the source has a proper chart on that component,
of occupied area at most `n - N < n`.  The induction hypothesis and `prop:two-slots` give the
matched component an actual chart of pitch `p`, without specifying its marked inner."

`CoveredHeadAt'` at the heads of a large component with `l ≥ 2` needs (`coveredHeadAt_of_component`)
the head sandwich of the component and `WindowsAgree` of its first and last windows with those of
the mate.  The sandwich follows from at most two varying residues of the component
(`ySandwich_of_varies_le_two`), which is the first conjunct of the conclusion of `thm:pitch` for the
component (`PitchConclusion`: `(diagramVariesSet H p).card = 2`).  The windows are the words of the
mate at `a p + k` and `b - k`, `1 ≤ k < p` (`windowsAgree_of_mate_words`).

* `varies_le_two_of_pitchConclusion`: the card bound from `PitchConclusion`;
* `coveredHeadAt_of_component_pitch`: `CoveredHeadAt'` at every head of a large component with
  `l ≥ 2`, from `PitchConclusion` of the component and the words `hF`, `hL` of the mate.  No
  support inclusion `hT` is used.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words

/-- The conclusion of `thm:pitch` for a diagram gives at most two varying residues. -/
theorem varies_le_two_of_pitchConclusion {F : Diagram} {χ : Chart} {p : ℕ} {H : Diagram}
    (h : PitchConclusion F χ p H) : (diagramVariesSet H p).card ≤ 2 :=
  h.1.le

/-- **`CoveredHeadAt'` at the heads of a large component with `l ≥ 2`** from the conclusion of
`thm:pitch` for the component and the window words of the mate. -/
theorem coveredHeadAt_of_component_pitch {n : ℕ} (P : Profile n) {a l p w b : ℕ}
    (h : IsPosComp (profRows P, profCols P) (a * p) b) (hb : b - a * p = l * p + w) (hl : 2 ≤ l)
    (hp : 2 ≤ p) (hw : w < p) (hpP : p ≤ Prof.span P)
    {F : Diagram} {χ : Chart} (hconc : PitchConclusion F χ p (compProfile h).cells)
    (hF : ∀ k, 1 ≤ k → k < p →
      wordX P.cells (a * p + k) = wordX P.cells k ∧ wordY P.cells (a * p + k) = wordY P.cells k)
    (hL : ∀ k, 1 ≤ k → k < p →
      wordX P.cells (b - k) = wordX P.cells (Prof.span P - k) ∧
        wordY P.cells (b - k) = wordY P.cells (Prof.span P - k))
    {j : ℕ} (haj : a ≤ j) (hjl : j ≤ a + l) :
    CoveredHeadAt' P.cells p w j :=
  coveredHeadAt_of_component_varies P h hb hl hp hw (isConnectedSkew_compProfile h)
    (varies_le_two_of_pitchConclusion hconc)
    (windowsAgree_of_mate_words P h (by
      have : p ≤ l * p := Nat.le_mul_of_pos_left p (by omega)
      omega) hpP hF hL) haj hjl

end SkewRestorationClock.Grid
