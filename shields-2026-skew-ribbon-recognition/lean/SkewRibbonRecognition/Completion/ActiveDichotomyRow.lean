/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Cofaces.ActiveDichotomy
import SkewRibbonRecognition.Completion.OrdinaryActive

/-!
# The active dichotomy

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "Cofaces, two-copy identities, and
native residues" (`app:endpoints`, `ph:active-dichotomy`) as one statement.

At a nonzero ordinary first matrix an active pair `(i, j)` of two ordinary case-(a) finers of one
period compares the coface `G` at a proper column `j` with that at `j + ε`, and the coface `P` at
an available row `i` with that at `i + ε`, each by a rational constant.  With the weight equation
`i + j = N + δ - ε` and all four inputs above `v`, the pair is

* terminal in its `G` comparison (both inputs at least `r`), or
* terminal in its `P` comparison (both inputs at least `r`), or
* wholly private: all four inputs below `r` and both targets `i - δ`, `j - δ` in `(v, r)`.

At an empty finer every active pair is private: its weight is `i + j = r - w < r`.

The orientation clause (a terminal `P`-pair is turned into a terminal `G`-pair by antitransposition,
and `ε < 0` by swapping the two own fields) is `terminal_swap` and `TerminalPair`; the terminal
signed comparison itself is `ge:terminal-signed`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

/-- **`ph:active-dichotomy`.** -/
def ActiveDichotomy : Prop :=
  (∀ {μ μ' : MarkedInner} {s t s' t' : ℤ},
    μ.IsLegal → μ.W.Nonempty → μ.case = .a → μ.IsPhases s t →
    μ'.IsLegal → μ'.W.Nonempty → μ'.case = .a → μ'.IsPhases s' t' →
    μ'.period = μ.period → ∀ {δ ε : ℤ}
    (jk : Fin (cellProfile μ.E).1) (jk' : Fin (cellProfile μ'.E).1),
    properCols (cellProfile μ'.E).2 jk' = properCols (cellProfile μ.E).2 jk + ε →
    ∀ {i : ℤ}, 0 < i → (∀ x, (cellProfile μ.E).2.xi x ≠ i) → i < (cellProfile μ.E).2.xi 0 →
    (∀ x, (cellProfile μ'.E).2.xi x ≠ i + ε) → i + ε < (cellProfile μ'.E).2.xi 0 →
    ∀ {cG cP : ℚ},
    cofaceG (cellProfile μ'.E).2 jk' = (cG : FractionRing Lambda) * cofaceG (cellProfile μ.E).2 jk →
    cofaceP (cellProfile μ'.E).2 (i + ε) = (cP : FractionRing Lambda) *
      cofaceP (cellProfile μ.E).2 i →
    (μ.width : ℤ) < i + ε → (μ.width : ℤ) < properCols (cellProfile μ.E).2 jk + ε →
    i + properCols (cellProfile μ.E).2 jk = (μ.period + μ.width) + δ - ε →
    (μ.period ≤ properCols (cellProfile μ.E).2 jk ∧
        μ.period ≤ properCols (cellProfile μ.E).2 jk + ε) ∨
      (μ.period ≤ i ∧ μ.period ≤ i + ε) ∨
      ((i < μ.period ∧ properCols (cellProfile μ.E).2 jk < μ.period ∧ i + ε < μ.period ∧
          properCols (cellProfile μ.E).2 jk + ε < μ.period) ∧
        ((μ.width : ℤ) < i - δ ∧ i - δ < μ.period) ∧
        ((μ.width : ℤ) < properCols (cellProfile μ.E).2 jk - δ ∧
          properCols (cellProfile μ.E).2 jk - δ < μ.period))) ∧
  (∀ {r w i j : ℤ}, 0 ≤ w → 0 < i → 0 < j → i + j = r - w → i < r ∧ j < r)

/-- **`ph:active-dichotomy`, proved.** -/
theorem activeDichotomy_proved : ActiveDichotomy := by
  refine ⟨?_, fun {r w i j} h0 hi hj hw => active_private_empty h0 hi hj hw⟩
  intro μ μ' s t s' t' hμ hW hca hph hμ' hW' hca' hph' hr δ ε jk jk' hjk' i hi0 hine hiN hine'
    hiN' cG cP hG hP hiε hjε hw
  exact ordinary_active_dichotomy hμ hW hca hph hμ' hW' hca' hph' hr jk jk' hjk' hi0 hine hiN
    hine' hiN' hG hP hiε hjε hw

end SkewRibbonRecognition
