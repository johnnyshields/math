/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinUAgree.lean (closure of lem_windows_chart_source for the nonribbon chain)
import SkewRestorationClock.Windows.BordersWinCells

/-!
# Agreement of the end inputs of two boards below `p`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`): "Both ratios equal `1` below `p`".

`UAgreeBelow p Q P` says that the forward input `U = unitU (span) (properPaddedInverse) 𝓗` and the
turned input `U^* = unitU (span) (antiT (properPaddedInverse)) 𝓗` of the profiles `Q`, `P` have the
same coefficients below `p`.  It is the single input from which the words, the first window and
the paired heat of the two profiles agree below `p`:

* `UAgreeBelow.words`: the words `X`, `Y` agree at `1, …, p - 1`;
* `UAgreeBelow.firstWindow`: the first windows are translates;
* `UAgreeBelow.wOf`: the series `W = 𝓗 U U^*` of the boards agree below `p`.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Words
  PowerSeries

/-- **The forward and turned inputs of two profiles agree below `p`.** -/
def UAgreeBelow {n m : ℕ} (p : ℕ) (Q : Profile n) (P : Profile m) : Prop :=
  (∀ k, k < p → coeff k (unitU (Prof.span Q) (Prof.properPaddedInverse Q) jtSeries) =
      coeff k (unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries)) ∧
    ∀ k, k < p → coeff k (unitU (Prof.span Q) (antiT (Prof.properPaddedInverse Q)) jtSeries) =
      coeff k (unitU (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries)

namespace UAgreeBelow

variable {n m p : ℕ} {Q : Profile n} {P : Profile m}

/-- **The words of the two cell diagrams agree at `1, …, p - 1`.** -/
theorem words (h : UAgreeBelow p Q P) (hpQ : p ≤ Prof.span Q) (hpP : p ≤ Prof.span P) :
    ∀ k, 1 ≤ k → k < p → wordX Q.cells k = wordX P.cells k ∧ wordY Q.cells k = wordY P.cells k :=
  words_eq_of_coeffs Q P hpQ hpP h.1

/-- **The first windows of the two cell diagrams are translates.** -/
theorem firstWindow (h : UAgreeBelow p Q P) (hpQ : p ≤ Prof.span Q) (hpP : p ≤ Prof.span P) :
    ∃ u, firstWindow p Q.cells = translate u (firstWindow p P.cells) :=
  firstWindow_cells_of_coeffs Q P hpQ hpP h.1

/-- **The paired heat series `W = 𝓗 U U^*` of the two boards agree below `p`.** -/
theorem wOf (h : UAgreeBelow p Q P) {i : ℕ} (hi : i < p) :
    coeff i (Operators.wOf jtSeries (unitU (Prof.span Q) (Prof.properPaddedInverse Q) jtSeries)
        (unitU (Prof.span Q) (antiT (Prof.properPaddedInverse Q)) jtSeries)) =
      coeff i (Operators.wOf jtSeries (unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries)
        (unitU (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries)) := by
  unfold Operators.wOf
  exact coeff_mul_congr (B := p) (fun _ _ => rfl)
    (fun k hk => coeff_mul_congr (B := p) h.1 h.2 hk) hi

end UAgreeBelow

end SkewRestorationClock.Windows
