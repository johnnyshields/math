/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2NativePairResidue.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Probes.ThinEnter
import SkewRestorationClock.Compensation.Comp2HeadDev

/-!
# The deviation at a doubly free pair with a spanning member (statement of record)

Formalizes `shields-2026-skew-restoration-clock.tex`, «The nonspanning reference on a free pair»
(`lem:native-pair`, first sentence and the exact projections of the statement): "A doubly free pair
with a spanning member is native in both readings. ... With this choice for `A, B`, each unreturned
doubly free pair has exact projections `A + X_i, B - X_i`, with `X_i[0, w] = 0`."

`NativePairResidue` is the conclusion the paper's residue and tensor argument is meant to give: at
an internal head `j` of a mate of a nonribbon chart that is cut in both readings and spans in at
least one reading, the deviations of both readings vanish.  It is **not proved**: the printed proof
compares the residue sum `k e e_w^t` (`k` the number of actual occurrences of the monic `χ`)
with the product of the unit factors of the occurrences, and for `k = 1` it does not say which
identity forces the deviation to vanish.

Evidence, not proof: the deviation (block of `projOp` at the window minus the initial block, first
row deleted) is zero at every head of every mate tested, in both readings: about `10^5` head
instances (composite and half-turn mates of nonribbon charts and sampled mates, `p ≤ 5`, `w ≤ 2`,
exact arithmetic modulo a prime or over `ℚ`) and all internal heads of the `N = 17` and `N = 20`b
pairs (exact rationals).  At wrong windows the deviation is nonzero, so the test discriminates.  The
statement has no instance in the sense of a head with a spanning member and a nonzero deviation, and
none is proved here.

Proved cases (`Comp2NativePairBranchA`): at a thin head with a nonzero source corner, for every
Schur mate, both deviations vanish (`headDev_of_thin`, from `lem_span_head_incl_local` and its
minus form, since a difference `e ⊗ f` has zero deviation), with instances at the charts
`(rowFive, thinOuter)` and `(rowInnerFour, thinOuter)` (`rowFive_headDev`, `rowInnerFour_headDev`).
The hypotheses of this `Prop` (four cuts and a nonzero mate corner) are not enough for that proof:
it needs the six heights of the source word at the head, the source inclusions, and the conjugate
condition obtained from the corner; for a thin head `ThinAt` gives the heights (`thin_heights`).
The case with both corners zero (both reads nonspanning) is not proved.

The mate is as in `NonribbonThinLower`; the two hypotheses before the conclusion are the free pair
(the cuts in both readings) and the spanning member (a nonzero corner in one reading).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Words

/-- **The deviations of a doubly free pair with a spanning member vanish** (both readings).
Unproved; see the module docstring. -/
def NativePairResidue : Prop :=
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F → ¬ IsRibbon χ.D →
    ∀ (H : Diagram), IsConnectedSkew H → cellSchur H = cellSchur F →
    ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
    ∀ {M' : ℕ}, span χ.D = M' + 1 →
    ∀ j, 1 ≤ j → j < M' + 1 →
      (IsCut (Prof.properPaddedInverse PH) (j * p) ∧
        IsCut (Prof.properPaddedInverse PH) (j * p + (χ.ω.width + 1)) ∧
        IsCut (antiT (Prof.properPaddedInverse PH)) ((M' + 1 - j) * p) ∧
        IsCut (antiT (Prof.properPaddedInverse PH)) ((M' + 1 - j) * p + (χ.ω.width + 1))) →
      (Operators.blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
          (j * p) (j * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) ≠ 0 ∨
        Operators.blk (projOp (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries)
          ((M' + 1 - j) * p) ((M' + 1 - j) * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) ≠ 0) →
      headDev (Prof.properPaddedInverse PH) p χ.ω.width j = 0 ∧
        headDev (antiT (Prof.properPaddedInverse PH)) p χ.ω.width (M' + 1 - j) = 0

end SkewRestorationClock.Cell
