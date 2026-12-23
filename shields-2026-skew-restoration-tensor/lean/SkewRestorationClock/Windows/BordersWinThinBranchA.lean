/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinThinBranchA.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.ThinBranchA

/-!
# The thin heads with nonzero source corners, with both corners given

Formalizes `shields-2026-skew-restoration-clock.tex`, «An internal component spanning the head»
(`lem:span-head`) and «The end inclusions for ribbon outers» (`lem:enter`).

`thin_branchA_chart`: at a thin head `j` of a chart of positive width, with the plain corners of the
source at `j p` and `(M' + 1 - j) p` nonzero, the two conclusions of `NonribbonThinLower` hold for
every Schur mate.  It is `Domino.thinLower_of_source_corners`, which needs only one nonzero source
corner, with the first corner as the hypothesis.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock
  Matrix PowerSeries

theorem thin_branchA_chart {F : Diagram} {χ : Chart} {p : ℕ} (hχ : IsProperLegalOfPitch χ p)
    (hF : χ.IsChartOf F) {n : ℕ} (PF : Profile (n + 1)) (u : ℤ × ℤ)
    (hFeq : F = translate u PF.cells) {M' : ℕ} (hM' : span χ.D = M' + 1) {j : ℕ} (hj1 : 1 ≤ j)
    (hjM : j < M' + 1) (hth : ThinAt χ.D j) (hw0 : 0 < χ.ω.width)
    (hx1 : blk (Prof.properPaddedInverse PF) (j * p) (j * p) (χ.ω.width + 1) 0
      (Fin.last χ.ω.width) ≠ 0)
    {r' : ℕ} (PH : Profile (r' + 1)) (hS : PF.schur = PH.schur) :
    EnterDeviationLower (m := Prof.span PH) (w := χ.ω.width) (s := j * p)
        (Prof.properPaddedInverse PH) ∧
      EnterDeviationLower (m := Prof.span PH) (w := χ.ω.width) (s := (M' + 1 - j) * p)
        (antiT (Prof.properPaddedInverse PH)) :=
  Domino.thinLower_of_source_corners hχ hF PF u hFeq PH hS hM' hj1 hjM hth hw0 (Or.inl hx1)

end SkewRestorationClock.Windows
