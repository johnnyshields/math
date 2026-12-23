/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Domino.ZeroCornerSums
import SkewRestorationClock.Cell.N17BothHyp
import SkewRestorationClock.Operators.Tied2N17Head9

/-!
# `htr_of_sums` at the `N = 17` pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`lem:transverse`, `eq:transverse`).

The pair is `p = 3`, `w = 2`, `M = 5`: the source `n17Mate` has a proper legal chart with a ribbon
outer of span `5`, and the mate `n17Partner` has a spanning head at the window `6` (`s₀ = 2`: the plain
corner is nonzero, `n17Partner_corner6`).  `n17_htr_of_sums` is `htr_of_sums` at these data: every
hypothesis on the boards is a Lean theorem (the heights, the source inclusions, the Schur equality, the
corner of the spanning head, the agreement of `W`), and the conclusion `Transverse S u j 1 (j + 1)`,
`1 ≤ j ≤ 3`, `u ∈ R_0`, holds for every head split `S` of the actual boards with the reference at `s₀`.
The head split `S` itself is the one input not produced: no producer of `eq:head-split` is in the tree
(it is a hypothesis of `htr_of_swap` and of `RibbonSplitRest`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon PowerSeries Matrix

/-- The series `W` of the source board and that of the mate agree through the span. -/
theorem hWag_of_schur {r : ℕ} (PF PH : Profile (r + 1)) (hS : PF.schur = PH.schur)
    (hm : Prof.span PH = Prof.span PF) {w : ℕ} (hw : w ≤ Prof.span PF) :
    ∀ n ≤ w, coeff n (jtSeries * unitU (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries *
        unitU (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries) =
      coeff n (jtSeries * unitU (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries *
        unitU (Prof.span PF) (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries) := by
  obtain ⟨hm', hWs⟩ := Domino.hW_of_schur_eq PF PH hS
  intro n hn
  have := hWs n (by omega)
  simpa [mul_assoc] using this

set_option maxHeartbeats 2000000 in
theorem n17_htr_of_sums :
    let L := n17x_hm ▸ Prof.properPaddedInverse n17Partner
    let m := Prof.span n17Mate
    let W := jtSeries * unitU m L jtSeries * unitU m (antiT L) jtSeries
    let Bp : ℕ → Matrix (Fin (2 + 1)) (Fin (2 + 1)) LambdaField :=
      fun j => Operators.blk (projOp m L jtSeries) (j * 3) (j * 3) (2 + 1)
    let Bm : ℕ → Matrix (Fin (2 + 1)) (Fin (2 + 1)) LambdaField :=
      fun j => Operators.blk (projOp m (antiT L) jtSeries) (j * 3) (j * 3) (2 + 1)
    ∀ S : HeadSplit 2 W 5,
      S.A = Bp 2 - (corner (Bp 2) / constantCoeff W) • E0 2 W →
      (∀ j, 1 ≤ j → j < 5 → S.Bp j = Bp j ∧ S.Bm j = Bm j) →
      ∀ u : LambdaField⟦X⟧, rhoRow 2 W ⬝ᵥ coeffVec 2 u = 0 →
        ∀ j, 1 ≤ j → j + 1 < 5 → Transverse S u j 1 (j + 1) := by
  intro L m W Bp Bm
  have hwin : ∀ i, i < 5 → i * 3 + (2 + 1) ≤ Prof.span n17Mate + 1 := fun i hi => by
    rw [n17Mate_span]; omega
  have hWag := hWag_of_schur n17Mate n17Partner n17Schur n17x_hm (w := 2) (by rw [n17Mate_span]; norm_num)
  exact Domino.htr_of_sums n17Mate n17Partner n17Schur (M := 5) (p := 3) (w := 2) (by norm_num)
    (by rw [n17Mate_span]) n17x_heights n17x_heights' n17x_hm (by norm_num) hwin
    (fun i hi1 hi CF IF h => n17x_hsrcIncl hi1 (by omega) (hwin i hi) CF IF h)
    (s₀ := 2) (by norm_num) (by norm_num) (n17Partner_corner6 n17x_hm) hWag

end SkewRestorationClock.Cell
