/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Domino.SplitRestReduced
import SkewRestorationClock.Cell.N17BothHyp
import SkewRestorationClock.Operators.Tied2N17Head9

/-!
# The vanishing of deviations and `eq:self` at the `N = 17` pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`lem:transverse`, `eq:self`).

The pair is `p = 3`, `w = 2`, `M = 5` with the spanning head `s₀ = 2` of the mate `n17Partner` of
the source `n17Mate`.  `n17_split_facts` is `split_facts_of_pair` at these data: every hypothesis
on the boards is a Lean theorem, and for every head split `S` of the actual boards with the
reference at `s₀`, the deviation vanishes at every internal index with a nonzero plain or turned corner and
`eq:self` holds at every internal index and for every driver.  The head split itself is the one
input not produced.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon PowerSeries Matrix

set_option maxHeartbeats 2000000 in
-- the profile boards of `n17Mate` and `n17Partner` unfold through several layers
theorem n17_split_facts :
    let L := n17x_hm ▸ Prof.properPaddedInverse n17Partner
    let m := Prof.span n17Mate
    let W := jtSeries * unitU m L jtSeries * unitU m (antiT L) jtSeries
    let Bp : ℕ → Matrix (Fin (2 + 1)) (Fin (2 + 1)) LambdaField :=
      fun j => Operators.blk (projOp m L jtSeries) (j * 3) (j * 3) (2 + 1)
    let Bm : ℕ → Matrix (Fin (2 + 1)) (Fin (2 + 1)) LambdaField :=
      fun j => Operators.blk (projOp m (antiT L) jtSeries) (j * 3) (j * 3) (2 + 1)
    constantCoeff W ≠ 0 ∧
    ∀ S : HeadSplit 2 W 5,
      S.A = Bp 2 - (corner (Bp 2) / constantCoeff W) • E0 2 W →
      (∀ j, 1 ≤ j → j < 5 → S.Bp j = Bp j ∧ S.Bm j = Bm j) →
      (∀ i, 1 ≤ i → i < 5 →
        (Operators.blk L (i * 3) (i * 3) (2 + 1) 0 (Fin.last 2) ≠ 0 ∨
          Operators.blk (antiT L) (i * 3) (i * 3) (2 + 1) 0 (Fin.last 2) ≠ 0) → S.X i = 0) ∧
      (∀ i, 1 ≤ i → i < 5 → ∀ x : LambdaField⟦X⟧, SelfId S x i) := by
  have hwin : ∀ i, i < 5 → i * 3 + (2 + 1) ≤ Prof.span n17Mate + 1 := fun i hi => by
    rw [n17Mate_span]; omega
  obtain ⟨hconjF, hconjH⟩ := conj_of_corner n17Mate n17Partner n17Schur n17x_hm (by norm_num)
    (hwin 2 (by norm_num)) (n17Partner_corner6 n17x_hm)
  exact Domino.split_facts_of_pair n17Mate n17Partner n17Schur (M := 5) (p := 3) (w := 2)
    (by norm_num) (by rw [n17Mate_span]) n17x_heights n17x_heights' n17x_hm (by norm_num) hwin
    hconjF hconjH (fun i hi1 hi CF IF h => n17x_hsrcIncl hi1 (by omega) (hwin i hi) CF IF h)
    (s₀ := 2) (by norm_num) (by norm_num) (n17Partner_corner6 n17x_hm)

end SkewRestorationClock.Cell
