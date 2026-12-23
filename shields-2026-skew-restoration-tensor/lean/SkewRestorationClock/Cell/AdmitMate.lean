/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/AdmitMate.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.AdmitProfile
import SkewRestorationClock.Operators.TiedMateCuts
import SkewRestorationClock.Cell.Pair20Admit
import SkewRestorationClock.Cell.P4Admit

/-!
# `lem:admit-test` with the operator condition on the mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`sec:cell`, `lem:admit-test`).  In the paper `Δ_+ = A_+ - T_+` are the initial and terminal
proper head projections of the mate, which agree with those of `K` by the two windows, and `ρ`
is taken from `W` of the original parents, which agrees with that of `K` through degree `w`.
`admitsLegalMark_of_mate_operator` takes the condition `π Δ_+|_{R_0} = 0` for a board `LM` of the
mate (any span) with these three agreements and gives the legal mark on `K`.

* `admitsLegalMark_of_cuts`: the setting of the lemma is the diagram `K` of `lem:windows` with its proper
  cuts after `w` and before `p` (tex l. 521: "Its proper cuts after `w` and before `p` follow by
  `lem:paired` from those of `E` in both reads"); the proof's "the cuts of `K` give
  `H_K(w) = H_K(p - 1) = 1`" is `Operators.height_of_isCut`.  This version has the cuts
  (`IsCut` at `w + 1` and at `p`) as hypotheses and no height hypothesis.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Compensation SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Strip SkewRestorationClock.Words Matrix PowerSeries

theorem admitsLegalMark_of_mate_operator {r p w m : ℕ} (hp : 2 ≤ p) (hw : w < p)
    (Q : Profile (r + 1)) (hconn : IsConnectedSkew Q.cells) (hspan : Prof.span Q = p + w)
    (hHw : heightB Q.cells w = 1) (hHp : heightB Q.cells (p - 1) = 1)
    (LM : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField)
    (hA : headA m w LM jtSeries = headA (Prof.span Q) w (Prof.properPaddedInverse Q) jtSeries)
    (hT : headT m w p LM jtSeries = headT (Prof.span Q) w p (Prof.properPaddedInverse Q) jtSeries)
    (hW : ∀ i, i ≤ w → coeff i (boardW m LM jtSeries) =
      coeff i (boardW (Prof.span Q) (Prof.properPaddedInverse Q) jtSeries))
    (hop : ∀ x, rhoRow w (boardW m LM jtSeries) ⬝ᵥ x = 0 →
      InKe w ((headA m w LM jtSeries - headT m w p LM jtSeries) *ᵥ x)) :
    AdmitsLegalMark p w Q.cells := by
  have hρ : rhoRow w (boardW m LM jtSeries) =
      rhoRow w (boardW (Prof.span Q) (Prof.properPaddedInverse Q) jtSeries) := by
    funext j
    exact hW (w - (j : ℕ)) (by omega)
  refine admitsLegalMark_of_heights Q hp hw hconn hspan hHw hHp ?_
  intro x hx
  rw [← hρ] at hx
  have := hop x hx
  rwa [hA, hT] at this

/-- **`lem:admit-test` with the cuts of `K` as the setting.**  `K = Q.cells` of span `p + w` whose proper
padded inverse has the cuts at `w + 1` and at `p`: the heights `H_K(w) = H_K(p - 1) = 1` follow, and
`π (A - T)|_{R_0} = 0` gives a legal mark of pitch `p` and width `w` with inner `K`. -/
theorem admitsLegalMark_of_cuts {r p w : ℕ} (hp : 2 ≤ p) (hw : w < p)
    (Q : Profile (r + 1)) (hconn : IsConnectedSkew Q.cells) (hspan : Prof.span Q = p + w)
    (c0 : IsCut (Prof.properPaddedInverse Q) (w + 1)) (cp : IsCut (Prof.properPaddedInverse Q) p)
    (hop : ∀ x, rhoRow w (boardW (Prof.span Q) (Prof.properPaddedInverse Q) jtSeries) ⬝ᵥ x = 0 →
      InKe w ((headA (Prof.span Q) w (Prof.properPaddedInverse Q) jtSeries -
        headT (Prof.span Q) w p (Prof.properPaddedInverse Q) jtSeries) *ᵥ x)) :
    AdmitsLegalMark p w Q.cells := by
  have hHw : heightB Q.cells w = 1 := by
    simpa using height_of_isCut Q (q := w + 1) (by omega) (by omega) c0
  have hHp : heightB Q.cells (p - 1) = 1 := height_of_isCut Q (q := p) (by omega) (by omega) cp
  exact admitsLegalMark_of_heights Q hp hw hconn hspan hHw hHp hop

/-- **Instance of `admitsLegalMark_of_cuts`: the cell of the `N = 20` pair** (`p = 3`, `w = 2`): the
cut at `3 = w + 1 = p` of its proper padded inverse and `π (A - T)|_{R_0} = 0` (`pairCell_hop`). -/
theorem pairCell_admits_of_cuts : AdmitsLegalMark 3 2 pairCell.cells := by
  have c3 : IsCut (Prof.properPaddedInverse pairCell) 3 :=
    isCut_properPadded_generic pairCell (by norm_num) (by rw [pairCell_span]; norm_num)
      (by simpa using pairCell_heights)
  exact admitsLegalMark_of_cuts (by norm_num) (by norm_num) pairCell pairCell.isConnectedSkew_cells
    pairCell_span c3 c3 pairCell_hop

/-- **Instance of `admitsLegalMark_of_cuts`: the cell of the `p = 4`, `w = 1` pair**: the cuts at
`2 = w + 1` and `4 = p`. -/
theorem p4Cell_admits_of_cuts : AdmitsLegalMark 4 1 p4Cell.cells := by
  obtain ⟨hH1, hH3⟩ := p4Cell_heights
  have c2 : IsCut (Prof.properPaddedInverse p4Cell) 2 :=
    isCut_properPadded_generic p4Cell (by norm_num) (by rw [p4Cell_span]; norm_num)
      (show heightB p4Cell.cells (2 - 1) = 1 from hH1)
  have c4 : IsCut (Prof.properPaddedInverse p4Cell) 4 :=
    isCut_properPadded_generic p4Cell (by norm_num) (by rw [p4Cell_span]; norm_num)
      (show heightB p4Cell.cells (4 - 1) = 1 from hH3)
  exact admitsLegalMark_of_cuts (by norm_num) (by norm_num) p4Cell p4Cell.isConnectedSkew_cells
    p4Cell_span c2 c4 p4Cell_hop

end SkewRestorationClock.Cell
