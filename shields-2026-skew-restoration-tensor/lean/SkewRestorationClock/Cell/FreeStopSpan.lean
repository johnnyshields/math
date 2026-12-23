/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/FreeStopSpan.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.FreeStopProfiles
import SkewRestorationClock.Operators.SpanHeadIncl
import SkewRestorationClock.Cell.FreeFirstGenOne

/-!
# The stop dichotomy for the first internal head

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`, two free first heads, `lem:free-stop`, `lem:span-head`): "If `X_1 = 0`, both
first heads have the initial positive rows [...].  Otherwise stop at the first `k >= 2` with
`X_k = 0`, at latest at `a`, where only the positive rows are used.  A spanning pair is a stop by
the residue proof of `lem:span-head`."

`StopAt D k`: the deviation of the head at the window `k s` is zero (the positive rows of the head
are the initial ones).

* `stopAt_of_spanning`: a spanning internal head `t` of the mate of a pair of Schur-equal profiles
  is a stop (`Operators.lem_span_head_incl`).
* `stopAt_of_cell_start`: the first head of a cell is a stop (`eq:cell-blocks`).
* `incl_mate_dichotomy`: if some `k >= 1` is a stop, the initial inclusion at the first internal
  head holds: `k = 1` is `X_1 = 0`; for `k >= 2` the free-stop conclusion `hrun` (`lem:free-stop`,
  `lem_free_stop_of_boards`) is used with the pivot and the diagonal as in `incl_mate_stop`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing PowerSeries Matrix SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Words

variable {m w s : ℕ}

/-- **`k` is a stop of the run**: the deviation of the head of the mate board at the window
`k s` over the initial head is zero. -/
def StopAt (D : EnterBoardData m w s) (k : ℕ) : Prop :=
  devOf (Operators.blk (projOp m D.LH jtSeries) 0 0 (w + 1))
    (Operators.blk (projOp m D.LH jtSeries) (k * s) (k * s) (w + 1)) = 0

/-- The deviation of `lem:enter` is the deviation of the head. -/
theorem enterOut_eq_devOf (D : EnterBoardData m w s) {Y : Matrix (Fin (w + 1)) (Fin (w + 1))
    LambdaField} (hY : EnterOut m w s D.LH Y) :
    Y = devOf (Operators.blk (projOp m D.LH jtSeries) 0 0 (w + 1))
      (Operators.blk (projOp m D.LH jtSeries) (1 * s) (1 * s) (w + 1)) := by
  have h := hY.2.1
  ext i j
  have := congrFun (congrFun h i) j
  simp only [devOf, one_mul, Matrix.sub_apply, Matrix.add_apply, Matrix.vecMulVec_apply,
    Matrix.smul_apply, smul_eq_mul] at this ⊢
  linear_combination -this

/-- **A positive-row equality at the window `k s` is a stop.** -/
theorem stopAt_of_rows (D : EnterBoardData m w s) {k : ℕ}
    (h : Operators.blk (projOp m D.LH jtSeries) (k * s) (k * s) (w + 1) -
        Operators.blk (projOp m D.LH jtSeries) 0 0 (w + 1) =
      Matrix.vecMulVec (coeffVec w (1 : LambdaField⟦X⟧))
        (Operators.blk (projOp m D.LH jtSeries) (k * s) (k * s) (w + 1) 0)) : StopAt D k := by
  unfold StopAt devOf
  rw [h]; abel

/-- **A spanning internal head is a stop** (`lem:span-head`).  The board data is that of a pair of
Schur-equal profiles with `D.LH` the proper board of the mate transported to the span of the
source; the head is the `t`-th internal head, `s = p`. -/
theorem stopAt_of_spanning {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (hS : PF.schur = PH.schur) {M p t : ℕ} (hp : 1 ≤ p) (hspan : Prof.span PF = M * p + w)
    (h1 : ∀ j, j < M → heightB PF.cells (j * p + w) = 1)
    (h2 : ∀ j, j < M → heightB PF.cells ((j + 1) * p - 1) = 1)
    (ht1 : 1 ≤ t) (htM : t < M) (hm : Prof.span PH = Prof.span PF) (hw0 : 0 < w)
    (hw : t * p + (w + 1) ≤ Prof.span PF + 1)
    (hconjF : ∃ s, conjN PF = s + 1) (hconjH : ∃ s, conjN PH = s + 1)
    (hcorner : Operators.blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (w + 1) 0
      (Fin.last w) ≠ 0)
    (hsrcIncl : ∀ CF IF : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (Prof.properPaddedInverse PF) CF IF →
      Incl w (t * p) (by omega) hw CF IF ∧
      Incl w (Prof.span PF + 1 - (t * p + (w + 1))) (by omega) (by omega) CF IF ∧
      Incl w (t * p) (by omega) hw (IF.map Fin.revPerm.toEmbedding)
        (CF.map Fin.revPerm.toEmbedding) ∧
      Incl w (Prof.span PF + 1 - (t * p + (w + 1))) (by omega) (by omega)
        (IF.map Fin.revPerm.toEmbedding) (CF.map Fin.revPerm.toEmbedding))
    (D : EnterBoardData (Prof.span PF) w p) (hLH : D.LH = castBoard PH hm) :
    StopAt D t := by
  obtain ⟨CH, IH, -, -, -, hP, -⟩ := lem_span_head_incl PF PH hS hp hspan h1 h2 ht1 htM hm hw0 hw
    hconjF hconjH hcorner hsrcIncl
  exact stopAt_of_rows D (by rw [hLH]; exact hP)

/-- **The first head of a cell is a stop** (`eq:cell-blocks`): for a read `R` of the cell
`[g, y]` of the mate board with `g = k s`, the head of `bigP` at `g` has the positive rows of the
proper head at `g`, which is the initial head (`hA`, the window identification of `lem:windows`). -/
theorem stopAt_of_cell_start {W : LambdaField⟦X⟧} [NeZero (m + 1)] (D : EnterBoardData m w s)
    {C I : Finset (Fin (m + 1))} {g y : Fin (m + 1)} {p : ℕ}
    (R : CellRead jtSeries D.LH C I g y p w W) {k : ℕ} (hg : (g : ℕ) = k * s)
    (hs : (g : ℕ) + w < m + 1) (hw0 : 0 + (w + 1) ≤ m + 1)
    (hA : Operators.blk (projOp m D.LH jtSeries) 0 0 (w + 1) =
      blk (properP jtSeries D.LH g y) (g : ℕ) hs) : StopAt D k := by
  have hrows := blk_bigP_rows_zero R hs hA
  have hb : blk (bigP jtSeries D.LH) (g : ℕ) hs =
      Operators.blk (projOp m D.LH jtSeries) (k * s) (k * s) (w + 1) := by
    rw [cblk_eq_blk, bigP_eq_projOp, hg]
  rw [hb] at hrows
  refine stopAt_of_rows D ?_
  ext i j
  simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, coeffVec_one_eq_single, Pi.single_apply]
  by_cases hi : i = 0
  · subst hi
    have h0 : Operators.blk (projOp m D.LH jtSeries) 0 0 (w + 1) 0 j = 0 := by
      exact proj_blk_first_row_zero D.hH D.h0H hw0 D.cH0 j
    simp [h0]
  · simp only [hi, if_false, zero_mul]
    exact sub_eq_zero.mp (by simpa using hrows i hi j)

/-- **The opposite nonfirst differences of the two first heads** (`hopp` of the one-start case)
from the output of `lem:enter` at the window `s`: `B^+ - A^+ = e f_+ + Y`,
`B^- - A^- = e f_- - Y`. -/
theorem hopp_of_enterOut {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {Y : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField} (hY : EnterOut m w s L Y) :
    ∀ i : Fin (w + 1), i ≠ 0 → ∀ j,
      (Operators.blk (projOp m L jtSeries) s s (w + 1) -
          Operators.blk (projOp m L jtSeries) 0 0 (w + 1)) i j +
        (Operators.blk (projOp m (antiT L) jtSeries) s s (w + 1) -
          Operators.blk (projOp m (antiT L) jtSeries) 0 0 (w + 1)) i j = 0 := by
  intro i hi j
  have h1 := congrFun (congrFun hY.2.1 i) j
  have h2 := congrFun (congrFun hY.2.2.1 i) j
  simp only [Matrix.vecMulVec_apply, coeffVec_one_eq_single, Pi.single_apply, hi, if_false,
    zero_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, zero_add] at h1 h2
  rw [h1, h2]; ring

/-- **The stop dichotomy.**  If some `k >= 1` is a stop (`k = 1`: `X_1 = 0`; `k >= 2`: the first
head `k` of the run; a spanning internal head, `stopAt_of_spanning`; the first head of a cell,
`stopAt_of_cell_start`), the initial inclusion at the first internal head holds.  For `k = 1` no
signature data is used; for `k >= 2` the free-stop conclusion `hrun` (`lem_free_stop_of_boards`)
replaces the pivot at the mirror head, with the pivot of the initial heads (`hpiv0`, `hpivc`,
`pivot_of_first_rows`) and the `d`-diagonal `hUE` (`lem:unique-end`). -/
theorem incl_mate_dichotomy {d c : ℕ} (D : EnterBoardData m w s) (hw0 : 0 + (w + 1) ≤ m + 1)
    (hcd : c + d = w) (hc : 1 ≤ c) (hd : 0 < d)
    (hrz : ∀ k : Fin (w + 1), d < (k : ℕ) →
      Operators.blk (projOp m D.LH jtSeries) s s (w + 1) 0 k -
        Operators.blk (projOp m (antiT D.LH) jtSeries) s s (w + 1) 0 k = 0)
    (hrd : Operators.blk (projOp m D.LH jtSeries) s s (w + 1) 0 ⟨d, by omega⟩ -
      Operators.blk (projOp m (antiT D.LH) jtSeries) s s (w + 1) 0 ⟨d, by omega⟩ ≠ 0)
    (hpiv0 : Vz ((Operators.blk (projOp m D.LH jtSeries) 0 0 (w + 1) -
      Operators.blk (projOp m (antiT D.LH) jtSeries) 0 0 (w + 1)) *ᵥ mono w w) c)
    (hpivc : ((Operators.blk (projOp m D.LH jtSeries) 0 0 (w + 1) -
      Operators.blk (projOp m (antiT D.LH) jtSeries) 0 0 (w + 1)) *ᵥ mono w w) ⟨c, by omega⟩ =
      -(Operators.blk (projOp m D.LH jtSeries) s s (w + 1) 0 ⟨d, by omega⟩ -
        Operators.blk (projOp m (antiT D.LH) jtSeries) s s (w + 1) 0 ⟨d, by omega⟩))
    (hrun : ∀ k, 2 ≤ k → StopAt D k → ∀ Y, EnterOut m w s D.LH Y →
      (Y *ᵥ mono w w) ⟨c, by omega⟩ = 0)
    (hUE : UniqueEndDiag D d) (hk : ∃ k, 1 ≤ k ∧ StopAt D k) :
    Incl w s hw0 D.hws D.CH D.IH := by
  obtain ⟨k, hk1, hkst⟩ := hk
  rcases Nat.lt_or_ge k 2 with h | h
  · have hk1' : k = 1 := by omega
    subst hk1'
    obtain ⟨Y, hY⟩ := enter_of_data D
    have hY0 : Y = 0 := by rw [enterOut_eq_devOf D hY]; exact hkst
    exact incl_of_enterOut_lower D.hH D.h0H hw0 D.hws (by simpa using D.cH0) D.cH1 D.cH2 hY
      (fun i j _ => by rw [hY0]; rfl)
  · exact incl_mate_stop D hw0 hcd hc hd hrz hrd hpiv0 hpivc (hrun k h hkst) hUE

end SkewRestorationClock.Cell
