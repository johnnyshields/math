/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/FreeStopFamStartRef.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.FreeStopFamStart
import SkewRestorationClock.Cell.FreeStopStartRef
import SkewRestorationClock.Cell.HsrcSource

/-!
# `lem:free-stop` at a start from a family of board data, with no identification of the initial blocks

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy» (`lem:free-stop`).

`lem_free_stop_of_families_start_ref` is `lem_free_stop_of_families_start` without `hiniP`, `hiniM`: the
source heads at the windows `j p`, `1 ≤ j < k`, are the source's own initial blocks plus a first row
(`hsrcN_of_data`), at the stopping head by the hypothesis `hsrcK` in the same form; the four cuts at
`w + 1` are the fields `cF0`, `cG0`, `cH0`, `cK0` of the board data.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  PowerSeries Matrix

variable {m w : ℕ}

theorem lem_free_stop_of_families_start_ref {k c d p b M : ℕ} {cov : ℕ → Prop} (hcd : c + d = w) (hc : 1 ≤ c)
    (hk2 : 2 ≤ k) (hp1 : 1 ≤ p) (hm : m = M * p + w) (hkM : k ≤ M) (hb : b + w = m)
    (Dj : ∀ j, 1 ≤ j → j < k → EnterBoardData m w (j * p))
    (hLF : ∀ j h1 h2, (Dj j h1 h2).LF = (Dj 1 le_rfl hk2).LF)
    (hLH : ∀ j h1 h2, (Dj j h1 h2).LH = (Dj 1 le_rfl hk2).LH)
    (hfc : FreeHeadCuts (Dj 1 le_rfl hk2).LH p w M cov)
    (hfree : ∀ i, 1 ≤ i → i < k → ¬ cov i ∧ ¬ cov (M - i))
    (cb : IsCut (Dj 1 le_rfl hk2).LH b) (hp : PairedEndEq (Dj 1 le_rfl hk2) b)
    (hrz : ∀ j, 1 ≤ j → j < k → ∀ i : Fin (w + 1), d < (i : ℕ) →
      (Operators.blk (projOp m (Dj 1 le_rfl hk2).LH jtSeries) (j * p) (j * p) (w + 1) -
        Operators.blk (projOp m (antiT (Dj 1 le_rfl hk2).LH) jtSeries) (j * p) (j * p) (w + 1))
        0 i = 0)
    (hrd : (Operators.blk (projOp m (Dj 1 le_rfl hk2).LH jtSeries) (1 * p) (1 * p) (w + 1) -
      Operators.blk (projOp m (antiT (Dj 1 le_rfl hk2).LH) jtSeries) (1 * p) (1 * p) (w + 1)) 0
        ⟨d, by omega⟩ ≠ 0)
    (hfreeP : ∀ x, rhoRow w (boardW m (Dj 1 le_rfl hk2).LH jtSeries) ⬝ᵥ x = 0 →
      Operators.blk (projOp m (Dj 1 le_rfl hk2).LH jtSeries) (1 * p) (1 * p) (w + 1) *ᵥ x =
        Operators.blk (projOp m (Dj 1 le_rfl hk2).LH jtSeries) b b (w + 1) *ᵥ x)
    (hfreeM : ∀ x, rhoRow w (boardW m (Dj 1 le_rfl hk2).LH jtSeries) ⬝ᵥ x = 0 →
      Operators.blk (projOp m (antiT (Dj 1 le_rfl hk2).LH) jtSeries) (1 * p) (1 * p) (w + 1) *ᵥ x =
        Operators.blk (projOp m (antiT (Dj 1 le_rfl hk2).LH) jtSeries) b b (w + 1) *ᵥ x)
    (hcornerP : Operators.blk (projOp m (Dj 1 le_rfl hk2).LH jtSeries) (1 * p) (1 * p) (w + 1) 0
        (Fin.last w) =
      Operators.blk (projOp m (Dj 1 le_rfl hk2).LH jtSeries) b b (w + 1) 0 (Fin.last w))
    (hcornerM : Operators.blk (projOp m (antiT (Dj 1 le_rfl hk2).LH) jtSeries) (1 * p) (1 * p) (w + 1) 0
        (Fin.last w) =
      Operators.blk (projOp m (antiT (Dj 1 le_rfl hk2).LH) jtSeries) b b (w + 1) 0 (Fin.last w))
    (hrowF : NoLaterRows m w (k * p) (Dj 1 le_rfl hk2).LF)
    (hrowG : NoLaterRows m w (k * p) (antiT (Dj 1 le_rfl hk2).LF))
    (hrowH : NoLaterRows m w (k * p) (Dj 1 le_rfl hk2).LH)
    (hrowK : NoLaterRows m w (k * p) (antiT (Dj 1 le_rfl hk2).LH))
    (hsrcK : ∃ gp gm : Fin (w + 1) → LambdaField,
      Operators.blk (projOp m (Dj 1 le_rfl hk2).LF jtSeries) (k * p) (k * p) (w + 1) =
        Operators.blk (projOp m (Dj 1 le_rfl hk2).LF jtSeries) 0 0 (w + 1) +
          Matrix.vecMulVec (e0 w) gp ∧
      Operators.blk (projOp m (antiT (Dj 1 le_rfl hk2).LF) jtSeries) (k * p) (k * p) (w + 1) =
        Operators.blk (projOp m (antiT (Dj 1 le_rfl hk2).LF) jtSeries) 0 0 (w + 1) +
          Matrix.vecMulVec (e0 w) gm ∧
      Operators.blk (projOp m (Dj 1 le_rfl hk2).LH jtSeries) (k * p) (k * p) (w + 1) 0 +
        Operators.blk (projOp m (antiT (Dj 1 le_rfl hk2).LH) jtSeries) (k * p) (k * p) (w + 1) 0 =
          gp + gm)
    (hmK : Operators.blk (projOp m (antiT (Dj 1 le_rfl hk2).LH) jtSeries) (k * p) (k * p) (w + 1) -
        Operators.blk (projOp m (antiT (Dj 1 le_rfl hk2).LH) jtSeries) 0 0 (w + 1) =
      Matrix.vecMulVec (e0 w)
        (Operators.blk (projOp m (antiT (Dj 1 le_rfl hk2).LH) jtSeries) (k * p) (k * p) (w + 1) 0) -
        devOf (Operators.blk (projOp m (Dj 1 le_rfl hk2).LH jtSeries) 0 0 (w + 1))
          (Operators.blk (projOp m (Dj 1 le_rfl hk2).LH jtSeries) (k * p) (k * p) (w + 1)))
    (hstop : devOf (Operators.blk (projOp m (Dj 1 le_rfl hk2).LH jtSeries) 0 0 (w + 1))
      (Operators.blk (projOp m (Dj 1 le_rfl hk2).LH jtSeries) (k * p) (k * p) (w + 1)) = 0) :
    (devOf (Operators.blk (projOp m (Dj 1 le_rfl hk2).LH jtSeries) 0 0 (w + 1))
      (Operators.blk (projOp m (Dj 1 le_rfl hk2).LH jtSeries) (1 * p) (1 * p) (w + 1)) *ᵥ
        mono w w) ⟨c, by omega⟩ = 0 := by
  set D1 := Dj 1 le_rfl hk2 with hD1
  have hw0 : 0 + (w + 1) ≤ m + 1 := by omega
  have hwin : ∀ j, 1 ≤ j → j ≤ k → j * p + (w + 1) ≤ m + 1 := fun j h1 h2 => by
    have := Nat.mul_le_mul_right p (show j ≤ M by omega); omega
  set E := endHeadsOfData D1 (b := b) hp with hE
  have hEA1 : E.A 1 = Operators.blk (projOp m D1.LH jtSeries) 0 0 (w + 1) :=
    endHeadsOfData_A_plus D1 hp
  have hEAm : E.A (-1) = Operators.blk (projOp m (antiT D1.LH) jtSeries) 0 0 (w + 1) :=
    endHeadsOfData_A_minus D1 hb cb hp
  have hET1 : E.T 1 = Operators.blk (projOp m D1.LH jtSeries) b b (w + 1) :=
    endHeadsOfData_T_plus D1 hp
  have hETm : E.T (-1) = Operators.blk (projOp m (antiT D1.LH) jtSeries) b b (w + 1) :=
    endHeadsOfData_T_minus D1 hb hp
  have hW := constantCoeff_boardW_ne_zero D1.hH D1.h0H D1.hlastH
  obtain ⟨hF', h0F', -⟩ := board_antiT D1.hF D1.h0F D1.hlastF
  obtain ⟨hH', h0H', -⟩ := board_antiT D1.hH D1.h0H D1.hlastH
  have cAll := edgeCutSets3W_of_free_start D1.hF D1.hH D1.h0F D1.h0H D1.hlastF D1.hlastH D1.hχ hm
    hfc hkM hk2 hfree hrowF hrowG hrowH hrowK
  refine lem_free_stop_of_boards_start_ref hcd hc hk2 hp1 hwin hW E D1.hF D1.hH D1.h0F D1.h0H D1.hlastF
    D1.hlastH D1.hχ D1.cF0 D1.cG0 D1.cH0 D1.cK0 (fun j h1 h2 => (cAll j h1 h2).1.1) (fun j h1 h2 => (cAll j h1 h2).1.2)
    (fun j h1 h2 => (cAll j h1 h2).2.1) (fun j h1 h2 => (cAll j h1 h2).2.2) hEA1 hEAm ?_ ?_
    (fun j => by rw [hEA1]; exact proj_blk_first_row_zero D1.hH D1.h0H hw0 D1.cH0 j)
    (fun j => by rw [hEAm]; exact proj_blk_first_row_zero hH' h0H' hw0 D1.cK0 j)
    ?_ hrz hrd (fun x hx => by rw [hET1]; exact hfreeP x hx)
    (fun x hx => by rw [hETm]; exact hfreeM x hx)
    (by rw [hET1]; exact hcornerP) (by rw [hETm]; exact hcornerM) (by rw [hEA1]; exact hstop)
  · intro j h1 h2
    by_cases hjk : j = k
    · rw [hjk]
      exact hsrcK
    have h2' : j < k := by omega
    obtain ⟨gp, gm, e1, e2, e3⟩ := hsrcN_of_data (Dj j h1 h2') hw0
    rw [hLF j h1 h2'] at e1 e2
    rw [hLH j h1 h2'] at e3
    exact ⟨gp, gm, e1, e2, e3⟩
  · intro j h1 h2
    by_cases hjk : j = k
    · rw [hjk, hEAm, hEA1]; exact hmK
    have h2' : j < k := by omega
    obtain ⟨e1, -⟩ := free_stop_enter_of_data (Dj j h1 h2')
    rw [hLH j h1 h2'] at e1
    rw [hEAm, hEA1]; exact e1
  · intro j h1 h2 u x
    obtain ⟨-, e2⟩ := free_stop_enter_of_data (Dj j h1 h2)
    rw [hLH j h1 h2] at e2
    rw [hEA1]; exact e2 u x

end SkewRestorationClock.Cell
