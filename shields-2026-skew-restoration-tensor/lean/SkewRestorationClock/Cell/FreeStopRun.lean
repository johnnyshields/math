/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/FreeStopRun.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.FreeStopSrc
import SkewRestorationClock.Cell.FreeStopPivot
import SkewRestorationClock.Cell.FreeStopBoards

/-!
# `lem:free-stop` from the per-window board data

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`lem:free-stop`): "`[z^c] X_1 e_w = 0`" for a stop at `k`.

`edgeCutSet_transfer`: the `EdgeCutSet` cuts of the mate boards at a position are those of the source
boards.  `lem_free_stop_of_families`: `lem_free_stop_of_boards` with its source data, its `lem:enter`
data and its cuts produced from a family of `EnterBoardData` at the windows `j p`, `1 ≤ j ≤ k`
(`hsrc_of_data`, `free_stop_enter_of_data`, `edgeCutSets_of_freeHeadCuts`, `cutPair_transfer_back`), and
its end heads from `endHeadsOfData`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  PowerSeries Matrix

variable {m w : ℕ}

/-- The source boards have the `EdgeCutSet` cuts of the mate boards. -/
theorem edgeCutSet_transfer {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries)) {p a : ℕ}
    (cH : EdgeCutSet LH w p a) (cK : EdgeCutSet (antiT LH) w p a) :
    EdgeCutSet LF w p a ∧ EdgeCutSet (antiT LF) w p a := by
  have t := fun {d : ℕ} (c1 : IsCut LH d) (c2 : IsCut (antiT LH) d) =>
    cutPair_transfer_back hF hH h0F h0H hlastF hlastH hχ c1 c2
  exact ⟨⟨(t cH.s_cut cK.s_cut).1, (t cH.s_end cK.s_end).1, (t cH.a_cut cK.a_cut).1,
      (t cH.a_end cK.a_end).1⟩,
    ⟨(t cH.s_cut cK.s_cut).2, (t cH.s_end cK.s_end).2, (t cH.a_cut cK.a_cut).2,
      (t cH.a_end cK.a_end).2⟩⟩

/-- **`lem:free-stop` from the per-window board data.**  `Dj j` is the board data of `lem:enter` at the
window `j p`, `1 ≤ j ≤ k`, all over the same pair of boards; the heads `i` and `M - i`, `1 ≤ i ≤ k`, are
free (`FreeHeadCuts`); the initial blocks of source and mate agree in both reads; `eq:free-first`,
the corners, the first-row conditions and the stop `k` are as in `lem_free_stop_of_boards`. -/
theorem lem_free_stop_of_families {k c d p b M : ℕ} {cov : ℕ → Prop} (hcd : c + d = w) (hc : 1 ≤ c)
    (hk : 1 ≤ k) (hp1 : 1 ≤ p) (hm : m = M * p + w) (hkM : k ≤ M) (hb : b + w = m)
    (Dj : ∀ j, 1 ≤ j → j ≤ k → EnterBoardData m w (j * p))
    (hLF : ∀ j h1 h2, (Dj j h1 h2).LF = (Dj 1 le_rfl hk).LF)
    (hLH : ∀ j h1 h2, (Dj j h1 h2).LH = (Dj 1 le_rfl hk).LH)
    (hfc : FreeHeadCuts (Dj 1 le_rfl hk).LH p w M cov)
    (hfree : ∀ i, 1 ≤ i → i ≤ k → ¬ cov i ∧ ¬ cov (M - i))
    (cb : IsCut (Dj 1 le_rfl hk).LH b) (hp : PairedEndEq (Dj 1 le_rfl hk) b)
    (hiniP : Operators.blk (projOp m (Dj 1 le_rfl hk).LF jtSeries) 0 0 (w + 1) =
      Operators.blk (projOp m (Dj 1 le_rfl hk).LH jtSeries) 0 0 (w + 1))
    (hiniM : Operators.blk (projOp m (antiT (Dj 1 le_rfl hk).LF) jtSeries) 0 0 (w + 1) =
      Operators.blk (projOp m (antiT (Dj 1 le_rfl hk).LH) jtSeries) 0 0 (w + 1))
    (hrz : ∀ j, 1 ≤ j → j ≤ k → ∀ i : Fin (w + 1), d < (i : ℕ) →
      (Operators.blk (projOp m (Dj 1 le_rfl hk).LH jtSeries) (j * p) (j * p) (w + 1) -
        Operators.blk (projOp m (antiT (Dj 1 le_rfl hk).LH) jtSeries) (j * p) (j * p) (w + 1))
        0 i = 0)
    (hrd : (Operators.blk (projOp m (Dj 1 le_rfl hk).LH jtSeries) (1 * p) (1 * p) (w + 1) -
      Operators.blk (projOp m (antiT (Dj 1 le_rfl hk).LH) jtSeries) (1 * p) (1 * p) (w + 1)) 0
        ⟨d, by omega⟩ ≠ 0)
    (hfreeP : ∀ x, rhoRow w (boardW m (Dj 1 le_rfl hk).LH jtSeries) ⬝ᵥ x = 0 →
      Operators.blk (projOp m (Dj 1 le_rfl hk).LH jtSeries) (1 * p) (1 * p) (w + 1) *ᵥ x =
        Operators.blk (projOp m (Dj 1 le_rfl hk).LH jtSeries) b b (w + 1) *ᵥ x)
    (hfreeM : ∀ x, rhoRow w (boardW m (Dj 1 le_rfl hk).LH jtSeries) ⬝ᵥ x = 0 →
      Operators.blk (projOp m (antiT (Dj 1 le_rfl hk).LH) jtSeries) (1 * p) (1 * p) (w + 1) *ᵥ x =
        Operators.blk (projOp m (antiT (Dj 1 le_rfl hk).LH) jtSeries) b b (w + 1) *ᵥ x)
    (hcornerP : Operators.blk (projOp m (Dj 1 le_rfl hk).LH jtSeries) (1 * p) (1 * p) (w + 1) 0
        (Fin.last w) =
      Operators.blk (projOp m (Dj 1 le_rfl hk).LH jtSeries) b b (w + 1) 0 (Fin.last w))
    (hcornerM : Operators.blk (projOp m (antiT (Dj 1 le_rfl hk).LH) jtSeries) (1 * p) (1 * p) (w + 1) 0
        (Fin.last w) =
      Operators.blk (projOp m (antiT (Dj 1 le_rfl hk).LH) jtSeries) b b (w + 1) 0 (Fin.last w))
    (hstop : devOf (Operators.blk (projOp m (Dj 1 le_rfl hk).LH jtSeries) 0 0 (w + 1))
      (Operators.blk (projOp m (Dj 1 le_rfl hk).LH jtSeries) (k * p) (k * p) (w + 1)) = 0) :
    (devOf (Operators.blk (projOp m (Dj 1 le_rfl hk).LH jtSeries) 0 0 (w + 1))
      (Operators.blk (projOp m (Dj 1 le_rfl hk).LH jtSeries) (1 * p) (1 * p) (w + 1)) *ᵥ
        mono w w) ⟨c, by omega⟩ = 0 := by
  set D1 := Dj 1 le_rfl hk with hD1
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
  have cHK := edgeCutSets_of_freeHeadCuts hm hfc hkM hfree
  have cFG : ∀ j, 1 ≤ j → j < k → EdgeCutSet D1.LF w p (j * p) ∧
      EdgeCutSet (antiT D1.LF) w p (j * p) := fun j h1 h2 =>
    edgeCutSet_transfer D1.hF D1.hH D1.h0F D1.h0H D1.hlastF D1.hlastH D1.hχ (cHK j h1 h2).1
      (cHK j h1 h2).2
  refine lem_free_stop_of_boards hcd hc hk hp1 hwin hW E D1.hF D1.hH D1.h0F D1.h0H D1.hlastF
    D1.hlastH D1.hχ (fun j h1 h2 => (cFG j h1 h2).1) (fun j h1 h2 => (cFG j h1 h2).2)
    (fun j h1 h2 => (cHK j h1 h2).1) (fun j h1 h2 => (cHK j h1 h2).2) hEA1 hEAm ?_ ?_
    (fun j => by rw [hEA1]; exact proj_blk_first_row_zero D1.hH D1.h0H hw0 D1.cH0 j)
    (fun j => by rw [hEAm]; exact proj_blk_first_row_zero hH' h0H' hw0 D1.cK0 j)
    ?_ hrz hrd (fun x hx => by rw [hET1]; exact hfreeP x hx)
    (fun x hx => by rw [hETm]; exact hfreeM x hx)
    (by rw [hET1]; exact hcornerP) (by rw [hETm]; exact hcornerM) (by rw [hEA1]; exact hstop)
  · intro j h1 h2
    have hP : Operators.blk (projOp m (Dj j h1 h2).LF jtSeries) 0 0 (w + 1) =
        Operators.blk (projOp m (Dj j h1 h2).LH jtSeries) 0 0 (w + 1) := by
      rw [hLF, hLH]; exact hiniP
    have hM : Operators.blk (projOp m (antiT (Dj j h1 h2).LF) jtSeries) 0 0 (w + 1) =
        Operators.blk (projOp m (antiT (Dj j h1 h2).LH) jtSeries) 0 0 (w + 1) := by
      rw [hLF, hLH]; exact hiniM
    obtain ⟨gp, gm, e1, e2, e3⟩ := hsrc_of_data (Dj j h1 h2) hw0 hP hM
    rw [hLF j h1 h2, hLH j h1 h2] at e1 e2
    rw [hLH j h1 h2] at e3
    exact ⟨gp, gm, by rw [hEA1]; exact e1, by rw [hEAm]; exact e2, e3⟩
  · intro j h1 h2
    obtain ⟨e1, -⟩ := free_stop_enter_of_data (Dj j h1 h2)
    rw [hLH j h1 h2] at e1
    rw [hEAm, hEA1]; exact e1
  · intro j h1 h2 u x
    obtain ⟨-, e2⟩ := free_stop_enter_of_data (Dj j h1 h2)
    rw [hLH j h1 h2] at e2
    rw [hEA1]; exact e2 u x

/-- **`hrun` of `FirstRowStop` from the free-stop conclusion.**  Every deviation of `lem:enter` at the
window `s` is the deviation `devOf` of the first head. -/
theorem hrun_of_free_stop {s : ℕ} (D : EnterBoardData m w s) {c : ℕ} (hc : c < w + 1)
    (hfs : ∀ k, 2 ≤ k → StopAt D k →
      (devOf (Operators.blk (projOp m D.LH jtSeries) 0 0 (w + 1))
        (Operators.blk (projOp m D.LH jtSeries) (1 * s) (1 * s) (w + 1)) *ᵥ mono w w) ⟨c, hc⟩ = 0) :
    ∀ k, 2 ≤ k → StopAt D k → ∀ Y, EnterOut m w s D.LH Y → (Y *ᵥ mono w w) ⟨c, hc⟩ = 0 := by
  intro k hk hst Y hY
  rw [enterOut_eq_devOf D hY]
  exact hfs k hk hst

end SkewRestorationClock.Cell
