/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/FreeStopSrc.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.FreeStopEnd
import SkewRestorationClock.Cell.FreeStopCuts
import SkewRestorationClock.Cell.FreeStopData
import SkewRestorationClock.Cell.FreeStopSpan
import SkewRestorationClock.Operators.EnterObserved
import SkewRestorationClock.Domino.PrefixCyc3

/-!
# The source data of `lem:free-stop` for the windows before the stop

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`lem:free-stop`, `prop:admission`): "On the source only first-row modifications occur"; "before the
stop, on the source both heads are the nonspanning neutral choice".

* `hsrc_of_data`: for the board data `D` at a window `a`, with the heads of the source and of the mate at
  the window `0` equal in both reads (`hiniP`, `hiniM`: the initial windows of the source and of the
  mate), the principal blocks of the source at `a` are the initial block plus a first row, in both
  reads (`proj_blk_row_eq` with the source inclusions of `D`), and the paired first rows of the mate
  equal those of the source (`enter_observed_first` at `u = 1`).  This is the `hsrc` of
  `lem_free_stop_of_boards` at one window.
* `edgeCutSets_of_freeHeadCuts`: the `EdgeCutSet` cuts of the mate board and of its turn at the
  windows `j p`, `1 ≤ j < k`, from `FreeHeadCuts` when the heads `i` and `M - i`, `1 ≤ i ≤ k`, are free.
* `edgeCutSet_transfer`: the source boards have the same cuts as the mate boards.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  PowerSeries Matrix

variable {m w s : ℕ}

/-- The first-row sums of the four heads at a window, from the paired identity at `u = 1`. -/
theorem first_row_sum_of_data (D : EnterBoardData m w s) (j : Fin (w + 1)) :
    Operators.blk (projOp m D.LH jtSeries) s s (w + 1) 0 j +
        Operators.blk (projOp m (antiT D.LH) jtSeries) s s (w + 1) 0 j =
      Operators.blk (projOp m D.LF jtSeries) s s (w + 1) 0 j +
        Operators.blk (projOp m (antiT D.LF) jtSeries) s s (w + 1) 0 j := by
  obtain ⟨hf, -⟩ := enter_observed_first D.hF D.hH D.h0F D.h0H D.hlastF D.hlastH D.hχ D.hws D.cF1
    D.cF2 D.cF0 D.cG1 D.cG2 D.cG0 D.cH1 D.cH2 D.cH0 D.cK1 D.cK2 D.cK0 D.hs1
    (fun k hk1 hkm => by
      obtain ⟨Dk, hD⟩ := Ribbon.exists_variation m k hk1 hkm
      exact ⟨Dk, hD⟩)
  have := hf 1 ((X : LambdaField⟦X⟧) ^ (j : ℕ))
  simp only [one_mul, fapp, Domino.coeffVec_X_pow, dotProduct_single, mul_one] at this
  exact this

/-- **`hsrc` of `lem:free-stop` at one window.** -/
theorem hsrc_of_data (D : EnterBoardData m w s) (hw0 : 0 + (w + 1) ≤ m + 1)
    (hiniP : Operators.blk (projOp m D.LF jtSeries) 0 0 (w + 1) =
      Operators.blk (projOp m D.LH jtSeries) 0 0 (w + 1))
    (hiniM : Operators.blk (projOp m (antiT D.LF) jtSeries) 0 0 (w + 1) =
      Operators.blk (projOp m (antiT D.LH) jtSeries) 0 0 (w + 1)) :
    ∃ gp gm : Fin (w + 1) → LambdaField,
      Operators.blk (projOp m D.LF jtSeries) s s (w + 1) =
        Operators.blk (projOp m D.LH jtSeries) 0 0 (w + 1) + Matrix.vecMulVec (e0 w) gp ∧
      Operators.blk (projOp m (antiT D.LF) jtSeries) s s (w + 1) =
        Operators.blk (projOp m (antiT D.LH) jtSeries) 0 0 (w + 1) +
          Matrix.vecMulVec (e0 w) gm ∧
      Operators.blk (projOp m D.LH jtSeries) s s (w + 1) 0 +
        Operators.blk (projOp m (antiT D.LH) jtSeries) s s (w + 1) 0 = gp + gm := by
  obtain ⟨hF', h0F', -⟩ := board_antiT D.hF D.h0F D.hlastF
  obtain ⟨hH', h0H', -⟩ := board_antiT D.hH D.h0H D.hlastH
  have rowP := proj_blk_row_eq D.hF hF' D.h0F h0F' D.hws D.cF1 D.cF2 D.cF0 D.hIp D.hCp
  have rowM : ∀ i : Fin (w + 1), i ≠ 0 → ∀ j,
      Operators.blk (projOp m (antiT D.LF) jtSeries) s s (w + 1) i j =
        Operators.blk (projOp m (antiT D.LF) jtSeries) 0 0 (w + 1) i j := by
    have hFF : IsPaddedInverse (mulMat m jtSeries) (antiT (antiT D.LF)) D.CF D.IF := by
      rw [antiT_antiT]; exact D.hF
    exact proj_blk_row_eq hF' hFF h0F' D.h0F D.hws D.cG1 D.cG2 D.cG0 D.hIm D.hCm
  have zP := proj_blk_first_row_zero D.hF D.h0F hw0 D.cF0
  have zM := proj_blk_first_row_zero hF' h0F' hw0 D.cG0
  refine ⟨fun j => Operators.blk (projOp m D.LF jtSeries) s s (w + 1) 0 j,
    fun j => Operators.blk (projOp m (antiT D.LF) jtSeries) s s (w + 1) 0 j, ?_, ?_, ?_⟩
  · ext i j
    simp only [Matrix.add_apply, Matrix.vecMulVec_apply, e0, Pi.single_apply]
    by_cases hi : i = 0
    · subst hi; simp [← hiniP, zP]
    · simp [hi, ← hiniP, rowP i hi j]
  · ext i j
    simp only [Matrix.add_apply, Matrix.vecMulVec_apply, e0, Pi.single_apply]
    by_cases hi : i = 0
    · subst hi; simp [← hiniM, zM]
    · simp [hi, ← hiniM, rowM i hi j]
  · funext j
    simp only [Pi.add_apply]
    exact first_row_sum_of_data D j

/-- **The `EdgeCutSet` cuts of a board and of its turn at the windows `j p`, `1 ≤ j < k`, from the
free heads.**  `m = M p + w`; the heads `i` and `M - i`, `1 ≤ i ≤ k`, are free. -/
theorem edgeCutSets_of_freeHeadCuts {p M k : ℕ} {cov : ℕ → Prop}
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} (hm : m = M * p + w)
    (hfc : FreeHeadCuts L p w M cov) (hkM : k ≤ M)
    (hfree : ∀ i, 1 ≤ i → i ≤ k → ¬ cov i ∧ ¬ cov (M - i)) :
    ∀ j, 1 ≤ j → j < k → EdgeCutSet L w p (j * p) ∧ EdgeCutSet (antiT L) w p (j * p) := by
  intro j hj1 hjk
  have rev : ∀ i, i ≤ M → m + 1 - (i * p) = (M - i) * p + (w + 1) := by
    intro i hi
    obtain ⟨t, rfl⟩ : ∃ t, M = i + t := ⟨M - i, by omega⟩
    have : (i + t) * p = i * p + t * p := Nat.add_mul _ _ _
    have e : i + t - i = t := by omega
    rw [e]; omega
  have rev' : ∀ i, i ≤ M → m + 1 - (i * p + (w + 1)) = (M - i) * p := by
    intro i hi
    have := rev i hi
    omega
  have c : ∀ i, 1 ≤ i → i ≤ k → IsCut L (i * p) ∧ IsCut L (i * p + (w + 1)) :=
    fun i h1 h2 => hfc i (by omega) (hfree i h1 h2).1
  have d : ∀ i, 1 ≤ i → i ≤ k → IsCut L ((M - i) * p) ∧ IsCut L ((M - i) * p + (w + 1)) :=
    fun i h1 h2 => hfc (M - i) (by omega) (hfree i h1 h2).2
  have aE : (j + 1) * p = j * p + p := Nat.succ_mul _ _
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · simpa using (c 1 le_rfl (by omega)).1
  · simpa using (c 1 le_rfl (by omega)).2
  · exact (c j hj1 hjk.le).1
  · have := (c (j + 1) (by omega) (by omega)).2
    rwa [aE] at this
  · have e := rev 1 (by omega)
    rw [one_mul] at e
    exact isCut_antiT_of L (by rw [e]; exact (d 1 le_rfl (by omega)).2)
  · have e := rev' 1 (by omega)
    rw [one_mul] at e
    exact isCut_antiT_of L (by rw [e]; simpa using (d 1 le_rfl (by omega)).1)
  · exact isCut_antiT_of L (by rw [rev j (by omega)]; exact (d j hj1 hjk.le).2)
  · refine isCut_antiT_of L ?_
    have e : j * p + p + (w + 1) = (j + 1) * p + (w + 1) := by rw [aE]
    rw [e, rev' (j + 1) (by omega)]
    exact (d (j + 1) (by omega) (by omega)).1

/-- **The source boards have the cuts of the mate boards.**  Two proper boards of `M_𝓗` with the same
terminal value: cuts of the mate board and of its turn at a position are cuts of the source board and
of its turn. -/
theorem cutPair_transfer_back {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries)) {d : ℕ}
    (c1 : IsCut LH d) (c2 : IsCut (antiT LH) d) : IsCut LF d ∧ IsCut (antiT LF) d :=
  isCut_transfer hH hF h0H h0F hlastH hlastF hχ.symm c1 c2

/-- **`hm` and `hpolar` of `lem:free-stop` at one window from `lem:enter`.**  At the window `s` of the board
data, with `Y` the deviation of `lem:enter`, which is the deviation `devOf` of the plus head. -/
theorem free_stop_enter_of_data (D : EnterBoardData m w s) :
    Operators.blk (projOp m (antiT D.LH) jtSeries) s s (w + 1) -
        Operators.blk (projOp m (antiT D.LH) jtSeries) 0 0 (w + 1) =
      Matrix.vecMulVec (e0 w) (Operators.blk (projOp m (antiT D.LH) jtSeries) s s (w + 1) 0) -
        devOf (Operators.blk (projOp m D.LH jtSeries) 0 0 (w + 1))
          (Operators.blk (projOp m D.LH jtSeries) s s (w + 1)) ∧
    ∀ u x : LambdaField⟦X⟧,
      2 * Matrix.trace (mulMat w u * devOf (Operators.blk (projOp m D.LH jtSeries) 0 0 (w + 1))
          (Operators.blk (projOp m D.LH jtSeries) s s (w + 1)) * mulMat w x *
        devOf (Operators.blk (projOp m D.LH jtSeries) 0 0 (w + 1))
          (Operators.blk (projOp m D.LH jtSeries) s s (w + 1))) =
        Matrix.trace ((mulMat w x * mulMat w (act (Operators.blk (projOp m D.LH jtSeries) s s (w + 1) -
            Operators.blk (projOp m (antiT D.LH) jtSeries) s s (w + 1)) u) +
            mulMat w u * mulMat w (act (Operators.blk (projOp m D.LH jtSeries) s s (w + 1) -
              Operators.blk (projOp m (antiT D.LH) jtSeries) s s (w + 1)) x)) *
          devOf (Operators.blk (projOp m D.LH jtSeries) 0 0 (w + 1))
            (Operators.blk (projOp m D.LH jtSeries) s s (w + 1))) -
          fapp ((Operators.blk (projOp m D.LH jtSeries) s s (w + 1) -
            Operators.blk (projOp m (antiT D.LH) jtSeries) s s (w + 1)) 0)
            (x * act (devOf (Operators.blk (projOp m D.LH jtSeries) 0 0 (w + 1))
              (Operators.blk (projOp m D.LH jtSeries) s s (w + 1))) u) := by
  obtain ⟨Y, hY⟩ := enter_of_data D
  have hYd := enterOut_eq_devOf D hY
  rw [one_mul] at hYd
  obtain ⟨-, -, hmin, -, hpol⟩ := hY
  rw [← hYd]
  refine ⟨?_, hpol⟩
  rw [hmin, coeffVec_one_eq_e0_data]
  ext i j
  simp [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply]
  ring

end SkewRestorationClock.Cell
