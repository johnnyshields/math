/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/FreeStopFamStart.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.FreeStopRun
import SkewRestorationClock.Cell.FreeStopStart

/-!
# `lem:free-stop` from the per-window board data, for a stop at a start

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`sec:cell`, `lem:free-stop`): "stop at the first `k ≥ 2` with `X_k = 0`, at latest at `a`, where
only the positive rows are used"; "The sender's before-cut and the receiver's no-later-input
positive rows suffice, even on the stopping edge"; the second paragraph of «Two free first heads»:
the rows at `a` "see no later inputs, by the cut for a free head or the border expression at a
start".

* `NoLaterRows m w a L`: the rows `1, …, w` of the window at `a` of the projection of `L` have no
  input beyond the window.
* `edgeCutSets3W_of_free_start`: the cuts of the four boards at the windows `j p`, `1 ≤ j < k`,
  as `EdgeCutSet3W`, from the free heads `1, …, k - 1` and `NoLaterRows` of the four boards at the
  stopping window `k p`.
* `lem_free_stop_of_families_start`: `lem_free_stop_of_families` for a stop at which head `k` is not
  free: only the heads `1, …, k - 1` are free and carry `lem:enter` data; at the stop the three
  named inputs are `NoLaterRows` (four boards), `hsrcK` (the positive rows of the source head at
  `k p` are the initial ones, the paired first rows agree) and `hmK` (the minus read decomposes
  with `X_k`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  PowerSeries Matrix

variable {m w : ℕ}

/-- The rows `1, …, w` of the window at `a` of the projection of `L` have no input beyond the window. -/
def NoLaterRows (m w a : ℕ) (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) : Prop :=
  ∀ i l, a + 1 ≤ i → i < a + (w + 1) → a + (w + 1) ≤ l → ext (projOp m L jtSeries) i l = 0

/-- Both cuts of the head `i p` of a free head, in the board and in its turn. -/
theorem freeHead_cut_pair {p M k : ℕ} {cov : ℕ → Prop}
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} (hm : m = M * p + w)
    (hfc : FreeHeadCuts L p w M cov) (hkM : k ≤ M)
    (hfree : ∀ i, 1 ≤ i → i < k → ¬ cov i ∧ ¬ cov (M - i)) :
    ∀ i, 1 ≤ i → i < k → IsCut L (i * p) ∧ IsCut (antiT L) (i * p) := by
  intro i h1 h2
  have rev : m + 1 - (i * p) = (M - i) * p + (w + 1) := by
    obtain ⟨t, rfl⟩ : ∃ t, M = i + t := ⟨M - i, by omega⟩
    have : (i + t) * p = i * p + t * p := Nat.add_mul _ _ _
    have e : i + t - i = t := by omega
    rw [e]; omega
  exact ⟨(hfc i (by omega) (hfree i h1 h2).1).1,
    isCut_antiT_of L (by rw [rev]; exact (hfc (M - i) (by omega) (hfree i h1 h2).2).2)⟩

/-- **The `EdgeCutSet3W` cuts of the four boards at the windows `j p`, `1 ≤ j < k`**, from the free
heads before the stop and the no-later-input rows at the stopping window. -/
theorem edgeCutSets3W_of_free_start {p M k : ℕ} {cov : ℕ → Prop}
    {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    (hm : m = M * p + w) (hfc : FreeHeadCuts LH p w M cov) (hkM : k ≤ M) (hk2 : 2 ≤ k)
    (hfree : ∀ i, 1 ≤ i → i < k → ¬ cov i ∧ ¬ cov (M - i))
    (rF : NoLaterRows m w (k * p) LF) (rG : NoLaterRows m w (k * p) (antiT LF))
    (rH : NoLaterRows m w (k * p) LH) (rK : NoLaterRows m w (k * p) (antiT LH)) :
    ∀ j, 1 ≤ j → j < k →
      (EdgeCutSet3W LF w p (j * p) ∧ EdgeCutSet3W (antiT LF) w p (j * p)) ∧
        (EdgeCutSet3W LH w p (j * p) ∧ EdgeCutSet3W (antiT LH) w p (j * p)) := by
  intro j hj1 hjk
  by_cases hj : j + 1 < k
  · have c := edgeCutSets_of_freeHeadCuts (k := k - 1) hm hfc (by omega)
      (fun i h1 h2 => hfree i h1 (by omega)) j hj1 (by omega)
    have t := edgeCutSet_transfer hF hH h0F h0H hlastF hlastH hχ c.1 c.2
    exact ⟨⟨t.1.toW3, t.2.toW3⟩, ⟨c.1.toW3, c.2.toW3⟩⟩
  · have e : j * p + p = k * p := by
      have : k = j + 1 := by omega
      rw [this, Nat.succ_mul]
    have P := freeHead_cut_pair (L := LH) hm hfc hkM hfree
    have P1 := P 1 le_rfl (by omega)
    have Pj := P j hj1 hjk
    rw [one_mul] at P1
    have t := fun {d : ℕ} (c1 : IsCut LH d) (c2 : IsCut (antiT LH) d) =>
      cutPair_transfer_back hF hH h0F h0H hlastF hlastH hχ c1 c2
    have rows : ∀ (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField),
        NoLaterRows m w (k * p) L → ∀ i l, j * p + p + 1 ≤ i → i < j * p + p + (w + 1) →
          j * p + p + (w + 1) ≤ l → ext (projOp m L jtSeries) i l = 0 := fun L r => by
      rw [e]; exact r
    exact ⟨⟨⟨(t P1.1 P1.2).1, (t Pj.1 Pj.2).1, rows _ rF⟩,
        ⟨(t P1.1 P1.2).2, (t Pj.1 Pj.2).2, rows _ rG⟩⟩,
      ⟨⟨P1.1, Pj.1, rows _ rH⟩, ⟨P1.2, Pj.2, rows _ rK⟩⟩⟩

/-- **`lem:free-stop` from the per-window board data.**  `Dj j` is the board data of `lem:enter` at the
window `j p`, `1 ≤ j ≤ k`, all over the same pair of boards; the heads `i` and `M - i`, `1 ≤ i ≤ k`, are
free (`FreeHeadCuts`); the initial blocks of source and mate agree in both reads; `eq:free-first`,
the corners, the first-row conditions and the stop `k` are as in `lem_free_stop_of_boards`. -/
theorem lem_free_stop_of_families_start {k c d p b M : ℕ} {cov : ℕ → Prop} (hcd : c + d = w) (hc : 1 ≤ c)
    (hk2 : 2 ≤ k) (hp1 : 1 ≤ p) (hm : m = M * p + w) (hkM : k ≤ M) (hb : b + w = m)
    (Dj : ∀ j, 1 ≤ j → j < k → EnterBoardData m w (j * p))
    (hLF : ∀ j h1 h2, (Dj j h1 h2).LF = (Dj 1 le_rfl hk2).LF)
    (hLH : ∀ j h1 h2, (Dj j h1 h2).LH = (Dj 1 le_rfl hk2).LH)
    (hfc : FreeHeadCuts (Dj 1 le_rfl hk2).LH p w M cov)
    (hfree : ∀ i, 1 ≤ i → i < k → ¬ cov i ∧ ¬ cov (M - i))
    (cb : IsCut (Dj 1 le_rfl hk2).LH b) (hp : PairedEndEq (Dj 1 le_rfl hk2) b)
    (hiniP : Operators.blk (projOp m (Dj 1 le_rfl hk2).LF jtSeries) 0 0 (w + 1) =
      Operators.blk (projOp m (Dj 1 le_rfl hk2).LH jtSeries) 0 0 (w + 1))
    (hiniM : Operators.blk (projOp m (antiT (Dj 1 le_rfl hk2).LF) jtSeries) 0 0 (w + 1) =
      Operators.blk (projOp m (antiT (Dj 1 le_rfl hk2).LH) jtSeries) 0 0 (w + 1))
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
        Operators.blk (projOp m (Dj 1 le_rfl hk2).LH jtSeries) 0 0 (w + 1) +
          Matrix.vecMulVec (e0 w) gp ∧
      Operators.blk (projOp m (antiT (Dj 1 le_rfl hk2).LF) jtSeries) (k * p) (k * p) (w + 1) =
        Operators.blk (projOp m (antiT (Dj 1 le_rfl hk2).LH) jtSeries) 0 0 (w + 1) +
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
  refine lem_free_stop_of_boards_start hcd hc hk2 hp1 hwin hW E D1.hF D1.hH D1.h0F D1.h0H D1.hlastF
    D1.hlastH D1.hχ (fun j h1 h2 => (cAll j h1 h2).1.1) (fun j h1 h2 => (cAll j h1 h2).1.2)
    (fun j h1 h2 => (cAll j h1 h2).2.1) (fun j h1 h2 => (cAll j h1 h2).2.2) hEA1 hEAm ?_ ?_
    (fun j => by rw [hEA1]; exact proj_blk_first_row_zero D1.hH D1.h0H hw0 D1.cH0 j)
    (fun j => by rw [hEAm]; exact proj_blk_first_row_zero hH' h0H' hw0 D1.cK0 j)
    ?_ hrz hrd (fun x hx => by rw [hET1]; exact hfreeP x hx)
    (fun x hx => by rw [hETm]; exact hfreeM x hx)
    (by rw [hET1]; exact hcornerP) (by rw [hETm]; exact hcornerM) (by rw [hEA1]; exact hstop)
  · intro j h1 h2
    by_cases hjk : j = k
    · rw [hjk]
      obtain ⟨gp, gm, e1, e2, e3⟩ := hsrcK
      exact ⟨gp, gm, by rw [hEA1]; exact e1, by rw [hEAm]; exact e2, e3⟩
    have h2' : j < k := by omega
    have hP : Operators.blk (projOp m (Dj j h1 h2').LF jtSeries) 0 0 (w + 1) =
        Operators.blk (projOp m (Dj j h1 h2').LH jtSeries) 0 0 (w + 1) := by
      rw [hLF, hLH]; exact hiniP
    have hM : Operators.blk (projOp m (antiT (Dj j h1 h2').LF) jtSeries) 0 0 (w + 1) =
        Operators.blk (projOp m (antiT (Dj j h1 h2').LH) jtSeries) 0 0 (w + 1) := by
      rw [hLF, hLH]; exact hiniM
    obtain ⟨gp, gm, e1, e2, e3⟩ := hsrc_of_data (Dj j h1 h2') hw0 hP hM
    rw [hLF j h1 h2', hLH j h1 h2'] at e1 e2
    rw [hLH j h1 h2'] at e3
    exact ⟨gp, gm, by rw [hEA1]; exact e1, by rw [hEAm]; exact e2, e3⟩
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
