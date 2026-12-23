/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2Boards.lean (dependency closure of the cell admission)
import SkewRestorationClock.Compensation.Comp2Rows
import SkewRestorationClock.Compensation.LastColumn
import SkewRestorationClock.Operators.UniqueEndChange

/-!
# The row test from the two boards

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`sec:compensation`, `lem:last-column`): "The first nonzero output row `r` of `X` has a nonzero entry
at a column at least `r`.  Undo the common lower triangular gauges of the two actual weak squares.
...  Lower triangular gauges preserve this test at the first nonzero row."

A deviation `X_i = B_i^+ - A` at a doubly nonspanning pair (`λ_i^+ = 0`) is the difference of the
heads of two boards under the common gauges: `X_i = M_a (L - L') M_b`, where `L`, `L'` are the padded
inverses (`HeadBoard.L`) of the actual head and of the native reference, and `a`, `b` have nonzero
constant terms (`M_{1/U}` and `M_V` of the reading).  Then `X_i` has the row test `FirstRowReach`
(`firstRowReach_of_boards`), and the minus reading gives it for `-X_i` and hence for `X_i`
(`firstRowReach_of_boards_minus`).  `lem_last_column_of_boards` assembles the last-column lemma for a
run whose first deviation is such a difference.

The comparison of the two boards is the statement `first_diff_reach` on two padded inverses of the
same lower triangular matrix: only the flags `(L M)_{jj} = [j ∈ C]`, `(M L)_{jj} = [j ∈ I]` and the
invertibility of the selected squares enter, so the weakness of the selections is not used.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open PowerSeries Matrix SkewRestorationClock.Operators

/-- `FirstRowReach` for the difference of the padded inverses of two heads. -/
theorem firstRowReach_headBoards {w : ℕ} (H H' : HeadBoard w) :
    FirstRowReach (H.L - H'.L) := by
  intro r hrows hne
  have hM : ∀ i c : Fin (w + 1), i < c → mulMat w jtSeries i c = 0 := by
    intro i c h
    have : ¬ ((c : Fin (w + 1)) : ℕ) ≤ (i : ℕ) := by
      have := Fin.lt_def.mp h
      omega
    simp [mulMat_apply, this]
  obtain ⟨c, hc⟩ := hne
  obtain ⟨c', hc'r, hc'⟩ := first_diff_reach hM H.hL H'.hL r
    (fun r' hr' c'' => by
      have := hrows r' hr' c''
      simpa [Matrix.sub_apply, sub_eq_zero] using this)
    ⟨c, by simpa [Matrix.sub_apply, sub_eq_zero] using hc⟩
  exact ⟨c', hc'r, by simpa [Matrix.sub_apply, sub_eq_zero] using hc'⟩

/-- **The row test for a deviation that is the gauged difference of two boards.** -/
theorem firstRowReach_of_boards {w : ℕ} {W : LambdaField⟦X⟧} {M : ℕ} (S : HeadSplit w W M)
    (i : ℕ) (hlam : S.lamP i = 0) (H H' : HeadBoard w) {a b : LambdaField⟦X⟧}
    (ha : constantCoeff a ≠ 0) (hb : constantCoeff b ≠ 0)
    (hBp : S.Bp i = mulMat w a * H.L * mulMat w b)
    (hA : S.A = mulMat w a * H'.L * mulMat w b) : FirstRowReach (S.X i) := by
  have hX : S.X i = mulMat w a * (H.L - H'.L) * mulMat w b := by
    have h1 := S.plus i
    rw [hlam, zero_smul, add_zero, hBp, hA] at h1
    rw [Matrix.mul_sub, Matrix.sub_mul]
    exact (sub_eq_iff_eq_add'.mpr h1).symm ▸ by abel
  rw [hX]
  exact firstRowReach_gauged ha hb _ (firstRowReach_headBoards H H')

theorem firstRowReach_neg {w : ℕ} {K : Type*} [Field K]
    {X : Matrix (Fin (w + 1)) (Fin (w + 1)) K} (h : FirstRowReach (-X)) : FirstRowReach X := by
  intro r hrows hne
  obtain ⟨c, hcr, hc⟩ := h r (fun r' hr' c => by simp [hrows r' hr' c]) (by
    obtain ⟨c, hc⟩ := hne
    exact ⟨c, by simpa using hc⟩)
  exact ⟨c, hcr, by simpa using hc⟩

/-- **The row test from the minus reading.**  The deviation of the minus head is `-X_i`. -/
theorem firstRowReach_of_boards_minus {w : ℕ} {W : LambdaField⟦X⟧} {M : ℕ} (S : HeadSplit w W M)
    (i : ℕ) (hlam : S.lamM i = 0) (H H' : HeadBoard w) {a b : LambdaField⟦X⟧}
    (ha : constantCoeff a ≠ 0) (hb : constantCoeff b ≠ 0)
    (hBm : S.Bm i = mulMat w a * H.L * mulMat w b)
    (hB : S.B = mulMat w a * H'.L * mulMat w b) : FirstRowReach (S.X i) := by
  apply firstRowReach_neg
  have hX : -S.X i = mulMat w a * (H.L - H'.L) * mulMat w b := by
    have h1 : S.Bm i = S.B - S.X i := by
      have := S.minus i
      rw [hlam, zero_smul, add_zero] at this
      exact this
    have h3 : -S.X i = S.Bm i - S.B := by
      rw [h1]; abel
    rw [h3, hBm, hB, Matrix.mul_sub, Matrix.sub_mul]
  rw [hX]
  exact firstRowReach_gauged ha hb _ (firstRowReach_headBoards H H')

/-- **`lem:last-column` for a run whose first deviation is the gauged difference of two boards.** -/
theorem lem_last_column_of_boards [CharZero LambdaField] {W : LambdaField⟦X⟧} {M : ℕ} {w : ℕ}
    (hW : constantCoeff W ≠ 0) (S : HeadSplit w W M)
    (Xs : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField) (i m : ℕ) (hm : 1 ≤ m)
    (R : RunData S Xs i m) (hne : Xs i ≠ 0) (H H' : HeadBoard w) {a b : LambdaField⟦X⟧}
    (ha : constantCoeff a ≠ 0) (hb : constantCoeff b ≠ 0)
    (hX : Xs i = mulMat w a * (H.L - H'.L) * mulMat w b) :
    ¬ ∀ u x : LambdaField⟦X⟧, rhoRow w W ⬝ᵥ coeffVec w u = 0 → rhoRow w W ⬝ᵥ coeffVec w x = 0 →
      Xs i *ᵥ (S.U u *ᵥ coeffVec w x) = 0 := by
  refine lem_last_column hW S Xs i m hm R hne ?_
  rw [hX]
  exact firstRowReach_gauged ha hb _ (firstRowReach_headBoards H H')

end SkewRestorationClock.Compensation
