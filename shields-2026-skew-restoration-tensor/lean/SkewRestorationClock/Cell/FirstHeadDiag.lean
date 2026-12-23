/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/FirstHeadDiag.lean (dependency closure of the cell admission)
import SkewRestorationClock.Cell.AdmissionCases
import SkewRestorationClock.Operators.UniqueEndEnter

/-!
# The `d`-diagonal of the first head from the start indicators

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`sec:cell`, `prop:admission`): "Hence the changes off the first row sum to zero.  For `d > 0` these
changes are the residues on the `d`-diagonal of the row-deleted difference.  The double pole
coefficient in `eq:top-square` makes their sum of squares zero, so each vanishes."

`diag_zero_of_starts` is `Operators.unique_end_diag_zero_enter` for the first internal head
(`HP`, `HM`: the plus and minus first heads, `H0P`: the initial plus head) with the entries above
the displacement `d` removed by `upper_zero_above`: the only hypothesis on the heads beyond the
output of `lem:enter` is `hst`, the equality of the start indicators of the first head and the
initial head at the colors of span `d`.  `hst` is the content of the owner count: the first head has
the `m` starts of the reflected opposite cap and the start at `c`, which are the starts of the
owning initial cap.

* `diag_zero_of_starts`: the zero `d`-diagonal in the form of `first_head_lower_of_diag`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open PowerSeries Matrix SkewRestorationClock.Operators

/-- **The `d`-diagonal of `X_1` from the start indicators.**  Gauged first heads
`B^± = M_{u^±} L^± M_{v^±}` (`HP`, `HM`) and initial head `A^+ = M_{u^+} L_0 M_{v^+}` (`H0P`) with
`B^+ - A^+ = e f_+ + X`, `X` with zero first row, `eq:polar` for `(D', X)`, `D' = B^+ - B^-`; the
bare first rows of `HP`, `HM` vanish above `d` (span bound); `hst`: equal start indicators of the
first head and the initial head at the colors of span `d`. -/
theorem diag_zero_of_starts {w : ℕ} (HP HM H0P : HeadBoard w) (uP vP uM vM : LambdaField⟦X⟧)
    (huP : constantCoeff uP = 1) (hvP : constantCoeff vP = 1)
    (huM : constantCoeff uM = 1) (hvM : constantCoeff vM = 1) (d : ℕ) (hd : 0 < d)
    (hdw : d < w + 1)
    (hrowP : ∀ y : Fin (w + 1), d < (y : ℕ) → HP.L 0 y = 0)
    (hrowM : ∀ y : Fin (w + 1), d < (y : ℕ) → HM.L 0 y = 0)
    (X : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField) (hX0 : ∀ j, X 0 j = 0)
    (hp : mulMat w uP * HP.L * mulMat w vP - mulMat w uP * H0P.L * mulMat w vP =
      Matrix.vecMulVec (coeffVec w (1 : LambdaField⟦X⟧)) ((mulMat w uP * HP.L * mulMat w vP) 0) +
        (1 : LambdaField) • X)
    (hpolar : ∀ u x : LambdaField⟦X⟧,
      2 * Matrix.trace (mulMat w u * X * mulMat w x * X) =
        Matrix.trace ((mulMat w x * mulMat w (act (mulMat w uP * HP.L * mulMat w vP -
              mulMat w uM * HM.L * mulMat w vM) u) +
            mulMat w u * mulMat w (act (mulMat w uP * HP.L * mulMat w vP -
              mulMat w uM * HM.L * mulMat w vM) x)) * X) -
          fapp ((mulMat w uP * HP.L * mulMat w vP) 0 - (mulMat w uM * HM.L * mulMat w vM) 0)
            (x * act X u))
    (hst : ∀ E : PoleExp, (E.b : ℕ) = d → ∀ l, HP.start E.s l = H0P.start E.s l)
    (hH0 : ∀ j, (mulMat w uP * H0P.L * mulMat w vP) 0 j = 0) :
    ∀ i j : Fin (w + 1), (i : ℕ) + d = (j : ℕ) → X i j = 0 := by
  have hrz : ∀ k : Fin (w + 1), d < (k : ℕ) →
      (mulMat w uP * HP.L * mulMat w vP - mulMat w uM * HM.L * mulMat w vM) 0 k = 0 := by
    intro k hk
    rw [Matrix.sub_apply, gauged_row0_zero uP vP HP.L d hrowP k hk,
      gauged_row0_zero uM vM HM.L d hrowM k hk, sub_zero]
  have hup : ∀ a b : Fin (w + 1), (a : ℕ) + d < (b : ℕ) → X a b = 0 :=
    upper_zero_above _ X (by omega) hrz hX0 hpolar
  have hvan : ∀ a c : Fin (w + 1), (a : ℕ) + d < (c : ℕ) →
      (mulMat w uP * (HP.L - H0P.L) * mulMat w vP) a c = 0 := by
    intro a c hac
    have h := congrFun (congrFun hp a) c
    have e : (mulMat w uP * (HP.L - H0P.L) * mulMat w vP) =
        mulMat w uP * HP.L * mulMat w vP - mulMat w uP * H0P.L * mulMat w vP := by
      rw [Matrix.mul_sub, Matrix.sub_mul]
    rw [e]
    by_cases ha : a = 0
    · subst ha
      rw [Matrix.sub_apply, gauged_row0_zero uP vP HP.L d hrowP c (by omega), hH0, sub_zero]
    · have hv0 : (Matrix.vecMulVec (coeffVec w (1 : LambdaField⟦X⟧))
          ((mulMat w uP * HP.L * mulMat w vP) 0)) a c = 0 := by
        simp [Matrix.vecMulVec_apply, coeffVec_one_eq_single, ha]
      rw [Matrix.sub_apply, Matrix.add_apply, hv0, zero_add, Matrix.smul_apply, one_smul] at h
      rw [Matrix.sub_apply]
      rw [h]; exact hup a c hac
  have hz := unique_end_diag_zero_enter HP HM H0P uP vP uM vM huP hvP huM hvM d hd hdw hrowP hrowM
    hvan X hX0 hp hpolar hst
  intro i j hij
  have := hz i
  unfold dDiag at this
  rw [dif_pos (by have := j.2; omega)] at this
  have hj : (⟨i + d, by have := j.2; omega⟩ : Fin (w + 1)) = j := Fin.ext (by simp; omega)
  rw [hj] at this
  exact this

end SkewRestorationClock.Cell
