/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/UniqueEndEnter.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.UniqueEndRow
import SkewRestorationClock.Operators.UniqueEndGauge

/-!
# `lem:unique-end` from the output of `lem:enter`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:enter`, `lem:unique-end`): "At each mate head use the row-deleted `X, D, r` of
`lem:enter`."

`unique_end_diag_zero_enter`: let `X` be the matrix of `lem:enter` for the gauged heads
`B^± = M_u L^± M_v` of the plus reading at the head and at the initial head (`B^+ - A^+ = e f_+ + X`,
`e_0^T X = 0`, and `eq:polar`).  When the bare first rows of the heads have no entry above `d` and the
gauged change has none, the `d`-diagonal of `X` is zero, given the equal start indicators at the colors
of span `d`.  `bare_first_row_vanish`: that no bare first-row entry lies above `d` holds when every
positive block opening at `0` has span at most `d`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing SkewRestorationClock.Ribbon PowerSeries Matrix Finset

theorem gauged_row0_zero {w : ℕ} (u v : LambdaField⟦X⟧) (L : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
    (d : ℕ) (hrow : ∀ y : Fin (w + 1), d < (y : ℕ) → L 0 y = 0) (k : Fin (w + 1))
    (hk : d < (k : ℕ)) : (mulMat w u * L * mulMat w v) 0 k = 0 := by
  by_contra hne
  obtain ⟨x, y, hx, hy, hL⟩ := proj_entry_exists (mulMat w u) L (mulMat w v)
    (fun a x h => mulMat_lower _ a x h) (fun a x h => mulMat_lower _ a x h) 0 k hne
  have hx0 : x = 0 := le_antisymm hx (Fin.zero_le x)
  subst hx0
  exact hL (hrow y (lt_of_lt_of_le hk (Fin.le_def.mp hy)))

/-- **No bare first-row entry above `d`.** -/
theorem bare_first_row_vanish {w : ℕ} (H : HeadBoard w) (d : ℕ)
    (hspan : ∀ (k : ℕ) (P : PosBlock H.e k), (((P.openC : H.C) : Fin (w + 1)) : ℕ) = 0 →
      (((H.e P.closeC : H.I) : Fin (w + 1)) : ℕ) ≤ d) (y : Fin (w + 1)) (hy : d < (y : ℕ)) :
    H.L 0 y = 0 := by
  by_cases hz : H.L 0 y = 0
  · exact hz
  exfalso
  rcases upper_entry_cases H 0 y (by show 0 < (y : ℕ); omega) with h | ⟨k, P, t, t', q, hx, hy', hq⟩
  · exact hz h
  · have hx' : ((((P.φ t).1 : H.C) : Fin (w + 1)) : ℕ) = 0 := hx
    have m1 := (P.cols_strictMono).monotone (Fin.zero_le t)
    simp only [PosBlock.cols] at m1
    have hopen : ((((P.φ 0).1 : H.C) : Fin (w + 1)) : ℕ) = 0 := by omega
    have m2 := (P.rows_strictMono H.he).monotone (Fin.le_last t')
    simp only [PosBlock.rows] at m2
    have := hspan k P hopen
    simp only [PosBlock.closeC] at this
    omega

/-- **`lem:unique-end` from the output of `lem:enter`.** -/
theorem unique_end_diag_zero_enter {w : ℕ} (HP HM H0P : HeadBoard w) (uP vP uM vM : LambdaField⟦X⟧)
    (huP : constantCoeff uP = 1) (hvP : constantCoeff vP = 1)
    (huM : constantCoeff uM = 1) (hvM : constantCoeff vM = 1) (d : ℕ) (hd : 0 < d)
    (hdw : d < w + 1)
    (hrowP : ∀ y : Fin (w + 1), d < (y : ℕ) → HP.L 0 y = 0)
    (hrowM : ∀ y : Fin (w + 1), d < (y : ℕ) → HM.L 0 y = 0)
    (hvan : ∀ a c : Fin (w + 1), (a : ℕ) + d < (c : ℕ) →
      (mulMat w uP * (HP.L - H0P.L) * mulMat w vP) a c = 0)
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
    (hst : ∀ E : PoleExp, (E.b : ℕ) = d → ∀ l, HP.start E.s l = H0P.start E.s l) :
    ∀ l, dDiag X d l = 0 := by
  have hXa : ∀ a c : Fin (w + 1), a ≠ 0 →
      X a c = (mulMat w uP * (HP.L - H0P.L) * mulMat w vP) a c := by
    intro a c ha
    have hv0 : (Matrix.vecMulVec (coeffVec w (1 : LambdaField⟦X⟧))
        ((mulMat w uP * HP.L * mulMat w vP) 0)) a c = 0 := by
      simp [Matrix.vecMulVec_apply, coeffVec_one_eq_single, ha]
    have h := congrFun (congrFun hp a) c
    rw [Matrix.sub_apply, Matrix.add_apply, hv0, zero_add, Matrix.smul_apply, one_smul] at h
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply]
    exact h.symm
  have hup : ∀ a b : Fin (w + 1), (a : ℕ) + d < (b : ℕ) → X a b = 0 := by
    intro a b hab
    by_cases ha : a = 0
    · subst ha; exact hX0 b
    · rw [hXa a b ha]; exact hvan a b hab
  have hrz : ∀ k : Fin (w + 1), d < (k : ℕ) →
      (mulMat w uP * HP.L * mulMat w vP - mulMat w uM * HM.L * mulMat w vM) 0 k = 0 := by
    intro k hk
    rw [Matrix.sub_apply, gauged_row0_zero uP vP HP.L d hrowP k hk,
      gauged_row0_zero uM vM HM.L d hrowM k hk, sub_zero]
  have hid := top_square (mulMat w uP * HP.L * mulMat w vP - mulMat w uM * HM.L * mulMat w vM)
    X d hd (by omega) hrz hX0 hup (hpolar _ _)
  refine unique_end_diag_zero_of_starts HP H0P uP vP huP hvP d hd hvan X hXa hX0 _ hid ?_ hst
  intro E hb
  exact r_regular_of_span HP HM uP vP uM vM huP hvP huM hvM d hd hdw hrowP hrowM E hb

end SkewRestorationClock.Operators
