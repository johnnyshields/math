/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Tied2PoleHst.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.UniqueEndEnter
import SkewRestorationClock.Operators.UniqueEndResidue

/-!
# `lem:unique-end` with the start condition at the poles of `c` only

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:unique-end`).

`unique_end_diag_zero_enter` asks equal start indicators of the head and of the initial head at every
color of span `d`.  The top square only needs them at the poles of `c = D_{0,d}`:
`unique_end_diag_zero_enter_poles` asks them at the colors that start a positive block at the local
column `0` of one of the two readings (`colorStart_zero_of_pole`: a pole of the first-row entry
`H.L 0 d` is a color with a block opening at `0`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing SkewRestorationClock.Ribbon PowerSeries MvPolynomial Matrix HahnSeries Finset

/-- **A pole of a first-row entry of a head is a color starting at local `0`.** -/
theorem colorStart_zero_of_pole {w : ℕ} (H : HeadBoard w) (E : PoleExp) (d : ℕ) (hd : 0 < d)
    (hdw : d < w + 1) (hnr : ¬ Regular (E.ι (H.L 0 ⟨d, hdw⟩))) : ColorStart H.e E.s 0 := by
  rcases upper_entry_cases H 0 ⟨d, hdw⟩ (by simp; omega) with hz | ⟨k, P, t, t', q, hx, hy, hq⟩
  · exfalso; rw [hz, map_zero] at hnr; exact hnr ⟨0, by simp⟩
  · by_cases hass : Associated E.s (bdet H.e k)
    · refine ⟨k, P, hass, ?_⟩
      have hx' : ((((P.φ t).1 : H.C) : Fin (w + 1)) : ℕ) = 0 := hx
      have m1 := (P.cols_strictMono).monotone (Fin.zero_le t)
      simp only [PosBlock.cols] at m1
      show ((((P.φ 0).1 : H.C) : Fin (w + 1)) : ℕ) = 0
      omega
    · exfalso
      rw [hq] at hnr
      exact hnr (regular_quot_nonassoc E q (bdet H.e k) (P.irreducible H.he) hass)

/-- `unique_end_diag_zero_of_starts` with the start condition only at the poles of `c`. -/
theorem unique_end_diag_zero_of_starts_poles {w : ℕ} (H H0 : HeadBoard w) (u v : LambdaField⟦X⟧)
    (hu : constantCoeff u = 1) (hv : constantCoeff v = 1) (d : ℕ) (hd : 0 < d)
    (hvan : ∀ a c : Fin (w + 1), (a : ℕ) + d < (c : ℕ) →
      (mulMat w u * (H.L - H0.L) * mulMat w v) a c = 0)
    (X : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
    (hXa : ∀ a c : Fin (w + 1), a ≠ 0 → X a c = (mulMat w u * (H.L - H0.L) * mulMat w v) a c)
    (hX0 : ∀ c : Fin (w + 1), X 0 c = 0) (c : LambdaField)
    (hid : ∑ x ∈ Finset.range (w + 1), dDiag X d x ^ 2 = c * ∑ x ∈ Finset.range (w + 1), dDiag X d x)
    (hc : ∀ E : PoleExp, (E.b : ℕ) ≠ d → Regular (E.ι c))
    (hst : ∀ E : PoleExp, (E.b : ℕ) = d → ¬ Regular (E.ι c) →
      ∀ l, H.start E.s l = H0.start E.s l) :
    ∀ l, dDiag X d l = 0 := by
  have pP := gauge_peel u v hu hv d (H.L - H0.L) _ rfl hvan
  have hD : ∀ x, x ≠ 0 → dDiag X d x = dDiag (H.L - H0.L) d x := by
    intro x hx
    rw [pP.2 x]
    unfold dDiag
    split_ifs with h
    · exact hXa _ _ (fun h0 => hx (by simpa using congrArg Fin.val h0))
    · rfl
  have hD0 : dDiag X d 0 = 0 := by
    unfold dDiag
    split_ifs with h
    · exact hX0 _
    · rfl
  refine unique_end_diag_zero H H0 u v hu hv d hd hvan X hXa hX0 c hid ?_
  intro E hE l _
  by_cases hb : (E.b : ℕ) = d
  · by_cases hl : l = 0
    · rw [hl, hD0, map_zero]; exact ⟨0, by simp⟩
    · rw [hD l hl]; exact regular_dDiag_of_starts H H0 E d hb (hst E hb hE) l
  · exact absurd (hc E hb) hE

/-- **`lem:unique-end` from the output of `lem:enter`, with the start condition only at the colors
that open a block at local `0` of one of the two readings.** -/
theorem unique_end_diag_zero_enter_poles {w : ℕ} (HP HM H0P : HeadBoard w)
    (uP vP uM vM : LambdaField⟦X⟧)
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
    (hst : ∀ E : PoleExp, (E.b : ℕ) = d → (ColorStart HP.e E.s 0 ∨ ColorStart HM.e E.s 0) →
      ∀ l, HP.start E.s l = H0P.start E.s l) :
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
  refine unique_end_diag_zero_of_starts_poles HP H0P uP vP huP hvP d hd hvan X hXa hX0 _ hid ?_ ?_
  · intro E hb
    exact r_regular_of_span HP HM uP vP uM vM huP hvP huM hvM d hd hdw hrowP hrowM E hb
  · intro E hb hnr
    refine hst E hb ?_
    have e1 := gauge_row0 uP vP huP hvP d HP.L hrowP
    have e2 := gauge_row0 uM vM huM hvM d HM.L hrowM
    unfold dDiag at e1 e2
    simp only [Nat.zero_add, hdw, dite_true] at e1 e2
    have e1' : (mulMat w uP * HP.L * mulMat w vP) 0 ⟨d, hdw⟩ = HP.L 0 ⟨d, hdw⟩ := e1
    have e2' : (mulMat w uM * HM.L * mulMat w vM) 0 ⟨d, hdw⟩ = HM.L 0 ⟨d, hdw⟩ := e2
    have hnr' : ¬ Regular (E.ι (HP.L 0 ⟨d, hdw⟩ - HM.L 0 ⟨d, hdw⟩)) := by
      rw [← e1', ← e2']; exact hnr
    by_contra hcon
    push_neg at hcon
    apply hnr'
    rw [map_sub]
    by_cases hP : Regular (E.ι (HP.L 0 ⟨d, hdw⟩))
    · by_cases hM : Regular (E.ι (HM.L 0 ⟨d, hdw⟩))
      · exact hP.sub hM
      · exact absurd (colorStart_zero_of_pole HM E d hd hdw hM) hcon.2
    · exact absurd (colorStart_zero_of_pole HP E d hd hdw hP) hcon.1

end SkewRestorationClock.Operators
