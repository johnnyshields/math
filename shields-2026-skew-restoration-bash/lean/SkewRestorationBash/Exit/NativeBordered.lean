/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.NativeActualLabels
import SkewRestorationBash.Exit.ForestRecognition

/-!
# Nonvanishing of the entries of a forest's source vector and of its bordered Schur complement

For strictly decreasing lists `ρ`, `γ` of positive integers with `γ i ≤ ρ i` (a weak forest):
* every entry `srcU ρ γ j` is nonzero, because it is the ratio of the determinant of the board
  with the column `γ j` replaced by the cap column `0` to the determinant `κ` of the forest, and
  that board has a nonnegative Hall height;
* `srcF ρ γ r` is nonzero at every row `r ≥ 0` not in `ρ`, because `κ · srcF ρ γ r` is the
  determinant of the board with the row `r` and the cap column `0` added.

Sorry-free.
-/

namespace SkewRestorationBash

namespace Recurrence

open SkewGluing SkewRibbonPeriod SkewRibbonPeriod.Response Matrix

variable {n : ℕ}

theorem hall_of_le (ρ γ : Fin n → ℤ) (h : ∀ i, γ i ≤ ρ i) (x : ℤ) :
    (Finset.univ.filter fun i => ρ i ≤ x).card ≤ (Finset.univ.filter fun j => γ j ≤ x).card :=
  Finset.card_le_card fun i hi => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact (h i).trans hi

/-- The determinant of the Jacobi--Trudi matrix of a weak forest is nonzero. -/
theorem forest_det_ne_zero (ρ γ : Fin n → ℤ) (hρ : StrictAnti ρ) (hγ : StrictAnti γ)
    (hpos : ∀ j, 0 < γ j) (hle : ∀ i, γ i ≤ ρ i) : (jtMatrix ρ γ).det ≠ 0 :=
  jt_det_ne_zero_of_height ρ γ hρ.injective hγ.injective (fun j => (hpos j).le)
    (hall_of_le ρ γ hle)

/-- **Every entry of the source vector of a weak forest is nonzero.** -/
theorem srcU_ne_zero (ρ γ : Fin n → ℤ) (hρ : StrictAnti ρ) (hγ : StrictAnti γ)
    (hpos : ∀ j, 0 < γ j) (hle : ∀ i, γ i ≤ ρ i) (j : Fin n) : srcU ρ γ j ≠ 0 := by
  classical
  have hκ := forest_det_ne_zero ρ γ hρ hγ hpos hle
  have hunit := srcMat_unit (I := ρ) (C := γ) hκ
  set γ' : Fin n → ℤ := Function.update γ j 0 with hγ'
  have hinj : Function.Injective γ' := by
    intro a b hab
    by_cases ha : a = j <;> by_cases hb : b = j
    · rw [ha, hb]
    · exfalso
      rw [hγ', ha, Function.update_self, Function.update_of_ne hb] at hab
      exact (hpos b).ne hab
    · exfalso
      rw [hγ', hb, Function.update_self, Function.update_of_ne ha] at hab
      exact (hpos a).ne hab.symm
    · rw [hγ', Function.update_of_ne ha, Function.update_of_ne hb] at hab
      exact hγ.injective hab
  have hle' : ∀ i, γ' i ≤ ρ i := by
    intro i
    by_cases hi : i = j
    · rw [hγ', hi, Function.update_self]
      exact (hpos j).le.trans (hle j)
    · rw [hγ', Function.update_of_ne hi]; exact hle i
  have hdet' : (jtMatrix ρ γ').det ≠ 0 :=
    jt_det_ne_zero_of_height ρ γ' hρ.injective hinj
      (fun i => by
        by_cases hi : i = j
        · rw [hγ', hi, Function.update_self]
        · rw [hγ', Function.update_of_ne hi]; exact (hpos i).le)
      (hall_of_le ρ γ' hle')
  have hcol : (srcMat ρ γ).updateCol j (srcB ρ) = srcMat ρ γ' := by
    ext a b
    by_cases hb : b = j
    · subst hb
      simp [srcMat, srcB, hγ', jtMatrix, Matrix.updateCol_apply]
    · simp [srcMat, hγ', jtMatrix, Matrix.updateCol_apply, hb, Function.update_of_ne hb]
  have hU : srcU ρ γ j = (srcMat ρ γ).det⁻¹ * (srcMat ρ γ').det := by
    unfold srcU
    rw [Matrix.inv_def, Matrix.smul_mulVec, ← Matrix.cramer_eq_adjugate_mulVec]
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply, hcol]
    rw [Ring.inverse_eq_inv']
  rw [hU]
  have e1 : (srcMat ρ γ).det = iota (jtMatrix ρ γ).det := by
    unfold srcMat; rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
  have e2 : (srcMat ρ γ').det = iota (jtMatrix ρ γ').det := by
    unfold srcMat; rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
  rw [e1, e2]
  exact mul_ne_zero (inv_ne_zero (Hprod.iota_ne_zero hκ)) (Hprod.iota_ne_zero hdet')


/-- **The bordered determinant is the determinant times the Schur complement**: adding the row `r`
and the cap column `0` to a nonsingular board multiplies the determinant by `srcF`. -/
theorem det_bordered (ρ γ : Fin n → ℤ) (hκ : (jtMatrix ρ γ).det ≠ 0) (r : ℤ) :
    iota (jtMatrix (Fin.append ρ (fun _ : Fin 1 => r)) (Fin.append γ (fun _ : Fin 1 => 0))).det =
      iota (jtMatrix ρ γ).det * srcF ρ γ r := by
  classical
  have hunit := srcMat_unit (I := ρ) (C := γ) hκ
  haveI : Invertible (srcMat ρ γ) := Matrix.invertibleOfIsUnitDet _ hunit
  set J := jtMatrix (Fin.append ρ (fun _ : Fin 1 => r)) (Fin.append γ (fun _ : Fin 1 => 0))
  have key : (J.map iota).submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks (srcMat ρ γ) (Matrix.of fun i (_ : Fin 1) => srcB ρ i)
        (Matrix.of fun (_ : Fin 1) j => srcW γ r j)
        (Matrix.of fun (_ : Fin 1) (_ : Fin 1) => iota (hh r)) := by
    ext a b
    rcases a with a | a <;> rcases b with b | b <;>
      simp [J, jtMatrix, srcMat, srcB, srcW, Matrix.fromBlocks]
  have hd : iota J.det = (J.map iota).det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
  rw [hd, ← Matrix.det_submatrix_equiv_self finSumFinEquiv, key,
    Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv, Matrix.det_fin_one]
  have e1 : (srcMat ρ γ).det = iota (jtMatrix ρ γ).det := by
    unfold srcMat; rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
  rw [e1]
  congr 1
  unfold srcF
  simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.mul_apply, dotProduct, Matrix.mulVec,
    Finset.sum_mul, Finset.mul_sum, Fintype.sum_unique]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **The Schur complement of a weak forest at a new row is nonzero.** -/
theorem srcF_ne_zero (ρ γ : Fin n → ℤ) (hρ : StrictAnti ρ) (hγ : StrictAnti γ)
    (hpos : ∀ j, 0 < γ j) (hle : ∀ i, γ i ≤ ρ i) (r : ℤ) (hr : 0 ≤ r) (hnot : ∀ i, ρ i ≠ r) :
    srcF ρ γ r ≠ 0 := by
  classical
  have hκ := forest_det_ne_zero ρ γ hρ hγ hpos hle
  have hinjρ : Function.Injective (Fin.append ρ (fun _ : Fin 1 => r)) := by
    intro a b hab
    induction a using Fin.addCases with
    | left a =>
      induction b using Fin.addCases with
      | left b =>
        simp only [Fin.append_left] at hab
        rw [hρ.injective hab]
      | right b =>
        simp only [Fin.append_left, Fin.append_right] at hab
        exact absurd hab (hnot a)
    | right a =>
      induction b using Fin.addCases with
      | left b =>
        simp only [Fin.append_left, Fin.append_right] at hab
        exact absurd hab.symm (hnot b)
      | right b => rw [Subsingleton.elim a b]
  have hinjγ : Function.Injective (Fin.append γ (fun _ : Fin 1 => (0 : ℤ))) := by
    intro a b hab
    induction a using Fin.addCases with
    | left a =>
      induction b using Fin.addCases with
      | left b =>
        simp only [Fin.append_left] at hab
        rw [hγ.injective hab]
      | right b =>
        simp only [Fin.append_left, Fin.append_right] at hab
        exact absurd hab (hpos a).ne'
    | right a =>
      induction b using Fin.addCases with
      | left b =>
        simp only [Fin.append_left, Fin.append_right] at hab
        exact absurd hab.symm (hpos b).ne'
      | right b => rw [Subsingleton.elim a b]
  have hdet : (jtMatrix (Fin.append ρ (fun _ : Fin 1 => r))
      (Fin.append γ (fun _ : Fin 1 => (0 : ℤ)))).det ≠ 0 := by
    refine jt_det_ne_zero_of_height _ _ hinjρ hinjγ (fun j => ?_) (hall_of_le _ _ fun i => ?_)
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · simp only [Fin.append_left]; exact (hpos j).le
      · simp only [Fin.append_right]; exact le_rfl
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simp only [Fin.append_left]; exact hle i
      · simp only [Fin.append_right]; exact hr
  intro h0
  have := det_bordered ρ γ hκ r
  rw [h0, mul_zero] at this
  exact Hprod.iota_ne_zero hdet this

end Recurrence

end SkewRestorationBash
