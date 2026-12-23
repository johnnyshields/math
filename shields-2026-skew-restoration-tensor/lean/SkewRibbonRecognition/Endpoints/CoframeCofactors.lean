-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Endpoints/CoframeCofactors.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Endpoints/CoframeCofactors.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Endpoints/CoframeCofactors.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Endpoints.ScalarOfS6

/-!
# The coframes of a profile are rows and columns of its cofactor matrix

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Endpoint scalars and ordinary
reflection" (`app:endpoints`, `ph:endpoint-splice`): for a profile `P` with top row `ξ₀`,

* the right coframe has `[z^d] G = A_{ξ₀, d} / A_{ξ₀, 0}` (`coeff_rightCoframe_cofactor`);
* the left coframe has `[z^d] C = A_{ξ₀ - d, 0} / A_{ξ₀, 0}` (`coeff_leftCoframe_cofactor`),

with the cofactors zero at an absent label.  Hence equality of the cofactors
`A_{w,0} = A_{v,δ}` is equality of the degree-`δ` coefficients of the two coframes of `W`
(`coeff_left_eq_right_of_cofactor_eq`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix SkewGluing SkewRibbonRecognition.Comparison SkewRibbonRecognition.Endpoints

section Cof

variable {n : ℕ} (P : Profile n)

/-- `cf_x = A_{x,0} / A_{ξ₀,0}`. -/
theorem cfF_eq_cofactor (x : ℤ) :
    cfF P x = algebraMap Lambda (FractionRing Lambda) (keyedAdj P x 0) /
      algebraMap Lambda (FractionRing Lambda) (keyedAdj P (P.xi 0) 0) := by
  classical
  have hA : algebraMap Lambda (FractionRing Lambda) (keyedAdj P (P.xi 0) 0) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective Lambda _)).mpr
      (keyedAdj_ne_zero P ⟨0, rfl⟩ ⟨Fin.last _, P.zeta_last⟩)
  by_cases hx : ∃ i, P.xi i = x
  · obtain ⟨i, rfl⟩ := hx
    let M : Matrix (Fin (n + 1)) (Fin (n + 1)) (FractionRing Lambda) := jtF P.xi P.zeta
    have hdet : M.det ≠ 0 := by
      have h1 := SkewGluing.det_jtMatrix_ne_zero P.xi_strictAnti P.zeta_strictAnti
        (fun i => by have := P.xi_sub_zeta i; have := P.r_pos i; omega)
      have h2 : M.det = algebraMap Lambda (FractionRing Lambda)
          (SkewGluing.jtMatrix P.xi P.zeta).det := (RingHom.map_det _ _).symm
      rw [h2]
      exact (map_ne_zero_iff _ (IsFractionRing.injective Lambda _)).mpr h1
    have hinv : M⁻¹ (Fin.last _) 0 ≠ 0 := by
      rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
      refine mul_ne_zero (inv_ne_zero hdet) ?_
      have := algebraMap_keyedAdj P (x := P.xi 0) (y := 0) 0 (Fin.last _) rfl P.zeta_last
      change adjugate M (Fin.last _) 0 ≠ 0
      rw [← this]; exact hA
    have hent : ∀ a b, M a b = hF (P.xi a - P.zeta b) := fun a b => by
      simp [M, jtF, SkewGluing.jtMatrix, hF]
    have key := null_vec_unique M hdet (Fin.last _) 0 hinv (fun i => cfF P (P.xi i))
      (fun i => algebraMap Lambda (FractionRing Lambda) (keyedAdj P (P.xi i) 0) /
        algebraMap Lambda (FractionRing Lambda) (keyedAdj P (P.xi 0) 0)) ?_ ?_ ?_
    · exact congrFun key i
    · intro j hj
      obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr hj
      simp only [Matrix.vecMul, dotProduct, hent]
      rw [← Finset.sum_image (f := fun x => cfF P x * hF (x - P.zeta k.castSucc))
        (fun a _ b _ h => P.xi_strictAnti.injective h)]
      exact cfF_relation P k
    · intro j hj
      obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr hj
      simp only [Matrix.vecMul, dotProduct, hent]
      have hypos : 0 < P.zeta k.castSucc := by
        have := P.zeta_strictAnti (Fin.castSucc_lt_last k)
        rw [P.zeta_last] at this; exact this
      have := sum_keyedAdj_col P ⟨_, rfl⟩ hypos.ne' ⟨Fin.last _, P.zeta_last⟩
      simp only [div_mul_eq_mul_div, ← Finset.sum_div]
      rw [this, zero_div]
    · simp only [cfF_xi_zero]
      exact (div_self hA).symm
  · have hz : cfF P x = 0 := by
      unfold cfF
      have hne : x ≠ P.xi 0 := fun h => hx ⟨0, h.symm⟩
      rw [if_neg hne, dite_eq_right]
      rintro ⟨j, hj⟩
      exact hx ⟨j.succ, hj⟩
    rw [hz, keyedAdj_eq_zero_of_not_row P hx, map_zero, zero_div]

/-- **`[z^d] G = A_{ξ₀, d} / A_{ξ₀, 0}`** in a positive degree. -/
theorem coeff_rightCoframe_cofactor {d : ℕ} (hd : 0 < d) :
    (rightCoframe fracLetters P).coeff d =
      algebraMap Lambda (FractionRing Lambda) (keyedAdj P (P.xi 0) d) /
        algebraMap Lambda (FractionRing Lambda) (keyedAdj P (P.xi 0) 0) := by
  by_cases hj : ∃ j : Fin n, (properCols P j).toNat = d
  · obtain ⟨j, hj⟩ := hj
    have hpc := properCols_pos P j
    have := coeff_rightCoframe_properCol P j
    rw [hj] at this
    rw [this, cofaceG_self]
    have : properCols P j = d := by omega
    rw [this]
  · rw [coeff_rightCoframe_of_not_col _ hd (fun j h => hj ⟨j, h⟩)]
    have : ¬ ∃ j, P.zeta j = (d : ℤ) := by
      rintro ⟨j, hj'⟩
      induction j using Fin.lastCases with
      | last => rw [P.zeta_last] at hj'; omega
      | cast k => exact hj ⟨k, by simp only [properCols]; omega⟩
    rw [keyedAdj_eq_zero_of_not_col P this, map_zero, zero_div]

/-- **`[z^d] C = A_{ξ₀ - d, 0} / A_{ξ₀, 0}`** in a positive degree. -/
theorem coeff_leftCoframe_cofactor {d : ℕ} (hd : 0 < d) :
    (leftCoframe fracLetters P).coeff d =
      algebraMap Lambda (FractionRing Lambda) (keyedAdj P (P.xi 0 - d) 0) /
        algebraMap Lambda (FractionRing Lambda) (keyedAdj P (P.xi 0) 0) := by
  rw [coeff_leftCoframe_eq_cfF P hd, cfF_eq_cofactor]

/-- **Equal cofactors give equal degree-`δ` coefficients of the two coframes.** -/
theorem coeff_left_eq_right_of_cofactor_eq {d : ℕ} (hd : 0 < d)
    (h : keyedAdj P (P.xi 0 - d) 0 = keyedAdj P (P.xi 0) d) :
    (leftCoframe fracLetters P).coeff d = (rightCoframe fracLetters P).coeff d := by
  rw [coeff_leftCoframe_cofactor P hd, coeff_rightCoframe_cofactor P hd, h]

end Cof

end SkewRibbonRecognition
