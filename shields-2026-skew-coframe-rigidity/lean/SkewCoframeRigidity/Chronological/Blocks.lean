/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewCoframeRigidity.Chronological.Paths

/-!
# The blocks of the generic column pair

Formalizes `shields-2026-skew-coframe-rigidity.tex`, «Chronological departure colors»
(`thm:chronological-periods`), the converse direction: shearing the even stream to the odd stream
by an invertible phase diagonal `D_0` and then the odd stream to the even stream by `T_+` gives
the columns `(D_0; 1 + T_+ D_0)`.

* `oddBlock_g`: the odd block of `(1 + T)(1 + D)` is the diagonal matrix of the phases `dv`.
* `evenBlock_g`: its even block is `1 + T_+ D_0`.

Sorry-free.
-/

namespace SkewCoframeRigidity.Chronological

open SkewParityWord Finset

variable {N : ℕ}

/-! ## The blocks of `(1 + T)(1 + D)` -/

/-- The product `T D` at an even column: only the odd slot to the right of the column
contributes. -/
theorem Tmat_mul_Dmat_apply {d : ℕ} (hd : 0 < d) (tv : ℕ → ℕ → ℚ) (dv : ℕ → ℚ)
    (a b : Fin (nSlots N)) (hb : b.1 % 2 = 0) :
    ((Tmat d tv * Dmat d dv : Matrix (Fin (nSlots N)) (Fin (nSlots N)) ℚ)) a b =
      if h : b.1 + 1 < nSlots N then Tmat d tv a ⟨b.1 + 1, h⟩ * dv (b.1 / 2 % d) else 0 := by
  rw [Matrix.mul_apply, sum_fin_single (b.1 + 1)]
  · by_cases h : b.1 + 1 < nSlots N
    · rw [dite_eq_left h, dite_eq_left h, Dmat_apply hd]
      simp [hb]
    · rw [dite_eq_right h, dite_eq_right h]
  · intro x hx
    rw [Dmat_apply hd, ite_eq_right (fun h ↦ hx (by omega)), mul_zero]

theorem oddBlock_g {d : ℕ} (hd : 0 < d) (tv : ℕ → ℕ → ℚ) (dv : ℕ → ℚ) :
    oddBlock (N := N) ((1 + Tmat d tv) * (1 + Dmat d dv)) =
      Matrix.diagonal fun x : Fin (N + 1) ↦ dv (x.1 % d) := by
  have hg : (1 + Tmat (N := N) d tv) * (1 + Dmat d dv) =
      1 + Tmat d tv + Dmat d dv + Tmat d tv * Dmat d dv := by noncomm_ring
  ext x y
  have hy := y.isLt
  have hx := x.isLt
  simp only [oddBlock, Matrix.of_apply, hg, Matrix.add_apply, Matrix.diagonal_apply]
  rw [Tmat_mul_Dmat_apply hd _ _ _ _ (by simp only []; omega),
    dite_eq_left (by simp only [nSlots]; omega)]
  simp only [Dmat_apply hd, Tmat_apply hd, Matrix.one_apply, Fin.ext_iff]
  have e1 : 2 * y.1 / 2 = y.1 := by omega
  simp only [e1]
  split_ifs <;> first | (exfalso; omega) | simp_all

theorem evenBlock_g {d : ℕ} (hd : 0 < d) (tv : ℕ → ℕ → ℚ) (dv : ℕ → ℚ) (x y : Fin (N + 1)) :
    evenBlock (N := N) ((1 + Tmat d tv) * (1 + Dmat d dv)) x y =
      (if x = y then 1 else 0) +
        (if y.1 < x.1 then tv (x.1 - y.1) (y.1 % d) * dv (y.1 % d) else 0) := by
  have hg : (1 + Tmat (N := N) d tv) * (1 + Dmat d dv) =
      1 + Tmat d tv + Dmat d dv + Tmat d tv * Dmat d dv := by noncomm_ring
  have hy := y.isLt
  have hx := x.isLt
  simp only [evenBlock, Matrix.of_apply, hg, Matrix.add_apply]
  rw [Tmat_mul_Dmat_apply hd _ _ _ _ (by simp only []; omega),
    dite_eq_left (by simp only [nSlots]; omega)]
  simp only [Dmat_apply hd, Tmat_apply hd, Matrix.one_apply, Fin.ext_iff]
  have e1 : 2 * y.1 / 2 = y.1 := by omega
  have e2 : (2 * y.1 + 1) / 2 = y.1 := by omega
  have e3 : (2 * x.1 - (2 * y.1 + 1) + 1) / 2 = x.1 - y.1 := by omega
  simp only [e1, e2, e3]
  split_ifs <;> first | (exfalso; omega) | simp_all

end SkewCoframeRigidity.Chronological
