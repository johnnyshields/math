/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-coframe-rigidity/lean/SkewCoframeRigidity/Exchange/Shift.lean (the cited common cut window of the coframe paper)
import SkewCoframeRigidity.Exchange.Defs

/-!
# Commutation with the shifts

Formalizes the first step of the proof of `shields-2026-skew-coframe-rigidity.tex`,
`thm:finite-exchange`: a causal matrix commutes with the shift power `S^j` exactly when
`L_{x+j,y+j} = L_{x,y}` wherever both entries are in range.  Sorry-free.
-/

namespace SkewCoframeRigidity.Exchange

open scoped Matrix

variable {R : Type*} [CommRing R] {M : ℕ}

theorem shiftMat_pow_apply (j : ℕ) (x y : Fin (M + 1)) :
    (shiftMat M R ^ j) x y = if x.val = y.val + j then 1 else 0 := by
  induction j generalizing x y with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, add_zero]
    by_cases h : x = y
    · subst h; simp
    · have : x.val ≠ y.val := fun e => h (Fin.ext e)
      simp [h, this]
  | succ j ih =>
    rw [pow_succ, Matrix.mul_apply]
    by_cases hy : y.val + 1 < M + 1
    · rw [Finset.sum_eq_single (⟨y.val + 1, hy⟩ : Fin (M + 1))]
      · rw [ih]
        simp only [shiftMat, Matrix.of_apply]
        have e1 : (x.val = y.val + 1 + j) ↔ (x.val = y.val + (j + 1)) := by omega
        simp [e1]
      · intro z _ hz
        simp only [shiftMat, Matrix.of_apply]
        rw [ite_eq_right (fun h => hz (Fin.ext (by simpa using h)))]
        simp
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero]
      · rw [ite_eq_right]
        omega
      · intro z _
        simp only [shiftMat, Matrix.of_apply]
        rw [ite_eq_right (by have := z.isLt; omega)]
        simp

/-- The extension by zero of a matrix on `{0, …, M}` to natural-number indices. -/
def extendNat (L : Matrix (Fin (M + 1)) (Fin (M + 1)) R) (x y : ℕ) : R :=
  if h : x < M + 1 ∧ y < M + 1 then L ⟨x, h.1⟩ ⟨y, h.2⟩ else 0

theorem mul_shiftMat_pow_apply (L : Matrix (Fin (M + 1)) (Fin (M + 1)) R) (j : ℕ)
    (x y : Fin (M + 1)) :
    (L * shiftMat M R ^ j) x y = extendNat L x (y.val + j) := by
  rw [Matrix.mul_apply]
  simp only [shiftMat_pow_apply]
  by_cases hy : y.val + j < M + 1
  · rw [Finset.sum_eq_single (⟨y.val + j, hy⟩ : Fin (M + 1))]
    · simp [extendNat, hy, x.isLt]
    · intro z _ hz
      rw [ite_eq_right (fun h => hz (Fin.ext (by simpa using h)))]; simp
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_zero]
    · simp [extendNat, hy]
    · intro z _
      rw [ite_eq_right (by have := z.isLt; omega)]; simp

theorem shiftMat_pow_mul_apply (L : Matrix (Fin (M + 1)) (Fin (M + 1)) R) (j : ℕ)
    (x y : Fin (M + 1)) :
    (shiftMat M R ^ j * L) x y = if j ≤ x.val then extendNat L (x.val - j) y else 0 := by
  rw [Matrix.mul_apply]
  simp only [shiftMat_pow_apply]
  by_cases hx : j ≤ x.val
  · rw [ite_eq_left hx]
    rw [Finset.sum_eq_single (⟨x.val - j, by have := x.isLt; omega⟩ : Fin (M + 1))]
    · have := x.isLt
      have e1 : x.val = (⟨x.val - j, by omega⟩ : Fin (M + 1)).val + j := by
        change x.val = x.val - j + j
        omega
      rw [ite_eq_left e1, one_mul]
      unfold extendNat
      rw [dite_eq_left ⟨by omega, y.isLt⟩]
    · intro z _ hz
      rw [ite_eq_right (fun h => hz (Fin.ext (by simp; omega)))]; simp
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right hx, Finset.sum_eq_zero]
    intro z _
    rw [ite_eq_right (by omega)]; simp

theorem extendNat_eq_zero_of_lt (L : Matrix (Fin (M + 1)) (Fin (M + 1)) R)
    (hL : ∀ x y : Fin (M + 1), x < y → L x y = 0) {x y : ℕ} (hxy : x < y) :
    extendNat L x y = 0 := by
  unfold extendNat
  split_ifs with h
  · exact hL _ _ (by exact_mod_cast hxy)
  · rfl

theorem comm_shift_iff (L : Matrix (Fin (M + 1)) (Fin (M + 1)) R)
    (hL : ∀ x y : Fin (M + 1), x < y → L x y = 0) (j : ℕ) :
    L * shiftMat M R ^ j = shiftMat M R ^ j * L ↔
      ∀ x y : ℕ, x + j ≤ M → y + j ≤ M → extendNat L (x + j) (y + j) = extendNat L x y := by
  constructor
  · intro h x y hx hy
    have := congrFun (congrFun h ⟨x + j, by omega⟩) ⟨y, by omega⟩
    rw [mul_shiftMat_pow_apply, shiftMat_pow_mul_apply] at this
    simpa using this
  · intro h
    ext x y
    rw [mul_shiftMat_pow_apply, shiftMat_pow_mul_apply]
    have hx := x.isLt
    have hy := y.isLt
    by_cases h1 : y.val + j ≤ M
    · by_cases h2 : j ≤ x.val
      · rw [ite_eq_left h2]
        have := h (x.val - j) y.val (by omega) h1
        rw [show x.val - j + j = x.val by omega] at this
        exact this
      · rw [ite_eq_right h2]
        exact extendNat_eq_zero_of_lt L hL (by omega)
    · by_cases h2 : j ≤ x.val
      · rw [ite_eq_left h2]
        have a : extendNat L x (y.val + j) = 0 := by
          unfold extendNat; rw [dite_eq_right (by omega)]
        have b : extendNat L (x.val - j) y.val = 0 :=
          extendNat_eq_zero_of_lt L hL (by omega)
        rw [a, b]
      · rw [ite_eq_right h2]
        unfold extendNat; rw [dite_eq_right (by omega)]

end SkewCoframeRigidity.Exchange
