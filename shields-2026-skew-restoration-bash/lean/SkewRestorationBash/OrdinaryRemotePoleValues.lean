/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.LiveCapAssembly

/-!
# Exact regular matrix values for the remote pole

The derivative is multiplied by the genuine affine monic before evaluation.
A common denominator is required to be nonzero at the selected root;
no field inverse is evaluated at the pole itself.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial

variable {L K : Type*} [Field L] [Field K] {w : ℕ}
local notation "Mat" S => Matrix (Fin (w + 1)) (Fin (w + 1)) S

/-- An actual rational matrix is regular at the root, with the indicated
full matrix value there. -/
def RemoteMatrixValue (e : L[X] →+* K) (α : L) (A : Mat K) (V : Mat L) : Prop :=
  ∃ (P : Mat L[X]) (d : L[X]), d.eval α ≠ 0 ∧
    P.map e = e d • A ∧ P.map (evalRingHom α) = d.eval α • V

namespace RemoteMatrixValue

private theorem iff_cleared_inverse_smul {e : L[X] →+* K} {α : L}
    {A : Matrix (Fin (w + 1)) (Fin (w + 1)) K} {V : Matrix (Fin (w + 1)) (Fin (w + 1)) L}
    (hχ : e (X - C α) ≠ 0) :
    RemoteMatrixValue (w := w) e α A V ↔
      HasClearedLiveMatrix e α ((e (X - C α))⁻¹ • A) V := by
  simp only [RemoteMatrixValue, HasClearedLiveMatrix, smul_smul, mul_inv_cancel₀ hχ, one_smul]

/-- The actual exact polynomial numerator supplies its regular value. -/
theorem of_exact {e : L[X] →+* K} {α : L}
    {A : Matrix (Fin (w + 1)) (Fin (w + 1)) K} {V : Matrix (Fin (w + 1)) (Fin (w + 1)) L}
    (P : Mat L[X]) (h : P.map e = A) (hα : P.map (evalRingHom α) = V) :
    RemoteMatrixValue (w := w) e α A V :=
  ⟨P, 1, by simp, by simpa only [map_one, one_smul] using h,
    by simpa only [eval_one, one_smul] using hα⟩

/-- A constant matrix has the same complete value at the pole. -/
theorem constant (e : L[X] →+* K) (α : L) (V : Mat L) :
    RemoteMatrixValue e α (V.map (e.comp (C : L →+* L[X]))) V := by
  refine of_exact (w := w) (V.map (C : L →+* L[X])) rfl ?_
  apply Matrix.ext
  intro i j
  change (C (V i j)).eval α = V i j
  exact eval_C

/-- A regular matrix has a unique value at the original physical pole. -/
theorem unique {e : L[X] →+* K} {α : L}
    {A : Matrix (Fin (w + 1)) (Fin (w + 1)) K} {V W : Matrix (Fin (w + 1)) (Fin (w + 1)) L}
    (he : Function.Injective e) (hχ : e (X - C α) ≠ 0)
    (h₁ : RemoteMatrixValue (w := w) e α A V) (h₂ : RemoteMatrixValue (w := w) e α A W) : V = W :=
  cleared_live_matrix_unique e he α ((iff_cleared_inverse_smul hχ).mp h₁)
    ((iff_cleared_inverse_smul hχ).mp h₂)

/-- Add two actual regular matrices at the same pole. -/
theorem add {e : L[X] →+* K} {α : L}
    {A B : Matrix (Fin (w + 1)) (Fin (w + 1)) K} {V W : Matrix (Fin (w + 1)) (Fin (w + 1)) L}
    (hχ : e (X - C α) ≠ 0)
    (hA : RemoteMatrixValue (w := w) e α A V) (hB : RemoteMatrixValue (w := w) e α B W) :
    RemoteMatrixValue (w := w) e α (A + B) (V + W) := by
  apply (iff_cleared_inverse_smul hχ).mpr
  rw [smul_add]
  exact cleared_live_matrix_add e α ((iff_cleared_inverse_smul hχ).mp hA)
    ((iff_cleared_inverse_smul hχ).mp hB)

/-- Products multiply the two regular denominators before evaluation. -/
theorem mul {e : L[X] →+* K} {α : L}
    {A B : Matrix (Fin (w + 1)) (Fin (w + 1)) K} {V W : Matrix (Fin (w + 1)) (Fin (w + 1)) L}
    (hA : RemoteMatrixValue (w := w) e α A V) (hB : RemoteMatrixValue (w := w) e α B W) :
    RemoteMatrixValue (w := w) e α (A * B) (V * W) := by
  obtain ⟨P, d, hd, hp, hp'⟩ := hA
  obtain ⟨Q, f, hf, hq, hq'⟩ := hB
  refine ⟨P * Q, d * f, ?_, ?_, ?_⟩
  · rw [eval_mul]
    exact mul_ne_zero hd hf
  · rw [Matrix.map_mul, hp, hq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, map_mul]
  · rw [Matrix.map_mul, hp', hq', Matrix.smul_mul, Matrix.mul_smul, smul_smul, eval_mul]

/-- Multiply a regular matrix by the evaluated physical polynomial scalar. -/
theorem polynomial_smul {e : L[X] →+* K} {α : L}
    {A : Matrix (Fin (w + 1)) (Fin (w + 1)) K} {V : Matrix (Fin (w + 1)) (Fin (w + 1)) L}
    (p : L[X]) (h : RemoteMatrixValue (w := w) e α A V) :
    RemoteMatrixValue (w := w) e α (e p • A) (p.eval α • V) := by
  obtain ⟨P, d, hd, hp, hp'⟩ := h
  refine ⟨p • P, d, hd, ?_, ?_⟩
  · rw [Matrix.map_smul' e p P (map_mul e), hp, smul_smul, smul_smul, mul_comm]
  · rw [Matrix.map_smul' (evalRingHom α) p P (map_mul (evalRingHom α)), hp']
    change p.eval α • (d.eval α • V) = d.eval α • (p.eval α • V)
    rw [smul_smul, smul_smul, mul_comm]

/-- The scalar in the actual allocation is read as a constant polynomial. -/
theorem constant_smul {e : L[X] →+* K} {α : L}
    {A : Matrix (Fin (w + 1)) (Fin (w + 1)) K} {V : Matrix (Fin (w + 1)) (Fin (w + 1)) L}
    (c : L) (h : RemoteMatrixValue (w := w) e α A V) :
    RemoteMatrixValue (w := w) e α (e (C c) • A) (c • V) := by
  simpa only [eval_C] using polynomial_smul (C c) h

/-- Negating a regular matrix negates its full value. -/
theorem neg {e : L[X] →+* K} {α : L}
    {A : Matrix (Fin (w + 1)) (Fin (w + 1)) K} {V : Matrix (Fin (w + 1)) (Fin (w + 1)) L}
    (h : RemoteMatrixValue (w := w) e α A V) : RemoteMatrixValue (w := w) e α (-A) (-V) := by
  simpa only [map_neg, map_one, eval_neg, eval_one, neg_one_smul] using
    polynomial_smul (-1 : L[X]) h

/-- Subtract two actual regular matrices at the same pole. -/
theorem sub {e : L[X] →+* K} {α : L}
    {A B : Matrix (Fin (w + 1)) (Fin (w + 1)) K} {V W : Matrix (Fin (w + 1)) (Fin (w + 1)) L}
    (hχ : e (X - C α) ≠ 0)
    (hA : RemoteMatrixValue (w := w) e α A V) (hB : RemoteMatrixValue (w := w) e α B W) :
    RemoteMatrixValue (w := w) e α (A - B) (V - W) := by
  simpa only [sub_eq_add_neg] using add hχ hA (neg hB)

/-- A regular term multiplied by the selected physical monic vanishes. -/
theorem pole_smul {e : L[X] →+* K} {α : L}
    {A : Matrix (Fin (w + 1)) (Fin (w + 1)) K} {V : Matrix (Fin (w + 1)) (Fin (w + 1)) L}
    (h : RemoteMatrixValue (w := w) e α A V) :
    RemoteMatrixValue (w := w) e α (e (X - C α) • A) 0 := by
  let p : L[X] := X - C α
  have hzero : p.eval α = 0 := by
    dsimp only [p]
    rw [eval_sub, eval_X, eval_C, sub_self]
  have hval : RemoteMatrixValue (w := w) e α (e p • A) (p.eval α • V) :=
    polynomial_smul p h
  rw [hzero, zero_smul] at hval
  exact hval

end RemoteMatrixValue

end SkewRestorationBash
