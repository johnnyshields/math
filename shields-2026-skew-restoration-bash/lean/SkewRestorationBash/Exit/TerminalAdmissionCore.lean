/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CountReturnCore

/-!
# The algebraic core of the terminal admission (`a18local:terminal-admission`)

With both earlier pairs native, the right-operator equation `X (T_a D̄_t + M_{D̄_s e_a}) = 0`
(`0 ≤ a ≤ w`) has the symmetric part `T_a D̄_s + M_{D̄_s e_a}` in `(a, c)`, so interchanging `a`
and `c` and subtracting leaves `(d_t - d_s) δ (X_{·a} ρ_c - X_{·c} ρ_a) = 0`.  With `ρ_w = 1` and
`d_t ≠ d_s` this gives `X = u ρ` for the column `u = X e_w`.

This module is that implication.  The identification of the target boards with
`P_T + a r` (the reversed convolution identities `ρ G⁻¹ = rev(c)`, `ρ C⁻¹ = rev(g)`) and the
classification into the terminal spectrum (`terminal_spectrum_flags`) are not part of it.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohField)

variable {w : ℕ}

theorem strideShift_mul_apply (a : Fin (w + 1)) (D : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (k c : Fin (w + 1)) :
    (ordinaryStrideShift CohField (w + 1) a.val * D) k c =
      if h : a.val ≤ k.val then D ⟨k.val - a.val, by have := k.isLt; omega⟩ c else 0 := by
  rw [Matrix.mul_apply]
  by_cases h : a.val ≤ k.val
  · rw [dif_pos h, Finset.sum_eq_single ⟨k.val - a.val, by have := k.isLt; omega⟩]
    · simp [ordinaryStrideShift]; omega
    · intro j _ hj
      have : ¬ k.val = j.val + a.val := fun h' => hj (Fin.ext (by simp only; omega))
      simp [ordinaryStrideShift, this]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · rw [dif_neg h]
    refine Finset.sum_eq_zero fun j _ => ?_
    have : ¬ k.val = j.val + a.val := fun h' => h (by omega)
    simp [ordinaryStrideShift, this]

theorem connMat_apply' (v : Fin (w + 1) → CohField) (k c : Fin (w + 1)) :
    connMat v k c =
      if h : c.val ≤ k.val then v ⟨k.val - c.val, by have := k.isLt; omega⟩ else 0 := by
  simp only [connMat, Shields.toeplitzLower_apply, columnCoefficients]
  by_cases h : c.val ≤ k.val
  · have hlt : k.val - c.val < w + 1 := by have := k.isLt; omega
    simp [h, hlt]
  · simp [h]

/-- The symmetric part of the right operator is symmetric in the shift and the column. -/
theorem strideConn_symm (D : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) (a c k : Fin (w + 1)) :
    (ordinaryStrideShift CohField (w + 1) a.val * D + connMat (fun j => D j a)) k c =
      (ordinaryStrideShift CohField (w + 1) c.val * D + connMat (fun j => D j c)) k a := by
  simp only [Matrix.add_apply, strideShift_mul_apply, connMat_apply']
  split_ifs <;> first | rfl | (rw [add_comm])

/-- **The core of the terminal admission** (`a18local:terminal-admission`).  The right-operator
equation with `d_t ≠ d_s`, `δ ≠ 0` and `ρ_w = 1` gives `X = u ρ` for a column `u`. -/
theorem terminal_admission_core (D0 X : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (ρ : Fin (w + 1) → CohField) (δ ds dt : CohField) (hρ : ρ (Fin.last w) = 1) (hδ : δ ≠ 0)
    (hdd : dt - ds ≠ 0)
    (hX : ∀ a : Fin (w + 1), X * (ordinaryStrideShift CohField (w + 1) a.val *
        (D0 + dt • allocGap δ ρ) + connMat (fun k => (D0 + ds • allocGap δ ρ) k a)) = 0) :
    ∃ u : Fin (w + 1) → CohField, X = Matrix.vecMulVec u ρ := by
  set D := D0 + ds • allocGap δ ρ with hD
  have hM : ∀ a : Fin (w + 1), ordinaryStrideShift CohField (w + 1) a.val *
        (D0 + dt • allocGap δ ρ) + connMat (fun k => D k a) =
      (ordinaryStrideShift CohField (w + 1) a.val * D + connMat (fun k => D k a)) +
        (dt - ds) • (δ • Matrix.vecMulVec (Pi.single a 1) ρ) := by
    intro a
    have e : D0 + dt • allocGap δ ρ = D + (dt - ds) • allocGap δ ρ := by
      rw [hD, sub_smul]; abel
    rw [e, Matrix.mul_add, Matrix.mul_smul, allocGap_shift]
    abel
  have hrow : ∀ i a c : Fin (w + 1),
      ∑ k, X i k * (ordinaryStrideShift CohField (w + 1) a.val * D + connMat (fun j => D j a)) k c
        + (dt - ds) * (δ * (X i a * ρ c)) = 0 := by
    intro i a c
    have h := congrFun (congrFun (hX a) i) c
    rw [hM a, Matrix.mul_add, Matrix.add_apply] at h
    have e1 : (X * (ordinaryStrideShift CohField (w + 1) a.val * D +
        connMat (fun j => D j a))) i c =
        ∑ k, X i k * (ordinaryStrideShift CohField (w + 1) a.val * D +
          connMat (fun j => D j a)) k c := Matrix.mul_apply
    have hXe : X *ᵥ (Pi.single a 1 : Fin (w + 1) → CohField) = fun i => X i a := by
      funext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    have e2 : (X * ((dt - ds) • (δ • Matrix.vecMulVec (Pi.single a 1) ρ))) i c =
        (dt - ds) * (δ * (X i a * ρ c)) := by
      rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_vecMulVec, hXe]
      simp [Matrix.vecMulVec_apply]
    rw [e1, e2] at h
    exact h
  refine ⟨fun i => X i (Fin.last w), ?_⟩
  ext i a
  have h1 := hrow i a (Fin.last w)
  have h2 := hrow i (Fin.last w) a
  have hs : ∑ k, X i k * (ordinaryStrideShift CohField (w + 1) a.val * D +
        connMat (fun j => D j a)) k (Fin.last w) =
      ∑ k, X i k * (ordinaryStrideShift CohField (w + 1) (Fin.last w).val * D +
        connMat (fun j => D j (Fin.last w))) k a :=
    Finset.sum_congr rfl fun k _ => by rw [strideConn_symm]
  rw [hρ] at h1
  have key : (dt - ds) * δ * (X i a - X i (Fin.last w) * ρ a) = 0 := by
    linear_combination h1 - h2 - hs
  have hne : (dt - ds) * δ ≠ 0 := mul_ne_zero hdd hδ
  have := (mul_eq_zero.mp key).resolve_left hne
  simp only [Matrix.vecMulVec_apply]
  linear_combination this

end SkewRestorationBash
