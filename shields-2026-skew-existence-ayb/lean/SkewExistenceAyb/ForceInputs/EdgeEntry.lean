/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.ForceInputs.Nabla

/-!
# `∇_y` of one kernel entry

The entrywise form of `∇_y C = C Z^y C - M_{C[·,y]} C - C M_{C_{A*}[·,y]}`, from which
`eq:edge-interior` starts.
-/

namespace SkewExistenceAyb.ForceInputs

open Finset Matrix SkewGluing SkewExistenceAyb SkewExistenceAyb.LastColumn
open PowerSeries (coeff)

variable {A : Diagram} {N : ℕ}

/-- **`∇_y [C]_{IJ}`** as its three convolutions, `1 ≤ y ≤ N`. -/
theorem nabla_entry (hA : IsConnectedSkew A) (hN : span A = N) (hN' : span (rotate A) = N)
    (y : ℕ+) (hy : (y : ℕ) ≤ N) {I J : ℕ} (hI : I ≤ N) (hJ : J ≤ N) :
    nab hA N y (kernelEntry hA hN I J)
      = (∑ k ∈ Icc (y : ℕ) N, kernelEntry hA hN I k * kernelEntry hA hN (k - y) J)
        - (∑ k ∈ range (I + 1), kernelEntry hA hN (I - k) y * kernelEntry hA hN k J)
        - ∑ k ∈ Icc J N, kernelEntry hA hN I k
            * kernelEntry (isConnectedSkew_rotate hA) hN' (k - J) y := by
  have I1 : I < N + 1 := by omega
  have J1 : J < N + 1 := by omega
  have h := congrFun (congrFun (nabla_kernel hA hN hN' y hy) ⟨I, I1⟩) ⟨J, J1⟩
  have lhs : nabM hA y (kernelM hA hN) ⟨I, I1⟩ ⟨J, J1⟩ = nab hA N y (kernelEntry hA hN I J) :=
    rfl
  -- a convolution over `[a, N]`, read on `Fin`
  have onFin : ∀ (a : ℕ) (f : ℕ → HField) (g : Fin (N + 1) → HField),
      (∀ k : Fin (N + 1), g k = if a ≤ k.val then f k.val else 0) →
      ∑ k, g k = ∑ k ∈ Icc a N, f k := by
    intro a f g hg
    rw [sum_congr rfl fun k _ => hg k,
      Fin.sum_univ_eq_sum_range (fun k => if a ≤ k then f k else 0), ← sum_filter]
    exact sum_congr (by ext k; simp only [mem_filter, mem_range, mem_Icc]; omega) fun _ _ => rfl
  have first : (kernelM hA hN * toep N (PowerSeries.X ^ (y : ℕ)) * kernelM hA hN) ⟨I, I1⟩ ⟨J, J1⟩
      = ∑ k ∈ Icc (y : ℕ) N, kernelEntry hA hN I k * kernelEntry hA hN (k - y) J := by
    have shift : ∀ k : Fin (N + 1), (toep N (PowerSeries.X ^ (y : ℕ)) * kernelM hA hN) k ⟨J, J1⟩
        = if (y : ℕ) ≤ k.val then kernelEntry hA hN (k.val - y) J else 0 := by
      intro k
      have kl := k.isLt
      rw [mul_apply]
      split_ifs with yk
      · rw [sum_eq_single (⟨k.val - y, by omega⟩ : Fin (N + 1))]
        · simp only [toep, of_apply, kernelM, Fin.le_def]
          rw [ite_eq_left (by omega), PowerSeries.coeff_X_pow, ite_eq_left (by omega), one_mul]
        · intro j _ hj
          have ne : j.val ≠ k.val - y := fun c => hj (Fin.ext c)
          simp only [toep, of_apply, Fin.le_def, PowerSeries.coeff_X_pow]
          split_ifs <;> first | rw [zero_mul] | omega
        · exact fun c => absurd (mem_univ _) c
      · refine sum_eq_zero fun j _ => ?_
        simp only [toep, of_apply, Fin.le_def, PowerSeries.coeff_X_pow]
        split_ifs <;> first | rw [zero_mul] | omega
    rw [Matrix.mul_assoc, mul_apply]
    refine onFin _ _ _ fun k => ?_
    rw [shift, mul_ite, mul_zero]
    rfl
  have second : (toep N (columnSeries hA hN y) * kernelM hA hN) ⟨I, I1⟩ ⟨J, J1⟩
      = ∑ k ∈ range (I + 1), kernelEntry hA hN (I - k) y * kernelEntry hA hN k J := by
    rw [mul_apply]
    have term : ∀ k : Fin (N + 1), toep N (columnSeries hA hN y) ⟨I, I1⟩ k
          * kernelM hA hN k ⟨J, J1⟩
        = if k.val ≤ I then kernelEntry hA hN (I - k.val) y * kernelEntry hA hN k.val J
          else 0 := by
      intro k
      simp only [toep, of_apply, Fin.le_def, columnSeries, PowerSeries.coeff_mk, kernelM]
      rw [ite_eq_left (show I - k.val ≤ N by omega)]
      split_ifs <;> first | rfl | exact zero_mul _
    rw [sum_congr rfl fun k _ => term k, Fin.sum_univ_eq_sum_range
      (fun k => if k ≤ I then kernelEntry hA hN (I - k) y * kernelEntry hA hN k J else 0),
      ← sum_filter]
    exact sum_congr (by ext k; simp only [mem_filter, mem_range]; omega) fun _ _ => rfl
  have third : (kernelM hA hN * toep N (columnSeries (isConnectedSkew_rotate hA) hN' y))
        ⟨I, I1⟩ ⟨J, J1⟩
      = ∑ k ∈ Icc J N, kernelEntry hA hN I k
          * kernelEntry (isConnectedSkew_rotate hA) hN' (k - J) y := by
    rw [mul_apply]
    refine onFin _ _ _ fun k => ?_
    have kl := k.isLt
    simp only [toep, of_apply, Fin.le_def, columnSeries, PowerSeries.coeff_mk, kernelM]
    rw [ite_eq_left (show k.val - J ≤ N by omega)]
    split_ifs <;> first | rfl | exact mul_zero _
  rw [lhs, Matrix.sub_apply, Matrix.sub_apply, first, second, third] at h
  exact h

end SkewExistenceAyb.ForceInputs
