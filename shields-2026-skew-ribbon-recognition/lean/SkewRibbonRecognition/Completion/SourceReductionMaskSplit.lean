/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Comparison.CurrentDegree

/-!
# The nonnegative-label aggregate of the global scalar

`shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`, "The whole negative
mask"): "Subtract the two raw global contractions first.  Jacobi's identity expresses their
nonnegative-label aggregate in terms of the whole source, its signed proper corner, and their
complete positive derivatives.  At the unit label the group for a rank-`k` determinant `P` is
`kP - ∑_{j>0} h_j ∂_{h_j} P`.  Those data and ranks are common, so this entire aggregate cancels."

For a profile `P` with whole function `e = det A`, span `S` and `c = ∂_{h_S} e`, the part
`(adj A · K_Q^{≥} · adj A)(ζ = 0, ξ = S)` of the global scalar coming from the entries of
`K_Q = (h_{Q + ξ_i - ζ_j})` with `ξ_i - ζ_j ≥ 0` is a function of `e` and `S` alone
(`posGlobal_eq`).  Hence two profiles with the same whole function and span have global scalars
that differ exactly by their mask parts (`globalScalar_sub_eq`), where the mask
`K_Q^{<}` keeps the entries with `ξ_i - ζ_j < 0` (`maskGlobal`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Matrix Finset SkewRibbonRecognition.Comparison

section masksplit

variable {n : ℕ}

/-- The full mask `K_Q^{<}`: the entries of `K_Q` with a negative difference of beta values. -/
noncomputable def maskMat (P : Profile n) (Q : ℤ) : Matrix (Fin (n + 1)) (Fin (n + 1)) Lambda :=
  Matrix.of fun i j => if P.xi i - P.zeta j < 0 then hh (Q + P.xi i - P.zeta j) else 0

/-- The global contraction of the mask. -/
noncomputable def maskGlobal (P : Profile n) (Q : ℤ) : Lambda :=
  (adjugate (Comparison.jtMatrix P 0) * maskMat P Q * adjugate (Comparison.jtMatrix P 0)) (Fin.last n) 0

/-- The nonnegative-label part of the global contraction. -/
noncomputable def posGlobal (P : Profile n) (Q : ℤ) : Lambda :=
  globalScalar P Q - maskGlobal P Q

theorem zeta_nonneg (P : Profile n) (j : Fin (n + 1)) : 0 ≤ P.zeta j := by
  rw [← P.zeta_last]; exact P.zeta_strictAnti.antitone (Fin.le_last j)

theorem diff_le_span (P : Profile n) (i j : Fin (n + 1)) : P.xi i - P.zeta j ≤ P.xi 0 := by
  have hxi : P.xi i ≤ P.xi 0 := P.xi_strictAnti.antitone (Fin.zero_le i)
  have := zeta_nonneg P j
  omega

/-- The contraction of an entrywise function of the nonnegative differences is a sum over the
differences `m ∈ [0, S]`. -/
theorem sum_by_diff (P : Profile n) (f : ℤ → Lambda) (u v : Fin (n + 1) → Lambda) :
    ∑ i, ∑ j, u i * (if 0 ≤ P.xi i - P.zeta j then f (P.xi i - P.zeta j) else 0) * v j =
      ∑ m ∈ Finset.range ((P.xi 0).toNat + 1), f m *
        ∑ i, ∑ j, (if P.xi i - P.zeta j = (m : ℤ) then u i * v j else 0) := by
  classical
  have e : ∑ m ∈ Finset.range ((P.xi 0).toNat + 1), f m *
        ∑ i, ∑ j, (if P.xi i - P.zeta j = (m : ℤ) then u i * v j else 0) =
      ∑ i, ∑ j, ∑ m ∈ Finset.range ((P.xi 0).toNat + 1),
        f m * (if P.xi i - P.zeta j = (m : ℤ) then u i * v j else 0) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [e]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : 0 ≤ P.xi i - P.zeta j
  · have hle := diff_le_span P i j
    rw [if_pos h]
    rw [Finset.sum_eq_single ((P.xi i - P.zeta j).toNat)]
    · rw [if_pos (by omega)]
      have : (((P.xi i - P.zeta j).toNat : ℕ) : ℤ) = P.xi i - P.zeta j := Int.toNat_of_nonneg h
      rw [this]; ring
    · intro m _ hm
      rw [if_neg (by omega)]; simp
    · intro hm
      exfalso; apply hm
      rw [Finset.mem_range]; omega
  · rw [if_neg h]
    simp only [mul_zero, zero_mul]
    symm
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [if_neg (by omega)]; simp

/-- The contribution `G_m` of the differences equal to `m` to the global contraction. -/
noncomputable def diffContr (P : Profile n) (m : ℕ) : Lambda :=
  ∑ i, ∑ j, if P.xi i - P.zeta j = (m : ℤ) then
    adjugate (Comparison.jtMatrix P 0) (Fin.last n) i * adjugate (Comparison.jtMatrix P 0) j 0 else 0

/-- The contraction `(adj A · X · adj A)(ζ = 0, ξ = S)` as a double sum. -/
theorem contr_eq (P : Profile n) (X : Matrix (Fin (n + 1)) (Fin (n + 1)) Lambda) :
    (adjugate (Comparison.jtMatrix P 0) * X * adjugate (Comparison.jtMatrix P 0)) (Fin.last n) 0 =
      ∑ i, ∑ j, adjugate (Comparison.jtMatrix P 0) (Fin.last n) i * X i j * adjugate (Comparison.jtMatrix P 0) j 0 := by
  simp only [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- **The nonnegative-label part as a sum over the differences.** -/
theorem posGlobal_eq_sum (P : Profile n) (Q : ℤ) :
    posGlobal P Q = ∑ m ∈ Finset.range ((P.xi 0).toNat + 1), hh (Q + m) * diffContr P m := by
  unfold posGlobal maskGlobal globalScalar
  rw [contr_eq, contr_eq, ← Finset.sum_sub_distrib]
  have := sum_by_diff P (fun d => hh (Q + d))
    (fun i => adjugate (Comparison.jtMatrix P 0) (Fin.last n) i) (fun j => adjugate (Comparison.jtMatrix P 0) j 0)
  unfold diffContr
  rw [← this]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : 0 ≤ P.xi i - P.zeta j
  · have : ¬ (P.xi i - P.zeta j < 0) := by omega
    simp only [maskMat, Comparison.jtMatrix, Matrix.of_apply, if_neg this, if_pos h]
    ring_nf
  · have : P.xi i - P.zeta j < 0 := by omega
    simp only [maskMat, Comparison.jtMatrix, Matrix.of_apply, if_pos this, if_neg h]
    ring

/-- The corner cofactor `c = adj A (ζ = 0, ξ = S)` is `∂_{h_S} e`. -/
theorem corner_eq_dh (P : Profile n) :
    adjugate (Comparison.jtMatrix P 0) (Fin.last n) 0 = dh (cornerIdx P) P.schur := by
  rw [← det_jtMatrix_zero, derivation_det_eq_trace (dh (cornerIdx P)), jtMatrix_map_dh]
  rw [trace_mul_comm, trace_single_mul]
  simp

/-- The matrix of the entries with difference `m` is the derivative of `A` along `h_m`. -/
theorem jtMatrix_map_dh_pos (P : Profile n) (m : ℕ+) :
    (Comparison.jtMatrix P 0).map (dh m) =
      Matrix.of fun i j => if P.xi i - P.zeta j = (m : ℤ) then (1 : Lambda) else 0 := by
  refine Matrix.ext fun i j => ?_
  simp [Matrix.map_apply, Comparison.jtMatrix, dh_hh]

/-- **The positive derivative of the whole function against the corner.** -/
theorem diffContr_pos (P : Profile n) (m : ℕ+) :
    diffContr P m = dh m P.schur * dh (cornerIdx P) P.schur -
      P.schur * dh m (dh (cornerIdx P) P.schur) := by
  have h := congrArg (fun M => M (Fin.last n) 0)
    (det_smul_map_adjugate (dh m) (Comparison.jtMatrix P 0))
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply] at h
  rw [det_jtMatrix_zero, Matrix.map_apply, corner_eq_dh] at h
  have hc : diffContr P m =
      (adjugate (Comparison.jtMatrix P 0) * (Comparison.jtMatrix P 0).map (dh m) *
        adjugate (Comparison.jtMatrix P 0)) (Fin.last n) 0 := by
    rw [contr_eq, jtMatrix_map_dh_pos]
    unfold diffContr
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.of_apply]
    split_ifs <;> simp
  rw [hc]
  linear_combination h

/-- The unit-label Euler identity: `∑_{m ≥ 0} h_m G_m = e · c`. -/
theorem euler_diffContr (P : Profile n) :
    ∑ m ∈ Finset.range ((P.xi 0).toNat + 1), hh (m : ℤ) * diffContr P m =
      P.schur * dh (cornerIdx P) P.schur := by
  have h2 : (adjugate (Comparison.jtMatrix P 0) * Comparison.jtMatrix P 0 *
      adjugate (Comparison.jtMatrix P 0)) (Fin.last n) 0 =
      P.schur * adjugate (Comparison.jtMatrix P 0) (Fin.last n) 0 := by
    rw [adjugate_mul, ← det_jtMatrix_zero]
    simp
  rw [contr_eq] at h2
  have h3 : ∀ i j, adjugate (Comparison.jtMatrix P 0) (Fin.last n) i *
      Comparison.jtMatrix P 0 i j * adjugate (Comparison.jtMatrix P 0) j 0 =
      adjugate (Comparison.jtMatrix P 0) (Fin.last n) i *
        (if 0 ≤ P.xi i - P.zeta j then hh (P.xi i - P.zeta j) else 0) *
          adjugate (Comparison.jtMatrix P 0) j 0 := by
    intro i j
    have e : Comparison.jtMatrix P 0 i j = hh (P.xi i - P.zeta j) := by
      simp [Comparison.jtMatrix]
    by_cases hd : 0 ≤ P.xi i - P.zeta j
    · rw [e, if_pos hd]
    · have : P.xi i - P.zeta j < 0 := by omega
      rw [e, if_neg hd, hh_of_neg this]
  simp only [h3] at h2
  rw [sum_by_diff P (fun d => hh d) (fun i => adjugate (Comparison.jtMatrix P 0) (Fin.last n) i)
    (fun j => adjugate (Comparison.jtMatrix P 0) j 0)] at h2
  rw [corner_eq_dh] at h2
  exact h2

/-- The coefficient of `h_{Q+m}` in the nonnegative-label part, for `m > 0`. -/
noncomputable def diffForm (s : Lambda) (S : ℕ+) (m : ℕ) : Lambda :=
  if h : 0 < m then dh ⟨m, h⟩ s * dh S s - s * dh ⟨m, h⟩ (dh S s) else 0

/-- The nonnegative-label part as a function of the whole function and the span alone. -/
noncomputable def posForm (s : Lambda) (S : ℕ+) (Q : ℤ) : Lambda :=
  hh Q * (s * dh S s - ∑ m ∈ Finset.range ((S : ℕ) + 1), hh (m : ℤ) * diffForm s S m) +
    ∑ m ∈ Finset.range ((S : ℕ) + 1), hh (Q + m) * diffForm s S m

/-- **The nonnegative-label aggregate is a function of the whole function and the span.** -/
theorem posGlobal_eq (P : Profile n) (Q : ℤ) :
    posGlobal P Q = posForm P.schur (cornerIdx P) Q := by
  have hS : ((cornerIdx P : ℕ+) : ℕ) = (P.xi 0).toNat := rfl
  have hG : ∀ m : ℕ, diffContr P (m + 1) = diffForm P.schur (cornerIdx P) (m + 1) := by
    intro m
    unfold diffForm
    rw [dif_pos (Nat.succ_pos m)]
    have := diffContr_pos P ⟨m + 1, Nat.succ_pos m⟩
    simpa using this
  have key : ∀ F : ℕ → Lambda,
      ∑ m ∈ Finset.range ((P.xi 0).toNat + 1), F m * diffContr P m =
        F 0 * diffContr P 0 + ∑ m ∈ Finset.range ((P.xi 0).toNat + 1),
          F m * diffForm P.schur (cornerIdx P) m := by
    intro F
    rw [Finset.sum_range_succ' (fun m => F m * diffContr P m),
      Finset.sum_range_succ' (fun m => F m * diffForm P.schur (cornerIdx P) m)]
    have h0 : diffForm P.schur (cornerIdx P) 0 = 0 := by simp [diffForm]
    rw [h0, mul_zero, add_zero, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun m _ => by rw [hG m]
  have hE := euler_diffContr P
  rw [key (fun m => hh (m : ℤ))] at hE
  rw [posGlobal_eq_sum, key (fun m => hh (Q + m))]
  unfold posForm
  rw [hS]
  simp only [Nat.cast_zero, add_zero, hh_zero, one_mul] at hE ⊢
  have : diffContr P 0 = P.schur * dh (cornerIdx P) P.schur -
      ∑ m ∈ Finset.range ((P.xi 0).toNat + 1), hh (m : ℤ) * diffForm P.schur (cornerIdx P) m := by
    linear_combination hE
  rw [this]

/-- **The raw global scalars of two profiles with the same whole function and span differ exactly
by their masks.** -/
theorem globalScalar_sub_eq {n' : ℕ} (P : Profile n) (P' : Profile n') (he : P.schur = P'.schur)
    (hS : P.xi 0 = P'.xi 0) (Q : ℤ) :
    globalScalar P Q - globalScalar P' Q = maskGlobal P Q - maskGlobal P' Q := by
  have h1 := posGlobal_eq P Q
  have h2 := posGlobal_eq P' Q
  rw [he, cornerIdx_eq hS] at h1
  unfold posGlobal at h1 h2
  linear_combination h1 - h2

end masksplit

end SkewRibbonRecognition
