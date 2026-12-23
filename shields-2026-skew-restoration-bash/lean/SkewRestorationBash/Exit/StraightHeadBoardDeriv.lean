/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.StraightHeadJacobi
import Mathlib.Algebra.MvPolynomial.PDeriv
import SkewRestorationBash.Exit.SingleRawAffine

/-!
# The derivative of a generic Toeplitz board determinant

The generic board of rows `r` and columns `c` is `(h_{r i - c j})` in the polynomial ring on the
raws `h_n`, `n ∈ ℤ`.  Its determinant differentiates in `h_t` to the trace of the adjugate against
the shift pattern `T_t`, the entries with `r i - c j = t`.  With an invertible determinant this is
`tr(P_B T_t) = ∂_{h_t} log det A_B` for `P_B = A_B⁻¹`
(`a27central:identities`, the log-derivative step).
-/

open MvPolynomial

namespace SkewRestorationBash

/-- The generic board matrix in the raws `h_n`. -/
noncomputable def genBoard {m : ℕ} (r c : Fin m → ℤ) : Matrix (Fin m) (Fin m) (MvPolynomial ℤ ℚ) :=
  Matrix.of fun i j => X (r i - c j)

/-- The partial derivative of a generic board determinant against `h_t`. -/
theorem pderiv_det_genBoard {m : ℕ} (r c : Fin m → ℤ) (t : ℤ) :
    pderiv t (genBoard r c).det =
      ∑ j, ∑ i, if r i - c j = t then (genBoard r c).adjugate j i else 0 := by
  classical
  rw [Matrix.derivation_det_eq_trace]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.map_apply, genBoard,
    Matrix.of_apply, pderiv_X]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : r i - c j = t
  · simp [h]
  · simp [h]

/-- A polynomial over a field of characteristic zero with all partial derivatives zero is
constant. -/
theorem eq_C_of_pderiv_eq_zero {σ K : Type*} [DecidableEq σ] [Field K] [CharZero K] {p : MvPolynomial σ K}
    (h : ∀ i, pderiv i p = 0) : p = C (p.coeff 0) := by
  ext m
  rw [coeff_C]
  by_cases hm : m = 0
  · subst hm; simp
  · obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
      by_contra hne
      push Not at hne
      exact hm (Finsupp.ext hne)
    have hle : Finsupp.single i 1 ≤ m := by
      intro j
      by_cases hj : j = i
      · subst hj; simp; omega
      · simp [Finsupp.single_apply, Ne.symm hj]
    obtain ⟨m', hm'⟩ : ∃ m' : σ →₀ ℕ, m' + Finsupp.single i 1 = m :=
      ⟨m - Finsupp.single i 1, tsub_add_cancel_of_le hle⟩
    have e := congrArg (fun q : MvPolynomial σ K => q.coeff m') (h i)
    simp only [coeff_pderiv, hm'] at e
    have e0 : (0 : MvPolynomial σ K).coeff m' = 0 := by simp
    rw [e0] at e
    have hmi : ((m' i : ℕ) : K) + 1 ≠ 0 := by
      have : (m' i : K) + 1 = ((m' i + 1 : ℕ) : K) := by push_cast; ring
      rw [this]
      exact_mod_cast Nat.succ_ne_zero (m' i)
    rw [if_neg (Ne.symm hm)]
    exact (mul_eq_zero.mp e).resolve_right hmi

/-- Reflecting a board about a center `K` exchanges its row and column lists and transposes its
matrix. -/
theorem genBoard_reflect {m : ℕ} (r c : Fin m → ℤ) (K : ℤ) :
    genBoard (fun i => K - c i) (fun j => K - r j) = (genBoard r c).transpose := by
  ext i j
  simp only [genBoard, Matrix.of_apply, Matrix.transpose_apply]
  rw [show (K - c i) - (K - r j) = r j - c i by ring]

/-- The determinant of a generic board is unchanged by reflection. -/
theorem det_genBoard_reflect {m : ℕ} (r c : Fin m → ℤ) (K : ℤ) :
    (genBoard (fun i => K - c i) (fun j => K - r j)).det = (genBoard r c).det := by
  rw [genBoard_reflect, Matrix.det_transpose]

/-- The trace is invariant under a reindexing. -/
theorem trace_submatrix_equiv' {n o α : Type*} [Fintype n] [Fintype o] [AddCommMonoid α]
    (M : Matrix n n α) (e : o ≃ n) : Matrix.trace (M.submatrix e e) = Matrix.trace M := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e (fun i => M i i)

/-- The generic board is `PeriodBand.rawMatrix` at the raws `X`, up to the definition. -/
theorem genBoard_eq_rawMatrix {m : ℕ} (r c : Fin m → ℤ) :
    genBoard r c = PeriodBand.rawMatrix (fun n : ℤ => (X n : MvPolynomial ℤ ℚ)) r c := rfl


/-- The weighted sum of the partial derivatives of a generic board determinant is `m` times the
determinant: `Σ_t h_t ∂_{h_t} det A_B = |B| det A_B`.  Here `T` is any finite set of raws
containing every difference `r i - c j`. -/
theorem sum_X_mul_pderiv_det_genBoard {m : ℕ} (r c : Fin m → ℤ) (T : Finset ℤ)
    (hT : ∀ i j, r i - c j ∈ T) :
    ∑ t ∈ T, (X t : MvPolynomial ℤ ℚ) * pderiv t (genBoard r c).det =
      (m : MvPolynomial ℤ ℚ) * (genBoard r c).det := by
  classical
  have h1 : ∀ i j : Fin m, ∑ t ∈ T, (X t : MvPolynomial ℤ ℚ) *
      (if r i - c j = t then (genBoard r c).adjugate j i else 0) =
      (genBoard r c) i j * (genBoard r c).adjugate j i := by
    intro i j
    rw [Finset.sum_eq_single (r i - c j)]
    · simp [genBoard]
    · intro t _ ht
      simp [Ne.symm ht]
    · intro h
      exact absurd (hT i j) h
  have h2 : ∑ t ∈ T, (X t : MvPolynomial ℤ ℚ) * pderiv t (genBoard r c).det =
      ∑ j, ∑ i, (genBoard r c) i j * (genBoard r c).adjugate j i := by
    simp only [pderiv_det_genBoard, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    exact h1 i j
  have h3 : ∑ j, ∑ i, (genBoard r c) i j * (genBoard r c).adjugate j i =
      Matrix.trace ((genBoard r c) * (genBoard r c).adjugate) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    rw [Finset.sum_comm]
  rw [h2, h3, Matrix.mul_adjugate]
  simp [Matrix.trace]

end SkewRestorationBash
