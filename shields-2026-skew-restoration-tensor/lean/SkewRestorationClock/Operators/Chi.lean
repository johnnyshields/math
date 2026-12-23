/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Chi.lean (proper square)
import SkewRestorationClock.Operators.Border

/-!
# The variation of the terminal Schur complement

Formalizes `shields-2026-skew-restoration-clock.tex`, «The two readings of the Jacobi--Trudi
determinant» (`sec:clock`, `lem:paired`, first paragraph of the proof).

For any derivation `D` of the coefficient field, the Schur complement
`χ = M[b, a] - M[b, ·] L M[·, a]` of a padded inverse `L` satisfies
`D χ = w ⬝ (D M) u` with `u = e_a - L M[·, a]` and `w = e_b - M[b, ·] L`
(`derivation_borderChi`; `D L = -L (D M) L` is used for the full matrix `D M`, no agreement
hypothesis).  For the Toeplitz matrix of `H` this is
`D χ = [z^m] (G · D H)` with `G = U U*` (`derivation_chi_toeplitz`), so that
`∂_{h_i} χ = [z^{m-i}] G` for the variation `D H = z^i` (`partial_chi_monomial`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix Finset

variable {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]
  (D : Derivation ℤ K K) {M L : Matrix n n K} {C I : Finset n}

omit [DecidableEq n] in
theorem derivation_dotProduct (x y : n → K) :
    D (x ⬝ᵥ y) = (fun c => D (x c)) ⬝ᵥ y + x ⬝ᵥ (fun c => D (y c)) := by
  simp only [dotProduct, map_sum, Derivation.leibniz, smul_eq_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ => by ring

/-- **`D χ = w ⬝ (D M) u`**. -/
theorem derivation_borderChi (a b : n) (hL : IsPaddedInverse M L C I) :
    D (borderChi M L a b) = borderW M L b ⬝ᵥ (matD D M *ᵥ borderU M L a) := by
  set E := matD D M with hE
  set x : n → K := L *ᵥ fun i => M i a with hx
  have hDL : matD D L = -(L * E * L) := hL.matD_eq D
  have hDx : (fun c => D (x c)) = -(L *ᵥ (E *ᵥ x)) + L *ᵥ fun i => E i a := by
    have := matD_mulVec D L (fun i => M i a)
    rw [hx]
    rw [this, hDL, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rfl
  have h1 : D (borderChi M L a b) = E b a - ((fun c => E b c) ⬝ᵥ x +
      (fun c => M b c) ⬝ᵥ (-(L *ᵥ (E *ᵥ x)) + L *ᵥ fun i => E i a)) := by
    rw [borderChi, map_sub, ← hx, derivation_dotProduct, hDx]
    rfl
  have h2 : matD D M *ᵥ borderU M L a = (fun i => E i a) - E *ᵥ x := by
    rw [borderU, ← hx, Matrix.mulVec_sub, Matrix.mulVec_single_one]
    rfl
  rw [h1, h2, borderW, sub_dotProduct, single_dotProduct, one_mul, ← Matrix.dotProduct_mulVec]
  simp only [Pi.sub_apply, Matrix.mulVec_sub, dotProduct_sub, dotProduct_add, dotProduct_neg,
    Matrix.mulVec_add, Matrix.mulVec_neg]
  have : (E *ᵥ x) b = (fun c => E b c) ⬝ᵥ x := rfl
  rw [this]
  ring

section Toeplitz

open PowerSeries

variable {m : ℕ}

theorem coeff_mul_eq_sum_rev (f g : K⟦X⟧) :
    coeff m (f * g) = ∑ i : Fin (m + 1), coeff (m - (i : ℕ)) f * coeff (i : ℕ) g := by
  rw [mul_comm, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    ← Fin.sum_univ_eq_sum_range (fun k => coeff k g * coeff (m - k) f) (m + 1)]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **`D χ = [z^m] (G · D H)`** with `G = U^* U` (`U^*` is `U` of the turned board, built with the
antidiagonal transpose of `L`). -/
theorem derivation_chi_toeplitz {H : K⟦X⟧} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
    {C I : Finset (Fin (m + 1))} (hL : IsPaddedInverse (mulMat m H) L C I) :
    D (coeff m (valueV m L H)) =
      coeff m (unitU m (antiT L) H * unitU m L H * serD D H) := by
  rw [← borderChi_eq_coeff, derivation_borderChi D 0 (Fin.last m) hL, matD_mulMat,
    borderU_eq_unitU, mulMat_mulVec]
  rw [show unitU m (antiT L) H * unitU m L H * serD D H =
    unitU m (antiT L) H * (serD D H * unitU m L H) by ring, coeff_mul_eq_sum_rev]
  simp only [dotProduct, borderW_eq_unitU_antiT, coeffVec]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (i.rev : ℕ) = m - (i : ℕ) by rw [Fin.val_rev]; omega]

/-- **`∂_{h_k} χ = [z^{m-k}] G`** for the variation `D H = z^k`, `0 ≤ k ≤ m`. -/
theorem partial_chi_monomial {H : K⟦X⟧} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
    {C I : Finset (Fin (m + 1))} (hL : IsPaddedInverse (mulMat m H) L C I) {k : ℕ} (hk : k ≤ m)
    (hD : serD D H = X ^ k) :
    D (coeff m (valueV m L H)) = coeff (m - k) (unitU m (antiT L) H * unitU m L H) := by
  rw [derivation_chi_toeplitz D hL, hD, coeff_mul_X_pow']
  simp [hk]

end Toeplitz

end SkewRestorationClock.Operators
