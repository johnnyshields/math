/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleReflection
import SkewRestorationBash.Exit.MultiplePackedIdentity
import SkewRestorationBash.Exit.StraightHeadGaugeTrace
import SkewRestorationBash.Exit.CellsThreeBandStatement

/-!
# The reflection kit of the pocket and run arguments

`refl M` is the weighted reflection `Ψ(U) = M⁻¹ (J Uᵀ J) M` of `MultipleReflection`, additive and
reversing products for an invertible `M`.  It fixes the lower Toeplitz matrices when `M` is one
(`refl_toeplitz`), in particular the stride shifts `T_q` and the multiplication matrices `M_v`.
With the native skew relation `Ψ(D) = -D`, and a fixed connection `Ω`, the adjacent operators
`A_q = T_q D + Ω_q` and `E_q = D T_q - Ω_q` are exchanged: `Ψ(A_q) = -E_q`, `Ψ(E_q) = -A_q`.
The Riccati form `R_q(A, B) = A (T_q D + K_q) + (D T_q - K_q) B + 2 A T_q B` is carried to
`R_q(-Ψ(B), -Ψ(A))`.
-/

open scoped Matrix

namespace SkewRestorationBash

section Kit

variable {d : ℕ} {K : Type*} [CommRing K] (M : Matrix (Fin d) (Fin d) K)

theorem revConj_nsmul (n : ℕ) (U : Matrix (Fin d) (Fin d) K) :
    revConj (n • U) = n • revConj U := by
  ext i j; simp only [revConj_apply, Matrix.smul_apply]

theorem refl_add (U V : Matrix (Fin d) (Fin d) K) : refl M (U + V) = refl M U + refl M V := by
  unfold refl; rw [revConj_add]; simp [Matrix.mul_add, Matrix.add_mul]

theorem refl_nsmul (n : ℕ) (U : Matrix (Fin d) (Fin d) K) : refl M (n • U) = n • refl M U := by
  unfold refl; rw [revConj_nsmul, Matrix.mul_smul, Matrix.smul_mul]

theorem refl_one (hM : IsUnit M.det) : refl M (1 : Matrix (Fin d) (Fin d) K) = 1 := by
  unfold refl; rw [revConj_one]; simp [Matrix.nonsing_inv_mul _ hM]

/-- `Ψ` reverses products. -/
theorem refl_mul (hM : IsUnit M.det) (U V : Matrix (Fin d) (Fin d) K) :
    refl M (U * V) = refl M V * refl M U := by
  unfold refl
  rw [revConj_mul]
  calc M⁻¹ * (revConj V * revConj U) * M
      = M⁻¹ * revConj V * (M * M⁻¹) * revConj U * M := by
        rw [Matrix.mul_nonsing_inv _ hM, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = M⁻¹ * revConj V * M * (M⁻¹ * revConj U * M) := by simp only [Matrix.mul_assoc]

/-- `Ψ` fixes the lower Toeplitz matrices when its weight is one. -/
theorem refl_toeplitz (hM : IsUnit M.det) (m : ℕ → K) (hMt : M = Shields.toeplitzLower m d)
    (t : ℕ → K) : refl M (Shields.toeplitzLower t d) = Shields.toeplitzLower t d :=
  refl_of_commute M hM _ (revConj_toeplitzLower t) (by rw [hMt]; exact toeplitzLower_commute _ _ _)

/-- **`Ψ(A_q) = -E_q`.**  With `Ψ(D) = -D`, `Ψ(T) = T`, `Ψ(Ω) = Ω`. -/
theorem refl_adjacent_left (hM : IsUnit M.det) (T D Ω : Matrix (Fin d) (Fin d) K)
    (hD : refl M D = -D) (hT : refl M T = T) (hΩ : refl M Ω = Ω) :
    refl M (T * D + Ω) = -(D * T - Ω) := by
  rw [refl_add, refl_mul M hM, hD, hT, hΩ, Matrix.neg_mul]
  abel

/-- **`Ψ(E_q) = -A_q`.** -/
theorem refl_adjacent_right (hM : IsUnit M.det) (T D Ω : Matrix (Fin d) (Fin d) K)
    (hD : refl M D = -D) (hT : refl M T = T) (hΩ : refl M Ω = Ω) :
    refl M (D * T - Ω) = -(T * D + Ω) := by
  rw [refl_sub, refl_mul M hM, hD, hT, hΩ, Matrix.mul_neg]
  abel

/-- The Riccati form `R_q(A, B) = A (T D + K) + (D T - K) B + 2 A T B`. -/
def riccatiForm (T D Kq A B : Matrix (Fin d) (Fin d) K) : Matrix (Fin d) (Fin d) K :=
  A * (T * D + Kq) + (D * T - Kq) * B + 2 • (A * T * B)

/-- **`Ψ(R_q(A, B)) = R_q(-Ψ(B), -Ψ(A))`.** -/
theorem refl_riccatiForm (hM : IsUnit M.det) (T D Kq : Matrix (Fin d) (Fin d) K)
    (hD : refl M D = -D) (hT : refl M T = T) (hK : refl M Kq = Kq)
    (A B : Matrix (Fin d) (Fin d) K) :
    refl M (riccatiForm T D Kq A B) = riccatiForm T D Kq (-refl M B) (-refl M A) := by
  unfold riccatiForm
  rw [refl_add, refl_add, refl_nsmul, refl_mul M hM, refl_mul M hM, refl_mul M hM,
    refl_mul M hM, refl_adjacent_left M hM T D Kq hD hT hK,
    refl_adjacent_right M hM T D Kq hD hT hK, hT]
  simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
  abel

end Kit

section Fixed

variable {w : ℕ}

/-- `Ψ` fixes the stride shifts `T_q`, for a lower Toeplitz weight. -/
theorem refl_strideShift {K : Type*} [Field K] (M : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (hM : IsUnit M.det) (m : ℕ → K) (hMt : M = Shields.toeplitzLower m (w + 1)) (q : ℕ) :
    refl M (ordinaryStrideShift K (w + 1) q) = ordinaryStrideShift K (w + 1) q := by
  have h := refl_toeplitz M hM m hMt
    (fun n => PowerSeries.coeff n (PowerSeries.X ^ q : PowerSeries K))
  rw [strideShift_eq_toeplitz]
  exact h

open SkewCoframeRigidity.Coframe (CohField) in
/-- `Ψ` fixes the multiplication matrices `M_v` for a lower Toeplitz weight. -/
theorem refl_connMat (M : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) (hM : IsUnit M.det)
    (m : ℕ → CohField) (hMt : M = Shields.toeplitzLower m (w + 1))
    (v : Fin (w + 1) → CohField) : refl M (connMat v) = connMat v :=
  refl_toeplitz M hM m hMt _

end Fixed

end SkewRestorationBash
