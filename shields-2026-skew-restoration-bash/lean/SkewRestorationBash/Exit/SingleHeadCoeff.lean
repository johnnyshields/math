/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SingleRespBoard
import SkewRestorationBash.Exit.SingleSpliceGradient

/-!
# The coframe coefficient at a head's initial column

The solve against the proper matrix of a parent, restricted to the columns up to the end of a
head's block, is the solve against the context-and-head block alone, because every row of that block
lies below every later column.  The coefficient of `z^q` of the forward coframe, at the head's
initial column `q`, is minus that entry, hence `Ψ_K(B)`.
-/

namespace SkewRestorationBash

namespace HeadCoeff

open Matrix SkewGluing SkewRibbonPeriod.Response

/-- The solve at the trailing block of a decreasing list is the solve against the trailing block,
when every trailing row lies below every leading column. -/
theorem srcU_trailing {p q : ℕ} (I C : Fin (p + q) → ℤ)
    (hκ : (jtMatrix I C).det ≠ 0)
    (hκ₂ : (jtMatrix (fun i : Fin q => I (Fin.natAdd p i)) fun i : Fin q => C (Fin.natAdd p i)).det
      ≠ 0)
    (hz : ∀ (i : Fin q) (j : Fin p), I (Fin.natAdd p i) - C (Fin.castAdd q j) < 0) (i : Fin q) :
    srcU I C (Fin.natAdd p i) =
      srcU (fun i : Fin q => I (Fin.natAdd p i)) (fun i : Fin q => C (Fin.natAdd p i)) i := by
  unfold srcU
  have hb : (fun i : Fin q => srcB I (Fin.natAdd p i)) =
      srcB (fun i : Fin q => I (Fin.natAdd p i)) := rfl
  rw [← hb]
  refine SpliceCoframe.inv_mulVec_block_right _ (isUnit_iff_ne_zero.mp (srcMat_unit _ _ hκ)) _
    (isUnit_iff_ne_zero.mp (srcMat_unit _ _ hκ₂)) (srcB I) ?_ ?_ i
  · intro a b; simp [srcMat, jtMatrix]
  · intro a b; simp [srcMat, jtMatrix, hh_of_neg (hz a b)]

/-- Reversing both lists reverses the solve. -/
theorem srcU_rev {n : ℕ} (I C : Fin n → ℤ) (i : Fin n) :
    srcU (fun k => I (Fin.rev k)) (fun k => C (Fin.rev k)) i = srcU I C (Fin.rev i) := by
  unfold srcU
  have hM : srcMat (fun k => I (Fin.rev k)) (fun k => C (Fin.rev k)) =
      (srcMat I C).submatrix Fin.revPerm Fin.revPerm := by
    ext a b; simp [srcMat, jtMatrix]
  have hb : srcB (fun k => I (Fin.rev k)) = (srcB I) ∘ Fin.revPerm := by
    funext a; simp [srcB]
  rw [hM, Matrix.inv_submatrix_equiv, hb]
  simp only [Matrix.submatrix_mulVec_equiv]
  have h2 : ((srcB I ∘ ⇑Fin.revPerm) ∘ ⇑Fin.revPerm) = srcB I := by
    funext a; simp
  simp [h2]

/-- The coefficient of the forward coframe at a column is minus the solve at that column. -/
theorem srcR_coeff_col {n : ℕ} (I C : Fin n → ℤ) (hC : Function.Injective C)
    (hpos : ∀ j, 0 < C j) (j₀ : Fin n) :
    (srcR I C).coeff (C j₀).toNat = - srcU I C j₀ := by
  classical
  unfold srcR
  rw [Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Polynomial.coeff_one]
  have h0 : (C j₀).toNat ≠ 0 := by have := hpos j₀; omega
  rw [if_neg h0]
  have : ∀ j : Fin n, ((Polynomial.C (srcU I C j) * Polynomial.X ^ (C j).toNat).coeff
      (C j₀).toNat) = if j = j₀ then srcU I C j else 0 := by
    intro j
    rw [Polynomial.coeff_C_mul_X_pow]
    by_cases hj : j = j₀
    · subst hj; simp
    · rw [if_neg hj, if_neg]
      intro h
      have := hpos j; have := hpos j₀
      exact hj (hC (by omega))
  rw [Finset.sum_congr rfl fun j _ => this j]
  simp

open SkewCofactorIndependence SkewCoframeRigidity Bridge PeriodBand in
/-- The coefficient of the forward coframe at the head's initial column is
`-(-1)^k s_{K⋆B} / (κ_K s_B)`, for a parent whose trailing block (read in decreasing order) is the
context `K` and the head `B`, with every row of that block below every other column. -/
theorem forward_coeff_head {b k p : ℕ} (B : BetaDiagram (b + 1)) (K : BetaDiagram (k + 1))
    (hB : IsNorm B) (hK : IsNorm K)
    (hκK : (rawMatrix hh (fun i : Fin k => rowSeq K i) (fun i : Fin k => colSeq K (i + 1))).det ≠ 0)
    (I C : Fin (p + (k + (b + 1))) → ℤ) (hC : Function.Injective C) (hCpos : ∀ j, 0 < C j)
    (hκ : (jtMatrix I C).det ≠ 0)
    (hκ₂ : (jtMatrix (fun i : Fin (k + (b + 1)) => I (Fin.natAdd p i))
      fun i : Fin (k + (b + 1)) => C (Fin.natAdd p i)).det ≠ 0)
    (hz : ∀ (i : Fin (k + (b + 1))) (j : Fin p), I (Fin.natAdd p i) - C (Fin.castAdd _ j) < 0)
    (hI : (fun i : Fin (k + (b + 1)) => I (Fin.natAdd p i)) = fun i =>
      (Fin.append (fun i : Fin k => rowSeq K i) fun i : Fin (b + 1) => K.row 0 + rowSeq B i)
        (Fin.rev i))
    (hC' : (fun i : Fin (k + (b + 1)) => C (Fin.natAdd p i)) = fun i =>
      (Fin.append (fun i : Fin k => colSeq K (i + 1))
        fun j : Fin (b + 1) => K.row 0 + colSeq B j) (Fin.rev i))  :
    (srcR I C).coeff (C (Fin.natAdd p (Fin.rev (Fin.natAdd k (0 : Fin (b + 1)))))).toNat =
      -((-1) ^ k * iota (splice B K hB hK).schur /
        (iota (rawMatrix hh (fun i : Fin k => rowSeq K i)
          (fun i : Fin k => colSeq K (i + 1))).det * iota B.schur)) := by
  rw [srcR_coeff_col I C hC hCpos, srcU_trailing I C hκ hκ₂ hz, hI, hC', srcU_rev]
  rw [Fin.rev_rev]
  rw [← psi_solve_entry_board B K hB hK hκK]
  rfl

/-- The coefficients of the forward coframe below the leading columns are those of the trailing
block. -/
theorem srcR_trailing_coeff {p q : ℕ} (I C : Fin (p + q) → ℤ)
    (hκ : (jtMatrix I C).det ≠ 0)
    (hκ₂ : (jtMatrix (fun i : Fin q => I (Fin.natAdd p i)) fun i : Fin q => C (Fin.natAdd p i)).det
      ≠ 0)
    (hz : ∀ (i : Fin q) (j : Fin p), I (Fin.natAdd p i) - C (Fin.castAdd q j) < 0) (k : ℕ)
    (hlead : ∀ j : Fin p, k < (C (Fin.castAdd q j)).toNat) :
    (srcR I C).coeff k =
      (srcR (fun i : Fin q => I (Fin.natAdd p i)) fun i : Fin q => C (Fin.natAdd p i)).coeff k := by
  unfold srcR
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.finsetSum_coeff,
    Fin.sum_univ_add, Polynomial.coeff_C_mul_X_pow]
  have h1 : ∀ j : Fin p, (if k = (C (Fin.castAdd q j)).toNat then
      srcU I C (Fin.castAdd q j) else 0) = 0 := fun j => by
    rw [if_neg]; have := hlead j; omega
  have hA : (∑ x : Fin p, if k = (C (Fin.castAdd q x)).toNat then srcU I C (Fin.castAdd q x)
      else 0) = 0 := Finset.sum_eq_zero fun j _ => h1 j
  rw [hA, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [srcU_trailing I C hκ hκ₂ hz i]

/-- Reindexing both lists by an equivalence reindexes the solve. -/
theorem srcU_equiv {n n' : ℕ} (e : Fin n ≃ Fin n') (I C : Fin n' → ℤ) (i : Fin n) :
    srcU (fun k => I (e k)) (fun k => C (e k)) i = srcU I C (e i) := by
  unfold srcU
  have hM : srcMat (fun k => I (e k)) (fun k => C (e k)) = (srcMat I C).submatrix e e := by
    ext a b; simp [srcMat, jtMatrix]
  have hb : srcB (fun k => I (e k)) = (srcB I) ∘ e := by
    funext a; simp [srcB]
  rw [hM, Matrix.inv_submatrix_equiv, hb]
  have h2 : (srcB I ∘ ⇑e) ∘ ⇑e.symm = srcB I := by funext a; simp
  simp [Matrix.submatrix_mulVec_equiv, h2]

/-- Reindexing both lists by an equivalence does not change the forward coframe. -/
theorem srcR_equiv {n n' : ℕ} (e : Fin n ≃ Fin n') (I C : Fin n' → ℤ) :
    srcR (fun k => I (e k)) (fun k => C (e k)) = srcR I C := by
  unfold srcR
  congr 1
  simp only [srcU_equiv]
  exact Equiv.sum_comp e (fun j => Polynomial.C (srcU I C j) * Polynomial.X ^ (C j).toNat)

end HeadCoeff

end SkewRestorationBash
