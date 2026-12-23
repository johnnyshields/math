/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TailThreeAlg

/-!
# Coefficient bookkeeping for the shifted unit

Auxiliary identities: the coefficient at degree `s` of a product of two series agreeing below `s`
differs by the sum of the two coefficient differences; a unit on top of a forest does not change
its determinant; a unit at the bottom of a list gives, for the upper coframe, the bordered Schur
complement of the reflected tail.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewRibbonPeriod SkewRibbonPeriod.Response SkewGluing Polynomial

/-- The product of two series agreeing below `s` differs at `s` by the sum of the differences. -/
theorem coeff_mul_sub_of_truncEq {K : Type*} [Field K] {A A' B B' : K[X]} {s : ℕ} (hs : 1 ≤ s)
    (hA : TruncEq s A A') (hB : TruncEq s B B') (hA0 : A.coeff 0 = 1) (hB0 : B.coeff 0 = 1) :
    (A' * B').coeff s - (A * B).coeff s =
      (A'.coeff s - A.coeff s) + (B'.coeff s - B.coeff s) := by
  have hA0' : A'.coeff 0 = 1 := (hA 0 (by omega)).symm.trans hA0
  have hB0' : B'.coeff 0 = 1 := (hB 0 (by omega)).symm.trans hB0
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [Finset.sum_range_succ _ (t + 1), Finset.sum_range_succ _ (t + 1)]
  rw [Finset.sum_range_succ' _ t, Finset.sum_range_succ' _ t]
  have hmid : ∑ k ∈ Finset.range t, A'.coeff (k + 1) * B'.coeff (t + 1 - (k + 1)) =
      ∑ k ∈ Finset.range t, A.coeff (k + 1) * B.coeff (t + 1 - (k + 1)) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    rw [← hA (k + 1) (by omega), ← hB (t + 1 - (k + 1)) (by omega)]
  simp only [Nat.sub_zero, Nat.sub_self, hA0, hA0', hB0, hB0', one_mul, mul_one]
  rw [hmid]
  ring

/-- A unit on top of a forest does not change its determinant. -/
theorem det_cons_unit {n : ℕ} {I C : Fin n → ℤ} {x : ℤ} (hx : ∀ i, I i < x) :
    (jtMatrix (Fin.cons (α := fun _ => ℤ) x I) (Fin.cons (α := fun _ => ℤ) x C)).det =
      (jtMatrix I C).det := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  have hz : ∀ i : Fin n, (jtMatrix (Fin.cons (α := fun _ => ℤ) x I)
      (Fin.cons (α := fun _ => ℤ) x C)) i.succ 0 = 0 := by
    intro i
    simp only [jtMatrix, Matrix.of_apply, Fin.cons_succ, Fin.cons_zero]
    exact hh_of_neg (by have := hx i; omega)
  rw [Finset.sum_eq_zero (fun i _ => by rw [hz i]; simp), add_zero]
  simp only [jtMatrix, Matrix.of_apply, Fin.cons_zero, sub_self, hh_zero, Fin.val_zero, pow_zero,
    one_mul]
  congr 1


section Reflect

variable {m : ℕ} {It Ct : Fin m → ℤ} {N : ℤ}

/-- The reflected rows and columns of a list pair about `N`. -/
def reflRows (Ct : Fin m → ℤ) (N : ℤ) : Fin m → ℤ := fun i => N - Ct (Fin.rev i)

/-- The reflected columns of a list pair about `N`. -/
def reflCols (It : Fin m → ℤ) (N : ℤ) : Fin m → ℤ := fun i => N - It (Fin.rev i)

theorem reflRows_strictAnti (hC : StrictAnti Ct) : StrictAnti (reflRows Ct N) := by
  intro a b hab
  have := hC (Fin.rev_lt_rev.mpr hab)
  simp only [reflRows]
  omega

theorem reflCols_strictAnti (hI : StrictAnti It) : StrictAnti (reflCols It N) := by
  intro a b hab
  have := hI (Fin.rev_lt_rev.mpr hab)
  simp only [reflCols]
  omega

theorem refl_le (hle : ∀ i, Ct i ≤ It i) (i : Fin m) : reflCols It N i ≤ reflRows Ct N i := by
  have := hle (Fin.rev i)
  simp only [reflCols, reflRows]
  omega

theorem reflCols_pos (htop : ∀ i, It i < N) (j : Fin m) : 0 < reflCols It N j := by
  have := htop (Fin.rev j)
  simp only [reflCols]
  omega

/-- The determinant of the reflected pair is the determinant of the pair. -/
theorem det_refl : (jtMatrix (reflRows Ct N) (reflCols It N)).det = (jtMatrix It Ct).det := by
  have : jtMatrix (reflRows Ct N) (reflCols It N) =
      ((jtMatrix It Ct).transpose).submatrix Fin.revPerm Fin.revPerm := by
    ext i j
    simp only [jtMatrix, reflRows, reflCols, Matrix.of_apply, Matrix.transpose_apply,
      Matrix.submatrix_apply, Fin.revPerm_apply]
    congr 1
    ring
  rw [this, Matrix.det_submatrix_equiv_self, Matrix.det_transpose]

/-- The upper coframe of a list pair with a unit at the bottom, in terms of the bordered Schur
complement of the reflected rest. -/
theorem srcL_snoc_unit (hI : StrictAnti It) (hC : StrictAnti Ct) (hle : ∀ i, Ct i ≤ It i)
    (hpos : ∀ j, 0 < Ct j) (htop : ∀ i, It i < N) {x : ℤ} (hxI : ∀ i, x < It i)
    (hxC : ∀ i, x < Ct i) :
    srcL (Fin.snoc (α := fun _ => ℤ) It x) (Fin.snoc (α := fun _ => ℤ) Ct x) N =
      srcR (reflRows Ct N) (reflCols It N) -
        Polynomial.C (srcF (reflRows Ct N) (reflCols It N) (N - x)) * Polynomial.X ^ (N - x).toNat
    := by
  rw [srcL_eq_srcR_rev]
  have e1 : (fun i : Fin (m + 1) => N - (Fin.snoc (α := fun _ => ℤ) Ct x : Fin (m + 1) → ℤ)
      (Fin.rev i)) = Fin.cons (α := fun _ => ℤ) (N - x) (reflRows Ct N) := by
    funext i
    induction i using Fin.cases with
    | zero => simp
    | succ k => simp [reflRows, Fin.rev_succ]
  have e2 : (fun i : Fin (m + 1) => N - (Fin.snoc (α := fun _ => ℤ) It x : Fin (m + 1) → ℤ)
      (Fin.rev i)) = Fin.cons (α := fun _ => ℤ) (N - x) (reflCols It N) := by
    funext i
    induction i using Fin.cases with
    | zero => simp
    | succ k => simp [reflCols, Fin.rev_succ]
  rw [e1, e2]
  exact srcR_cons_unit (reflRows_strictAnti hC) (reflCols_strictAnti hI) (refl_le hle)
    (reflCols_pos htop) (x := N - x) (fun i => by
      have := hxC (Fin.rev i)
      simp only [reflRows]
      omega)

end Reflect


/-- The upper coframe has constant term one. -/
theorem srcL_coeff_zero_of_top {n : ℕ} {I C : Fin n → ℤ} {N : ℤ} (htop : ∀ i, I i < N) :
    (srcL I C N).coeff 0 = 1 := by
  unfold srcL
  rw [Polynomial.coeff_sub, Polynomial.coeff_one_zero, Polynomial.finsetSum_coeff,
    Finset.sum_eq_zero, sub_zero]
  intro j _
  have := htop j
  have hne : ¬ (0 = (N - I j).toNat) := by omega
  simp [Polynomial.coeff_X_pow, hne]

/-- The upper coframe has no term at a degree that is no row's distance from the top. -/
theorem srcL_coeff_eq_zero_of_no_row {n : ℕ} {I C : Fin n → ℤ} {N : ℤ} (htop : ∀ i, I i < N)
    {t : ℕ} (ht : 0 < t) (hno : ∀ i, N - I i ≠ (t : ℤ)) : (srcL I C N).coeff t = 0 := by
  unfold srcL
  rw [Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Polynomial.coeff_one, if_neg ht.ne',
    Finset.sum_eq_zero, sub_zero]
  intro j _
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  have hne : ¬ (t = (N - I j).toNat) := by
    intro h
    have := htop j
    have := hno j
    omega
  simp [hne]

end SkewRestorationBash
