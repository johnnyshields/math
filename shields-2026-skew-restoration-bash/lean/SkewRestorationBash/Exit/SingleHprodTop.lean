/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SingleHprodRaws
import SkewRestorationBash.Exit.SingleLocalCentral
import SkewRestorationBash.Exit.SingleSpliceGradient

/-!
# The top derivative of a splice in decreasing order

In decreasing order the proper matrix of a splice has the shifted rows of the leading factor first,
and its lower-left block vanishes.  Its determinant is therefore the product of the two proper
determinants, and the shift cancels in every entry of a block.
-/

namespace SkewRestorationBash

namespace Hprod

open SkewGluing SkewRibbonPeriod.Response MvPolynomial Matrix PeriodBand

/-- The determinant of a splice's proper matrix, in decreasing order. -/
theorem det_jt_splice {p q : ℕ} (I₁ C₁ : Fin p → ℤ) (I₂ C₂ : Fin q → ℤ) (N : ℤ)
    (hz : ∀ i j, I₂ i - (N + C₁ j) < 0) :
    (jtMatrix (Fin.append (fun i => N + I₁ i) I₂) (Fin.append (fun j => N + C₁ j) C₂)).det =
      (jtMatrix I₁ C₁).det * (jtMatrix I₂ C₂).det := by
  let h' : ℤ → Lambda := fun z => hh (-z)
  have hT : ∀ {n : ℕ} (I C : Fin n → ℤ), jtMatrix I C = (rawMatrix h' C I).transpose :=
    fun {n} I C => by
    ext i j; simp [jtMatrix, rawMatrix, h', neg_sub]
  rw [hT, hT I₁ C₁, hT I₂ C₂, Matrix.det_transpose, Matrix.det_transpose, Matrix.det_transpose,
    det_rawMatrix_append h' (fun j => N + C₁ j) (fun i => N + I₁ i) C₂ I₂
      (fun i j => by simp only [h']; exact hh_of_neg (by have := hz j i; omega))]
  congr 2 <;> (ext i j; simp [rawMatrix, h'])

theorem gradK_iota (m : ℕ+) (a : Lambda) : gradK m (iota a) = iota (pderiv m a) := by
  unfold gradK
  exact fracDer_algebraMap _ _

/-- The derivative of a whole at a raw `h_m` in which its top derivative is constant is the top
derivative times the gradient of the monic whole. -/
theorem pderiv_schur_eq {r : ℕ} (P : Profile r) (N : ℕ+) (hN : ((N : ℕ) : ℤ) = P.xi 0) (m : ℕ+)
    (hT : pderiv m (pderiv N P.schur) = 0) :
    iota (pderiv m P.schur) = iota (pderiv N P.schur) * gradK m (profileMonicWhole P) := by
  have hne := profile_top_derivative_ne_zero P N hN
  have hmon := profile_monic_whole_eq_div P N hN
  have h1 : iota P.schur = profileMonicWhole P * iota (pderiv N P.schur) := by
    rw [hmon]; field_simp
  have h2 := congrArg (gradK m) h1
  simp only [gradK_iota, Derivation.leibniz, hT, smul_eq_mul, map_zero, mul_zero,
    add_zero] at h2
  rw [h2]; ring

open SkewCofactorIndependence SkewCoframeRigidity in
/-- The top derivative of a splice is `(-1)^(b+q)` times the product of the proper determinants of
its two factors. -/
theorem top_derivative_splice {b q : ℕ} (B : BetaDiagram (b + 1)) (Q : BetaDiagram (q + 1))
    (hB : IsNorm B) (hQ : IsNorm Q)
    (PQ : Profile q) (PB : Profile b) (P : Profile (b + q))
    (hxQ : PQ.xi = Q.row) (hzQ : PQ.zeta = Q.col) (hxB : PB.xi = B.row) (hzB : PB.zeta = B.col)
    (hxU : P.xi = (splice B Q hB hQ).row) (hzU : P.zeta = (splice B Q hB hQ).col)
    (N : ℕ+) (hN : ((N : ℕ) : ℤ) = P.xi 0) :
    pderiv N P.schur = (-1 : Lambda) ^ (b + q) *
      ((jtMatrix (wholeProperRowFlags PB) (wholeProperColFlags PB)).det *
        (jtMatrix (wholeProperRowFlags PQ) (wholeProperColFlags PQ)).det) := by
  have htop : pderiv N P.schur = (-1 : Lambda) ^ (b + q) *
      (jtMatrix (wholeProperRowFlags P) (wholeProperColFlags P)).det :=
    SkewRibbonPeriod.pderiv_schur_top P N (by rw [P.zeta_last, sub_zero, hN])
  rw [htop]
  have hrQ : ∀ i : Fin q, Q.row i.succ < Q.row 0 := fun i => Q.row_strictAnti (Fin.succ_pos i)
  have hcB : ∀ j : Fin b, 0 < B.col j.castSucc := col_pos_of_norm B hB
  rw [profile_proper_rows _ P hxU, profile_proper_cols _ P hzU, splice_proper_rows,
    splice_proper_cols, profile_proper_rows Q PQ hxQ, profile_proper_cols Q PQ hzQ,
    profile_proper_rows B PB hxB, profile_proper_cols B PB hzB]
  rw [det_jt_splice (fun i : Fin b => B.row i.succ) (fun j : Fin b => B.col j.castSucc)
    (fun i : Fin q => Q.row i.succ) (fun j : Fin q => Q.col j.castSucc) (Q.row 0)
    (fun i j => by have := hrQ i; have := hcB j; omega)]

open SkewCofactorIndependence SkewCoframeRigidity in
/-- The top derivative of a splice does not involve any raw `h_m` with `m` at least the spans of
both factors. -/
theorem top_derivative_splice_pderiv_zero {b q : ℕ} (B : BetaDiagram (b + 1))
    (Q : BetaDiagram (q + 1)) (hB : IsNorm B) (hQ : IsNorm Q)
    (PQ : Profile q) (PB : Profile b) (P : Profile (b + q))
    (hxQ : PQ.xi = Q.row) (hzQ : PQ.zeta = Q.col) (hxB : PB.xi = B.row) (hzB : PB.zeta = B.col)
    (hxU : P.xi = (splice B Q hB hQ).row) (hzU : P.zeta = (splice B Q hB hQ).col)
    (N : ℕ+) (hN : ((N : ℕ) : ℤ) = P.xi 0) (m : ℕ+) (hmQ : Q.row 0 ≤ (m : ℕ))
    (hmB : B.row 0 ≤ (m : ℕ)) :
    pderiv m (pderiv N P.schur) = 0 := by
  rw [top_derivative_splice B Q hB hQ PQ PB P hxQ hzQ hxB hzB hxU hzU N hN]
  rw [profile_proper_rows Q PQ hxQ, profile_proper_cols Q PQ hzQ, profile_proper_rows B PB hxB,
    profile_proper_cols B PB hzB]
  apply pderiv_eq_zero_of_notMem_vars
  intro hm
  have hmS : (m : ℕ+) ∉ rawsBelow (m : ℕ) := notMem_rawsBelow m (m : ℕ) le_rfl
  have hrQ : ∀ i : Fin q, Q.row i.succ < Q.row 0 := fun i => Q.row_strictAnti (Fin.succ_pos i)
  have hrB : ∀ i : Fin b, B.row i.succ < B.row 0 := fun i => B.row_strictAnti (Fin.succ_pos i)
  have hcB : ∀ j : Fin b, 0 < B.col j.castSucc := col_pos_of_norm B hB
  have hcQ : ∀ j : Fin q, 0 < Q.col j.castSucc := col_pos_of_norm Q hQ
  have hdB : (jtMatrix (fun i : Fin b => B.row i.succ) (fun j : Fin b => B.col j.castSucc)).det.vars
      ⊆ rawsBelow (m : ℕ) :=
    Gamma.vars_det_subset _ _ (fun a c => hh_vars_rawsBelow _ _ (by
      have := hrB a; have := hcB c; beta_reduce; omega))
  have hdQ : (jtMatrix (fun i : Fin q => Q.row i.succ) (fun j : Fin q => Q.col j.castSucc)).det.vars
      ⊆ rawsBelow (m : ℕ) :=
    Gamma.vars_det_subset _ _ (fun a c => hh_vars_rawsBelow _ _ (by
      have := hrQ a; have := hcQ c; beta_reduce; omega))
  have hsign : ((-1 : Lambda) ^ (b + q)).vars = ∅ := by
    rcases neg_one_pow_eq_or Lambda (b + q) with h | h <;> simp [h]
  rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm) with h | h
  · rw [hsign] at h; simp at h
  · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h) with h | h
    · exact hmS (hdB h)
    · exact hmS (hdQ h)

end Hprod




end SkewRestorationBash
