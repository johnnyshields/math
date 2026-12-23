-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/FilterWindows/BlockSolve.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/FilterWindows/BlockSolve.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/FilterWindows/BlockSolve.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.FilterWindows.ReturnEquations

/-!
# Solvability of the transposed return systems

Formalizes `shields-2026-skew-ribbon-period.tex`, section "The complete scalar and its second
channel" (`sec:response`, `eq:cap-high`: the vectors `x_R = v_L(C_R)^t B_R^{-1}`,
`y_L = B_L^{-1} v_R(I_L)`).

A square block of the source matrix on the rows `P` and the columns `Q` with a trivial right
kernel (`block_det_ne_of_right`) or a trivial left kernel (`block_det_ne_of_left`) has nonzero
determinant, so the system with the block transposed (respectively untransposed) has a solution
for every right-hand side (`block_left_solve`, `block_right_solve`).  The return blocks `B_R`
(rows and columns `a ≤ · ≤ m`) and `B_L` (rows and columns `N - m ≤ · ≤ N - a`) of the actual
source are such blocks (`returnR_solve`, `returnL_solve`).

**Differs from the paper's route.**  The inverses `B_R^{-1}`, `B_L^{-1}` are not written: the
vectors `x_R`, `y_L` are existentially given by their defining linear systems.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open SkewGluing Matrix Finset

section Generic

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] (M : Matrix ι ι K)
  (P Q : ι → Prop) [DecidablePred P] [DecidablePred Q] (e : {i // P i} ≃ {j // Q j})

/-- A block with trivial right kernel has nonzero determinant. -/
theorem block_det_ne_of_right
    (hker : ∀ y : ι → K, (∀ i, P i → ∑ j ∈ univ.filter Q, M i j * y j = 0) → ∀ j, Q j → y j = 0) :
    (Matrix.of fun a b : {i // P i} => M a (e b)).det ≠ 0 := by
  intro hd
  obtain ⟨v, hv0, hv⟩ := (Matrix.exists_mulVec_eq_zero_iff).mpr hd
  apply hv0
  let y : ι → K := fun j => if h : Q j then v (e.symm ⟨j, h⟩) else 0
  have := hker y (fun i hi => by
    have hb := congrFun hv ⟨i, hi⟩
    simp only [mulVec, dotProduct, of_apply, Pi.zero_apply] at hb
    rw [← hb, sum_subtype (univ.filter Q) (p := Q) (fun x => by simp) (fun j => M i j * y j)]
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp [y, b.2])
  funext b
  have := this (e b) (e b).2
  simpa [y, (e b).2] using this

/-- A block with trivial left kernel has nonzero determinant. -/
theorem block_det_ne_of_left
    (hker : ∀ y : ι → K, (∀ j, Q j → ∑ i ∈ univ.filter P, M i j * y i = 0) → ∀ i, P i → y i = 0) :
    (Matrix.of fun a b : {i // P i} => M a (e b)).det ≠ 0 := by
  intro hd
  obtain ⟨v, hv0, hv⟩ := (Matrix.exists_vecMul_eq_zero_iff).mpr hd
  apply hv0
  let y : ι → K := fun i => if h : P i then v ⟨i, h⟩ else 0
  have := hker y (fun j hj => by
    have hb := congrFun hv (e.symm ⟨j, hj⟩)
    simp only [vecMul, dotProduct, of_apply, Pi.zero_apply, Equiv.apply_symm_apply] at hb
    rw [← hb, sum_subtype (univ.filter P) (p := P) (fun x => by simp) (fun i => M i j * y i)]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [y, a.2, mul_comm])
  funext b
  have := this b b.2
  simpa [y, b.2] using this

/-- If the block has nonzero determinant, `∑_{i ∈ P} M i j ξ_i = φ_j` is solvable on `Q`. -/
theorem block_left_solve
    (hdet : (Matrix.of fun a b : {i // P i} => M a (e b)).det ≠ 0) (φ : ι → K) :
    ∃ ξ : ι → K, ∀ j, Q j → ∑ i ∈ univ.filter P, M i j * ξ i = φ j := by
  set B : Matrix {i // P i} {i // P i} K := Matrix.of fun a b => M a (e b)
  have hu : IsUnit B.det := isUnit_iff_ne_zero.mpr hdet
  let w : {i // P i} → K := (fun a => φ (e a)) ᵥ* B⁻¹
  have hw : w ᵥ* B = fun a => φ (e a) := by
    simp only [w, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul B hu, Matrix.vecMul_one]
  refine ⟨fun i => if h : P i then w ⟨i, h⟩ else 0, fun j hj => ?_⟩
  have hb := congrFun hw (e.symm ⟨j, hj⟩)
  simp only [vecMul, dotProduct, B, of_apply, Equiv.apply_symm_apply] at hb
  rw [sum_subtype (univ.filter P) (p := P) (fun x => by simp) (fun i => M i j * _)]
  rw [← hb]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [a.2, mul_comm]

/-- If the block has nonzero determinant, `∑_{j ∈ Q} M i j η_j = ψ_i` is solvable on `P`. -/
theorem block_right_solve
    (hdet : (Matrix.of fun a b : {i // P i} => M a (e b)).det ≠ 0) (ψ : ι → K) :
    ∃ η : ι → K, ∀ i, P i → ∑ j ∈ univ.filter Q, M i j * η j = ψ i := by
  set B : Matrix {i // P i} {i // P i} K := Matrix.of fun a b => M a (e b)
  have hu : IsUnit B.det := isUnit_iff_ne_zero.mpr hdet
  let w : {i // P i} → K := B⁻¹ *ᵥ (fun a : {i // P i} => ψ a)
  have hw : B *ᵥ w = fun a : {i // P i} => ψ a := by
    simp only [w, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hu, Matrix.one_mulVec]
  refine ⟨fun j => if h : Q j then w (e.symm ⟨j, h⟩) else 0, fun i hi => ?_⟩
  have hb := congrFun hw ⟨i, hi⟩
  simp only [mulVec, dotProduct, B, of_apply] at hb
  rw [sum_subtype (univ.filter Q) (p := Q) (fun x => by simp) (fun j => M i j * _), ← hb,
    ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp [(e b).2]

end Generic

section Source

variable {n : ℕ} (I C : Fin n → ℤ) (N : ℤ)

theorem card_return_rows (f : Fin n → ℤ) (a m : ℤ) (ham : a ≤ m + 1)
 :
    Fintype.card {x // f x ≤ m ∧ ¬ f x < a} =
      Fintype.card {x // f x ≤ m} - Fintype.card {x // f x ≤ a - 1} := by
  have h1 : Fintype.card {x // f x ≤ m} =
      Fintype.card {x // f x ≤ m ∧ ¬ f x < a} + Fintype.card {x // f x ≤ a - 1} := by
    simp only [Fintype.card_subtype]
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext x; simp; omega
    · rw [Finset.disjoint_left]; intro x hx hx'; simp at hx hx'; omega
  omega

/-- **`x_R` exists**: the transposed right return system is solvable. -/
theorem returnR_solve (hκ : (jtMatrix I C).det ≠ 0) (a m : ℤ) (ham : a ≤ m + 1)
    (hcardR : Fintype.card {i // I i ≤ m} = Fintype.card {j // C j ≤ m})
    (hcardR' : Fintype.card {i // I i ≤ a - 1} = Fintype.card {j // C j ≤ a - 1})
    (φ : Fin n → LamK) :
    ∃ ξ : Fin n → LamK, ∀ j, (C j ≤ m ∧ ¬ C j < a) →
      ∑ i ∈ univ.filter (fun i => I i ≤ m ∧ ¬ I i < a), iota (hh (I i - C j)) * ξ i = φ j := by
  classical
  have hc : Fintype.card {i // I i ≤ m ∧ ¬ I i < a} = Fintype.card {j // C j ≤ m ∧ ¬ C j < a} := by
    rw [card_return_rows I a m ham,
      card_return_rows C a m ham, hcardR, hcardR']
  let e := Fintype.equivOfCardEq hc
  have hdet := block_det_ne_of_right (srcMat I C) (fun i => I i ≤ m ∧ ¬ I i < a)
    (fun j => C j ≤ m ∧ ¬ C j < a) e (by
      intro y hy
      have := hkerR_of_card I C hκ m hcardR (fun j => if C j ≤ m ∧ ¬ C j < a then y j else 0) ?_
      · intro j hj
        have := this j hj.1
        simpa [hj] using this
      · intro i hi
        by_cases hP : ¬ I i < a
        · refine Eq.trans ?_ (hy i ⟨hi, hP⟩)
          rw [Finset.sum_filter, Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : C j ≤ m ∧ ¬ C j < a
          · obtain ⟨h1, h2⟩ := hj
            simp [h1, h2]
          · by_cases hj' : C j ≤ m <;> simp [hj, hj']
        · refine Finset.sum_eq_zero fun j hj => ?_
          have := (Finset.mem_filter.mp hj).2
          by_cases hj : C j ≤ m ∧ ¬ C j < a
          · rw [srcMat_apply, hh_of_neg (by omega), map_zero]; ring
          · simp only [hj, ite_false, mul_zero])
  obtain ⟨ξ, hξ⟩ := block_left_solve (srcMat I C) _ _ e hdet φ
  exact ⟨ξ, fun j hj => by simpa only [srcMat_apply] using hξ j hj⟩

theorem card_return_cols (f : Fin n → ℤ) (a m : ℤ) (ham : a ≤ m + 1) :
    Fintype.card {x // N - m ≤ f x ∧ ¬ N - a < f x} =
      Fintype.card {x // N - m ≤ f x} - Fintype.card {x // N - (a - 1) ≤ f x} := by
  have e1 : Fintype.card {x // N - m ≤ f x ∧ ¬ N - a < f x} =
      Fintype.card {x // N - f x ≤ m ∧ ¬ N - f x < a} :=
    Fintype.card_congr (Equiv.subtypeEquivRight (fun x => by omega))
  have e2 : Fintype.card {x // N - m ≤ f x} = Fintype.card {x // N - f x ≤ m} :=
    Fintype.card_congr (Equiv.subtypeEquivRight (fun x => by omega))
  have e3 : Fintype.card {x // N - (a - 1) ≤ f x} = Fintype.card {x // N - f x ≤ a - 1} :=
    Fintype.card_congr (Equiv.subtypeEquivRight (fun x => by omega))
  rw [e1, e2, e3]
  exact card_return_rows (fun x => N - f x) a m ham

/-- **`y_L` exists**: the left return block system is solvable. -/
theorem returnL_solve (hκ : (jtMatrix I C).det ≠ 0) (a m : ℤ) (ham : a ≤ m + 1)
    (hcardL : Fintype.card {i // N - m ≤ I i} = Fintype.card {j // N - m ≤ C j})
    (hcardL' : Fintype.card {i // N - (a - 1) ≤ I i} = Fintype.card {j // N - (a - 1) ≤ C j})
    (ψ : Fin n → LamK) :
    ∃ η : Fin n → LamK, ∀ i, (N - m ≤ I i ∧ ¬ N - a < I i) →
      ∑ j ∈ univ.filter (fun j => N - m ≤ C j ∧ ¬ N - a < C j),
        iota (hh (I i - C j)) * η j = ψ i := by
  classical
  have hc : Fintype.card {i // N - m ≤ I i ∧ ¬ N - a < I i} =
      Fintype.card {j // N - m ≤ C j ∧ ¬ N - a < C j} := by
    rw [card_return_cols N I a m ham, card_return_cols N C a m ham, hcardL, hcardL']
  let e := Fintype.equivOfCardEq hc
  have hdet := block_det_ne_of_left (srcMat I C) (fun i => N - m ≤ I i ∧ ¬ N - a < I i)
    (fun j => N - m ≤ C j ∧ ¬ N - a < C j) e (by
      intro y hy
      have := hkerL_of_card I C N hκ m hcardL
        (fun i => if N - m ≤ I i ∧ ¬ N - a < I i then y i else 0) ?_
      · intro i hi
        have := this i hi.1
        simpa [hi] using this
      · intro j hj
        by_cases hQ : ¬ N - a < C j
        · refine Eq.trans ?_ (hy j ⟨hj, hQ⟩)
          rw [Finset.sum_filter, Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hi : N - m ≤ I i ∧ ¬ N - a < I i
          · obtain ⟨h1, h2⟩ := hi
            simp [h1, h2]
          · by_cases hi' : N - m ≤ I i <;> simp [hi, hi']
        · refine Finset.sum_eq_zero fun i hi => ?_
          have := (Finset.mem_filter.mp hi).2
          by_cases hi : N - m ≤ I i ∧ ¬ N - a < I i
          · simp only [hi, and_self, ite_true]
            rw [srcMat_apply, hh_of_neg (by omega), map_zero]; ring
          · simp only [hi, ite_false, mul_zero])
  obtain ⟨η, hη⟩ := block_right_solve (srcMat I C) _ _ e hdet ψ
  exact ⟨η, fun i hi => by simpa only [srcMat_apply] using hη i hi⟩

end Source

end SkewRibbonPeriod.Response
