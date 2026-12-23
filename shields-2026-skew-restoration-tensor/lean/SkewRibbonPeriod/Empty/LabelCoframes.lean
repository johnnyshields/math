-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Empty/LabelCoframes.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Empty/LabelCoframes.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Empty/LabelCoframes.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Empty.FourSum
import SkewRibbonPeriod.Contacts.Lagrange
import SkewRibbonPeriod.Contacts.Leading.Desc

/-!
# Contact vectors on label sets, and the Witt sum as a double sum

Supports `prop:empty-exit` in `shields-2026-skew-ribbon-period.tex` (`app:empty`), the case
`μ = 1`, and the contact vectors of `app:contacts`.

* `exists_right_contact`, `exists_left_contact`: a row set and a column set with contacts `r`, `t`
  and an invertible sorted board after deleting `r` and `t` carry a right row-`r` contact vector
  normalized at `t` and a left column-`t` contact vector normalized at `r`.
* `coframeR`, `coframeL`: the endpoint coframes of the lists `I`, `C` (top row `N`, last column `0`)
  as label functions, `R(0) = 1`, `R(C_j) = -u_j`, `L(N) = 1`, `L(I_i) = -v_i`; they solve every row
  equation at `I` and every column equation at `C` (`coframeR_row`, `coframeL_col`).
* `fourSum_eq_double`: the Witt sum is `∑_{x,y} L(x) R(y) (x - y - N) h_{x-y-s}` over the full label
  sets `{N} ∪ I` and `{0} ∪ C`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open Finset Contacts Response
open scoped Matrix

theorem image_desc (S : Finset ℤ) {n : ℕ} (h : S.card = n) : univ.image (desc S h) = S := by
  ext s
  simp only [mem_image, mem_univ, true_and]
  exact (mem_iff_desc h s).symm

theorem sum_desc {M : Type*} [AddCommMonoid M] (S : Finset ℤ) {n : ℕ} (h : S.card = n)
    (F : ℤ → M) : ∑ y ∈ S, F y = ∑ j, F (desc S h j) := by
  conv_lhs => rw [← image_desc S h]
  rw [sum_image (fun a _ b _ hab => desc_injective h hab)]

variable {K : Type*} [Field K]

/-- **A right row-`r` contact vector**, normalized by `R(t) = 1`. -/
theorem exists_right_contact (h : ℤ → K) {rows cols : Finset ℤ} {r t : ℤ} (ht : t ∈ cols) (hc : (cols.erase t).card = (rows.erase r).card)
    (hdet : (Matrix.of fun i j =>
      h (desc (rows.erase r) rfl i - desc (cols.erase t) hc j)).det ≠ 0) :
    ∃ R : ℤ → K, R t = 1 ∧ (∀ j, j ∉ cols → R j = 0) ∧
      ∀ i ∈ rows, i ≠ r → rightImage h cols R i = 0 := by
  classical
  obtain ⟨M, hM⟩ : ∃ M : Matrix _ _ K, M = Matrix.of fun i j =>
      h (desc (rows.erase r) rfl i - desc (cols.erase t) hc j) := ⟨_, rfl⟩
  rw [← hM] at hdet
  obtain ⟨sol, hsol⟩ : ∃ sol : Fin (rows.erase r).card → K,
      sol = -(M⁻¹ *ᵥ fun i => h (desc (rows.erase r) rfl i - t)) := ⟨_, rfl⟩
  have hU : IsUnit M.det := hdet.isUnit
  have hms : M *ᵥ sol = -(fun i => h (desc (rows.erase r) rfl i - t)) := by
    rw [hsol, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hU,
      Matrix.one_mulVec]
  let R : ℤ → K := fun y =>
    if y = t then 1 else if hy : ∃ j, desc (cols.erase t) hc j = y then sol hy.choose else 0
  have hRv : ∀ j, R (desc (cols.erase t) hc j) = sol j := by
    intro j
    have hne : desc (cols.erase t) hc j ≠ t := (mem_erase.mp (desc_mem hc j)).1
    have hex : ∃ j', desc (cols.erase t) hc j' = desc (cols.erase t) hc j := ⟨j, rfl⟩
    simp only [R, if_neg hne, dif_pos hex]
    congr 1
    exact desc_injective hc hex.choose_spec
  refine ⟨R, by simp [R], ?_, ?_⟩
  · intro j hj
    have h1 : j ≠ t := fun e => hj (e ▸ ht)
    have h2 : ¬ ∃ k, desc (cols.erase t) hc k = j := fun ⟨k, hk⟩ =>
      hj (hk ▸ mem_of_mem_erase (desc_mem hc k))
    simp [R, h1, h2]
  · intro i hi hir
    have hie : i ∈ rows.erase r := mem_erase.mpr ⟨hir, hi⟩
    obtain ⟨k, rfl⟩ := exists_desc_eq (rfl : (rows.erase r).card = _) hie
    unfold rightImage
    rw [← Finset.add_sum_erase _ _ ht, sum_desc _ hc]
    simp only [hRv]
    have hRt : R t = 1 := by simp [R]
    rw [hRt]
    have := congrFun hms k
    simp only [Matrix.mulVec, dotProduct, hM, Matrix.of_apply, Pi.neg_apply] at this
    linear_combination this

/-- **A left column-`t` contact vector**, normalized by `L(r) = 1`. -/
theorem exists_left_contact (h : ℤ → K) {rows cols : Finset ℤ} {r t : ℤ} (hr : r ∈ rows) (hc : (cols.erase t).card = (rows.erase r).card)
    (hdet : (Matrix.of fun i j =>
      h (desc (rows.erase r) rfl i - desc (cols.erase t) hc j)).det ≠ 0) :
    ∃ L : ℤ → K, L r = 1 ∧ (∀ i, i ∉ rows → L i = 0) ∧
      ∀ j ∈ cols, j ≠ t → leftImage h rows L j = 0 := by
  classical
  obtain ⟨M, hM⟩ : ∃ M : Matrix _ _ K, M = Matrix.of fun i j =>
      h (desc (rows.erase r) rfl i - desc (cols.erase t) hc j) := ⟨_, rfl⟩
  rw [← hM] at hdet
  obtain ⟨sol, hsol⟩ : ∃ sol : Fin (rows.erase r).card → K,
      sol = -((fun j => h (r - desc (cols.erase t) hc j)) ᵥ* M⁻¹) := ⟨_, rfl⟩
  have hU : IsUnit M.det := hdet.isUnit
  have hms : sol ᵥ* M = -(fun j => h (r - desc (cols.erase t) hc j)) := by
    rw [hsol, Matrix.neg_vecMul, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hU,
      Matrix.vecMul_one]
  let L : ℤ → K := fun x =>
    if x = r then 1 else if hx : ∃ i, desc (rows.erase r) rfl i = x then sol hx.choose else 0
  have hLu : ∀ i, L (desc (rows.erase r) rfl i) = sol i := by
    intro i
    have hne : desc (rows.erase r) rfl i ≠ r := (mem_erase.mp (desc_mem rfl i)).1
    have hex : ∃ i', desc (rows.erase r) rfl i' = desc (rows.erase r) rfl i := ⟨i, rfl⟩
    simp only [L, if_neg hne, dif_pos hex]
    congr 1
    exact desc_injective rfl hex.choose_spec
  refine ⟨L, by simp [L], ?_, ?_⟩
  · intro i hi
    have h1 : i ≠ r := fun e => hi (e ▸ hr)
    have h2 : ¬ ∃ k, desc (rows.erase r) rfl k = i := fun ⟨k, hk⟩ =>
      hi (hk ▸ mem_of_mem_erase (desc_mem rfl k))
    simp [L, h1, h2]
  · intro j hj hjt
    have hje : j ∈ cols.erase t := mem_erase.mpr ⟨hjt, hj⟩
    obtain ⟨k, rfl⟩ := exists_desc_eq hc hje
    unfold leftImage
    rw [← Finset.add_sum_erase _ _ hr, sum_desc _ rfl]
    simp only [hLu]
    have hLr : L r = 1 := by simp [L]
    rw [hLr]
    have := congrFun hms k
    simp only [Matrix.vecMul, dotProduct, hM, Matrix.of_apply, Pi.neg_apply] at this
    linear_combination this

section Coframes

variable {n : ℕ} (I C : Fin n → ℤ) (N : ℤ) (hL : ℤ → K)

/-- The right endpoint coframe of the lists `I`, `C` as a label function. -/
noncomputable def coframeR : ℤ → K := by
  classical
  exact fun y => if y = 0 then 1 else if hy : ∃ j, C j = y then -lU I C hL hy.choose else 0

/-- The left endpoint coframe of the lists `I`, `C` (top row `N`) as a label function. -/
noncomputable def coframeL : ℤ → K := by
  classical
  exact fun x => if x = N then 1 else if hx : ∃ i, I i = x then -lV I C N hL hx.choose else 0

variable {I C N}

theorem coframeR_zero : coframeR I C hL 0 = 1 := by simp [coframeR]

theorem coframeR_C (hC : Function.Injective C) (hC0 : ∀ j, C j ≠ 0) (j : Fin n) :
    coframeR I C hL (C j) = -lU I C hL j := by
  classical
  have hex : ∃ j', C j' = C j := ⟨j, rfl⟩
  simp only [coframeR, if_neg (hC0 j), dif_pos hex]
  rw [hC hex.choose_spec]

theorem coframeR_supp {y : ℤ} (hy : y ∉ insert 0 (univ.image C)) : coframeR I C hL y = 0 := by
  classical
  have h1 : y ≠ 0 := fun e => hy (e ▸ mem_insert_self _ _)
  have h2 : ¬ ∃ j, C j = y := fun ⟨j, hj⟩ =>
    hy (mem_insert_of_mem (mem_image.mpr ⟨j, mem_univ _, hj⟩))
  simp [coframeR, h1, h2]

theorem coframeL_N : coframeL I C N hL N = 1 := by simp [coframeL]

theorem coframeL_I (hI : Function.Injective I) (hIN : ∀ i, I i ≠ N) (i : Fin n) :
    coframeL I C N hL (I i) = -lV I C N hL i := by
  classical
  have hex : ∃ i', I i' = I i := ⟨i, rfl⟩
  simp only [coframeL, if_neg (hIN i), dif_pos hex]
  rw [hI hex.choose_spec]

theorem coframeL_supp {x : ℤ} (hx : x ∉ insert N (univ.image I)) : coframeL I C N hL x = 0 := by
  classical
  have h1 : x ≠ N := fun e => hx (e ▸ mem_insert_self _ _)
  have h2 : ¬ ∃ i, I i = x := fun ⟨i, hi⟩ =>
    hx (mem_insert_of_mem (mem_image.mpr ⟨i, mem_univ _, hi⟩))
  simp [coframeL, h1, h2]

theorem sum_cols (hC : Function.Injective C) (hC0 : ∀ j, C j ≠ 0) (F : ℤ → K → K) :
    ∑ y ∈ insert 0 (univ.image C), F y (coframeR I C hL y) =
      F 0 1 + ∑ j, F (C j) (-lU I C hL j) := by
  have h0 : (0 : ℤ) ∉ univ.image C := by
    simp only [mem_image, mem_univ, true_and, not_exists]; exact hC0
  rw [sum_insert h0, sum_image (fun a _ b _ e => hC e), coframeR_zero]
  simp only [coframeR_C hL hC hC0]

theorem sum_rows (hI : Function.Injective I) (hIN : ∀ i, I i ≠ N) (F : ℤ → K → K) :
    ∑ x ∈ insert N (univ.image I), F x (coframeL I C N hL x) =
      F N 1 + ∑ i, F (I i) (-lV I C N hL i) := by
  have h0 : N ∉ univ.image I := by
    simp only [mem_image, mem_univ, true_and, not_exists]; exact hIN
  rw [sum_insert h0, sum_image (fun a _ b _ e => hI e), coframeL_N]
  simp only [coframeL_I hL hI hIN]

/-- **Row equations of the right coframe.** -/
theorem coframeR_row (hC : Function.Injective C) (hC0 : ∀ j, C j ≠ 0)
    (hdet : (lMat I C hL).det ≠ 0) (k : Fin n) :
    rightImage hL (insert 0 (univ.image C)) (coframeR I C hL) (I k) = 0 := by
  unfold rightImage
  rw [sum_cols hL hC hC0 (fun y c => hL (I k - y) * c)]
  have hU : IsUnit (lMat I C hL).det := hdet.isUnit
  have hms : lMat I C hL *ᵥ lU I C hL = fun i => hL (I i) := by
    rw [lU, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hU, Matrix.one_mulVec]
  have := congrFun hms k
  simp only [Matrix.mulVec, dotProduct, lMat, Matrix.of_apply] at this
  simp only [sub_zero, mul_one, mul_neg, Finset.sum_neg_distrib]
  rw [this]; ring

/-- **Column equations of the left coframe.** -/
theorem coframeL_col (hI : Function.Injective I) (hIN : ∀ i, I i ≠ N)
    (hdet : (lMat I C hL).det ≠ 0) (k : Fin n) :
    leftImage hL (insert N (univ.image I)) (coframeL I C N hL) (C k) = 0 := by
  unfold leftImage
  rw [sum_rows hL hI hIN (fun x c => c * hL (x - C k))]
  have hU : IsUnit (lMat I C hL).det := hdet.isUnit
  have hms : lV I C N hL ᵥ* lMat I C hL = fun j => hL (N - C j) := by
    rw [lV, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hU, Matrix.vecMul_one]
  have := congrFun hms k
  simp only [Matrix.vecMul, dotProduct, lMat, Matrix.of_apply] at this
  simp only [one_mul, neg_mul, Finset.sum_neg_distrib]
  rw [this]; ring

variable (s : ℕ)

/-- **The Witt sum as a double sum** over the full label sets. -/
theorem fourSum_eq_double (hI : Function.Injective I) (hIN : ∀ i, I i ≠ N)
    (hC : Function.Injective C) (hC0 : ∀ j, C j ≠ 0) :
    fourSum I C N s hL = ∑ x ∈ insert N (univ.image I), ∑ y ∈ insert 0 (univ.image C),
      coframeL I C N hL x * coframeR I C hL y * lPsi N s hL (x - y) := by
  rw [sum_rows hL hI hIN (fun x c => ∑ y ∈ insert 0 (univ.image C),
    c * coframeR I C hL y * lPsi N s hL (x - y))]
  rw [sum_cols hL hC hC0 (fun y c => 1 * c * lPsi N s hL (N - y))]
  rw [Finset.sum_congr rfl fun i _ =>
    sum_cols hL hC hC0 (fun y c => -lV I C N hL i * c * lPsi N s hL (I i - y))]
  unfold fourSum
  simp only [sub_zero, Finset.sum_add_distrib]
  have e1 : ∑ i, -lV I C N hL i * 1 * lPsi N s hL (I i) =
      -∑ i, lV I C N hL i * lPsi N s hL (I i) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∑ j, 1 * -lU I C hL j * lPsi N s hL (N - C j) =
      -∑ j, lPsi N s hL (N - C j) * lU I C hL j := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
  have e3 : ∑ i, ∑ j, -lV I C N hL i * -lU I C hL j * lPsi N s hL (I i - C j) =
      ∑ i, ∑ j, lV I C N hL i * lPsi N s hL (I i - C j) * lU I C hL j :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e1, e2, e3]
  ring

end Coframes

end SkewRibbonPeriod
