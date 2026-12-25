/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.TwoWords.Translated
import SkewExistenceAyb.CenterWitness.Inputs

/-!
# The lists `eq:shorter-lists` of an actual diagram

The skew diagram with rows of lengths `4, 6, 6, 3` and overlaps of two columns, compared with its
turn, satisfies `Placements.ShorterLists` with `H = 0`, `c = 1`, `b = d = 5`, `N = 16` and a
nonzero leading list, and `shifted_upper` applies to it at a test with nonzero multipliers.  All
individual entries of reach at least two vanish on this diagram.
-/

namespace SkewExistenceAyb.TwoWords

open SkewExistenceAyb SkewExistenceAyb.Placements SkewExistenceAyb.Columns SkewGluing
  SkewRestorationClock SkewRestorationClock.Words Finset Matrix
open PowerSeries (coeff)

/-- Rows of lengths `4, 6, 6, 3`, from the content `0` upwards. -/
def stair : Diagram :=
  {(0, 0), (0, 1), (0, 2), (0, 3), (-1, 2), (-1, 3), (-1, 4), (-1, 5), (-1, 6), (-1, 7),
    (-2, 6), (-2, 7), (-2, 8), (-2, 9), (-2, 10), (-2, 11), (-3, 10), (-3, 11), (-3, 12)}

theorem stair_skew : IsSkew stair := by unfold stair; decide

theorem stair_connected : IsConnectedSkew stair := by
  refine ⟨stair_skew, ⟨(0, 0), by unfold stair; decide⟩, ?_⟩
  let R : ℤ × ℤ → ℤ × ℤ → Prop := fun a b => a ∈ stair ∧ b ∈ stair ∧ CellAdj a b
  have sym : Std.Symm R := ⟨fun a b h => ⟨h.2.1, h.1, by
    have := h.2.2
    unfold CellAdj at this ⊢
    rwa [abs_sub_comm a.1, abs_sub_comm a.2] at this⟩⟩
  have step : ∀ a b, Relation.ReflTransGen R (0, 0) a → R a b →
      Relation.ReflTransGen R (0, 0) b := fun a b h r => h.tail r
  have all : ∀ z ∈ stair, Relation.ReflTransGen R (0, 0) z := by
    have mk : ∀ a b : ℤ × ℤ, Relation.ReflTransGen R (0, 0) a →
        (a ∈ stair ∧ b ∈ stair ∧ CellAdj a b) → Relation.ReflTransGen R (0, 0) b := step
    have c00 : Relation.ReflTransGen R (0, 0) (0, 0) := .refl
    have c01 := mk _ (0, 1) c00 (by unfold stair; decide)
    have c02 := mk _ (0, 2) c01 (by unfold stair; decide)
    have c03 := mk _ (0, 3) c02 (by unfold stair; decide)
    have d2 := mk _ (-1, 2) c02 (by unfold stair; decide)
    have d3 := mk _ (-1, 3) d2 (by unfold stair; decide)
    have d4 := mk _ (-1, 4) d3 (by unfold stair; decide)
    have d5 := mk _ (-1, 5) d4 (by unfold stair; decide)
    have d6 := mk _ (-1, 6) d5 (by unfold stair; decide)
    have d7 := mk _ (-1, 7) d6 (by unfold stair; decide)
    have e6 := mk _ (-2, 6) d6 (by unfold stair; decide)
    have e7 := mk _ (-2, 7) e6 (by unfold stair; decide)
    have e8 := mk _ (-2, 8) e7 (by unfold stair; decide)
    have e9 := mk _ (-2, 9) e8 (by unfold stair; decide)
    have e10 := mk _ (-2, 10) e9 (by unfold stair; decide)
    have e11 := mk _ (-2, 11) e10 (by unfold stair; decide)
    have f10 := mk _ (-3, 10) e10 (by unfold stair; decide)
    have f11 := mk _ (-3, 11) f10 (by unfold stair; decide)
    have f12 := mk _ (-3, 12) f11 (by unfold stair; decide)
    intro z hz
    simp only [stair, mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  intro x hx y hy
  have := sym
  exact (Std.Symm.symm (r := Relation.ReflTransGen R) _ _ (all x hx)).trans (all y hy)

theorem stair_span : span stair = 16 := by unfold stair; decide

theorem stair_boundaryY : boundaryY stair = {0, 3, 8, 13} := by unfold stair; decide

theorem stair_boundaryX : boundaryX stair = {4, 9, 14, 16} := by unfold stair; decide

theorem turn_boundaryY : boundaryY (rotate stair) = {0, 2, 7, 12} := by unfold stair; decide

theorem turn_boundaryX : boundaryX (rotate stair) = {3, 8, 13, 16} := by unfold stair; decide

/-! ## The kernel of a diagram with three separate seats

`r = 3` is the diagram, `r = 2` its turn. -/

section Kernel

variable {A : Diagram} (hA : IsConnectedSkew A) (hN : span A = 16) {r : ℕ}

/-- The ratio `h_{r+1} / h_1`. -/
noncomputable def kap (r : ℕ) : HField := hK (r + 1) / hK 1

/-- The coefficients of `1 / U` up to degree `4`. -/
noncomputable def inc (r n : ℕ) : HField := if r ∣ n then kap r ^ (n / r) else 0

include hN in
theorem uA_low (_hr : r = 2 ∨ r = 3) (hY : boundaryY A = {0, r, r + 5, r + 10})
    (hX : boundaryX A = {r + 1, r + 6, r + 11, 16}) {n : ℕ} (hn : n ≤ 4) :
    uA hA n = if n = 0 then 1 else if n = r then -kap r else 0 := by
  have I := isInput_uA hA
  have off : ∀ k ≤ 4, k ≠ 0 → k ≠ r → uA hA k = 0 := fun k hk h0 hkr =>
    I.support k (by
      rw [hY]
      simp only [mem_insert, mem_singleton, not_or]
      omega)
  split_ifs with h0 hnr
  · rw [h0, I.head]
  · have t := I.test (r + 1) (by rw [hX]; simp) (by rw [hN]; omega)
    unfold heat at t
    have low : ∀ j < r + 2, j ≠ 0 → j ≠ r → uA hA j = 0 := fun j hj h0 hjr => by
      refine I.support j ?_
      rw [hY]
      simp only [mem_insert, mem_singleton, not_or]
      omega
    rw [← Finset.sum_subset (s₁ := {0, r}) (by
          intro j hj
          simp only [mem_insert, mem_singleton] at hj
          rw [mem_range]
          omega) (fun j hj hj' => by
          simp only [mem_insert, mem_singleton, not_or] at hj'
          rw [mem_range] at hj
          rw [low j hj hj'.1 hj'.2, mul_zero]),
      sum_pair (by omega), I.head, mul_one, Nat.sub_zero,
      show r + 1 - r = 1 by omega] at t
    have one : (hK 1 : HField) ≠ 0 := CenterWitness.hK_one_ne
    rw [hnr, kap]
    field_simp
    linear_combination t
  · exact off n hn h0 hnr

include hN in
theorem inv_low (hr : r = 2 ∨ r = 3) (hY : boundaryY A = {0, r, r + 5, r + 10})
    (hX : boundaryX A = {r + 1, r + 6, r + 11, 16}) {n : ℕ} (hn : n ≤ 4) :
    coeff n (uS hA)⁻¹ = inc r n := by
  have c : ∀ k ≤ 4, coeff k (uS hA) = if k = 0 then 1 else if k = r then -kap r else 0 :=
    fun k hk => by rw [uS, PowerSeries.coeff_mk]; exact uA_low hA hN hr hY hX hk
  have prod := PowerSeries.mul_inv_cancel _ (constantCoeff_uS hA)
  have hrec : ∀ m ≤ 4, coeff m (uS hA)⁻¹
      = (if m = 0 then 1 else 0) + if r ≤ m then kap r * coeff (m - r) (uS hA)⁻¹ else 0 := by
    intro m hm
    have e := congrArg (coeff m) prod
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      PowerSeries.coeff_one] at e
    dsimp only [Nat.succ_eq_add_one] at e
    have split : ∑ k ∈ range (m + 1), coeff k (uS hA) * coeff (m - k) (uS hA)⁻¹
        = coeff m (uS hA)⁻¹ - if r ≤ m then kap r * coeff (m - r) (uS hA)⁻¹ else 0 := by
      have term : ∀ k ∈ range (m + 1), coeff k (uS hA) * coeff (m - k) (uS hA)⁻¹
          = (if k = 0 then coeff m (uS hA)⁻¹ else 0)
            - if k = r then kap r * coeff (m - r) (uS hA)⁻¹ else 0 := by
        intro k hk
        rw [mem_range] at hk
        rw [c k (by omega)]
        by_cases h0 : k = 0
        · rw [ite_eq_left h0, ite_eq_left h0, ite_eq_right (by omega), h0, Nat.sub_zero,
            one_mul, sub_zero]
        by_cases h1 : k = r
        · rw [ite_eq_right h0, ite_eq_left h1, ite_eq_right h0, ite_eq_left h1,
            h1, zero_sub, neg_mul]
        · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h0, ite_eq_right h1,
            zero_mul, sub_zero]
      rw [sum_congr rfl term, sum_sub_distrib, sum_ite_eq' (range (m + 1)) 0,
        sum_ite_eq' (range (m + 1)) r]
      simp only [mem_range, ite_true, Nat.lt_succ_iff, Nat.zero_le]
    rw [split] at e
    exact sub_eq_iff_eq_add.1 e
  have h0 := hrec 0 (by omega)
  have h1 := hrec 1 (by omega)
  have h2 := hrec 2 (by omega)
  have h3 := hrec 3 (by omega)
  have h4 := hrec 4 (by omega)
  unfold inc
  rcases hr with rfl | rfl <;> norm_num at h0 h1 h2 h3 h4 <;> interval_cases n <;>
    norm_num [h0, h1, h2, h3, h4, pow_two]

/-- A sum over `Fin 17` supported on three positions. -/
theorem sum_three {f : Fin 17 → HField} {a b c : Fin 17} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (h : ∀ z, z ≠ a → z ≠ b → z ≠ c → f z = 0) : ∑ z, f z = f a + f b + f c := by
  rw [← Finset.sum_subset (s₁ := {a, b, c}) (subset_univ _) (fun z _ hz => by
    simp only [mem_insert, mem_singleton, not_or] at hz
    exact h z hz.1 hz.2.1 hz.2.2), sum_insert (by simp [ab, ac]), sum_pair bc, add_assoc]

/-- The proper inverse near the diagonal: `1 / h_1` at `(p, p + 1)`. -/
theorem lM_low (hr : r = 2 ∨ r = 3) (hY : boundaryY A = {0, r, r + 5, r + 10})
    (hX : boundaryX A = {r + 1, r + 6, r + 11, 16}) (p q : Fin 17) (hpq : p.val < q.val + 4) :
    lM hA hN p q = if p.val + 1 = q.val ∧ p.val ∈ ({r, r + 5, r + 10} : Finset ℕ)
      then (hK 1)⁻¹ else 0 := by
  have L := isProperInv_lM hA hN
  have one : (hK 1 : HField) ≠ 0 := CenterWitness.hK_one_ne
  by_cases hp : p.val ∈ boundaryY A ∧ p.val ≠ 0
  swap
  · rw [L.row_eq_zero hp, ite_eq_right]
    rintro ⟨-, h⟩
    apply hp
    rw [hY]
    simp only [mem_insert, mem_singleton] at h ⊢
    omega
  by_cases hq : q.val ∈ boundaryX A ∧ q.val ≠ 16
  swap
  · rw [L.col_eq_zero hq, ite_eq_right]
    rintro ⟨h1, h⟩
    apply hq
    rw [hX]
    simp only [mem_insert, mem_singleton] at h ⊢
    omega
  obtain ⟨x1, x2, x3⟩ : (r + 1 < 17) ∧ (r + 6 < 17) ∧ (r + 11 < 17) := by omega
  -- the three equations of a row
  have eq : ∀ y' : Fin 17, y'.val ∈ ({r, r + 5, r + 10} : Finset ℕ) →
      lM hA hN p ⟨r + 1, x1⟩ * (if y'.val ≤ r + 1 then hK (r + 1 - y'.val) else 0)
        + lM hA hN p ⟨r + 6, x2⟩ * (if y'.val ≤ r + 6 then hK (r + 6 - y'.val) else 0)
        + lM hA hN p ⟨r + 11, x3⟩ * (if y'.val ≤ r + 11 then hK (r + 11 - y'.val) else 0)
        = if p = y' then 1 else 0 := by
    intro y' hy'
    simp only [mem_insert, mem_singleton] at hy'
    have e := L.left p y' hp.1 hp.2 (by
      rw [hY]; simp only [mem_insert, mem_singleton]; omega) (by omega)
    rw [mul_apply, Matrix.one_apply] at e
    rw [← e, sum_three (a := ⟨r + 1, x1⟩) (b := ⟨r + 6, x2⟩) (c := ⟨r + 11, x3⟩)
      (by simp) (by simp) (by simp) (fun z z1 z2 z3 => by
        rw [L.col_eq_zero (x := z), zero_mul]
        intro hz
        rw [hX] at hz
        simp only [mem_insert, mem_singleton, Ne, Fin.ext_iff] at hz z1 z2 z3
        omega)]
    have t : ∀ z : Fin 17, toep 16 hS z y'
        = if y'.val ≤ z.val then hK (z.val - y'.val) else 0 := fun z => by
      simp only [toep, of_apply, hS, PowerSeries.coeff_mk, Fin.le_def]
    simp only [t]
  have e1 := eq ⟨r, by omega⟩ (by simp)
  have e2 := eq ⟨r + 5, by omega⟩ (by simp)
  have e3 := eq ⟨r + 10, by omega⟩ (by simp)
  simp only at e1 e2 e3
  rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
    show r + 1 - r = 1 by omega] at e1
  rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
    show r + 6 - (r + 5) = 1 by omega, mul_zero, zero_add] at e2
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    show r + 11 - (r + 10) = 1 by omega, mul_zero, mul_zero, zero_add, zero_add] at e3
  have v3 : lM hA hN p ⟨r + 11, x3⟩ = (if p = ⟨r + 10, by omega⟩ then 1 else 0) * (hK 1)⁻¹ := by
    rw [← e3, mul_inv_cancel_right₀ one]
  have hp' := hp.1
  rw [hY] at hp'
  simp only [mem_insert, mem_singleton] at hp'
  have hq' := hq.1
  rw [hX] at hq'
  simp only [mem_insert, mem_singleton] at hq'
  have cases : q = ⟨r + 1, x1⟩ ∨ q = ⟨r + 6, x2⟩ ∨ q = ⟨r + 11, x3⟩ := by
    simp only [Fin.ext_iff]
    have := hq.2
    omega
  have nep : ∀ (m : ℕ) (hm : m < 17), p.val ≠ m → p ≠ ⟨m, hm⟩ := fun m hm h c =>
    h (by rw [c])
  rcases cases with rfl | rfl | rfl
  · -- the first column
    simp only at hpq
    have hpr : p.val = r := by omega
    have p2 : p ≠ ⟨r + 5, by omega⟩ := nep _ _ (by omega)
    have p3 : p ≠ ⟨r + 10, by omega⟩ := nep _ _ (by omega)
    have pr : p = ⟨r, by omega⟩ := Fin.ext hpr
    rw [ite_eq_right p3, zero_mul] at v3
    rw [ite_eq_right p2, v3, zero_mul, add_zero, mul_eq_zero, or_iff_left one] at e2
    rw [ite_eq_left pr, v3, e2, zero_mul, zero_mul, add_zero, add_zero] at e1
    rw [ite_eq_left ⟨by simp only; omega, by simp [hpr]⟩]
    exact eq_inv_of_mul_eq_one_left e1
  · simp only at hpq
    have p3 : p ≠ ⟨r + 10, by omega⟩ := nep _ _ (by omega)
    rw [ite_eq_right p3, zero_mul] at v3
    rw [v3, zero_mul, add_zero] at e2
    rcases eq_or_ne p ⟨r + 5, by omega⟩ with h5 | h5
    · have : p.val = r + 5 := by rw [h5]
      rw [ite_eq_left h5] at e2
      rw [ite_eq_left ⟨by simp only; omega, by simp [this]⟩]
      exact eq_inv_of_mul_eq_one_left e2
    · rw [ite_eq_right h5, mul_eq_zero, or_iff_left one] at e2
      rw [e2, ite_eq_right]
      rintro ⟨h1, -⟩
      exact h5 (Fin.ext (by simp only at h1 ⊢; omega))
  · rw [v3]
    rcases eq_or_ne p ⟨r + 10, by omega⟩ with h10 | h10
    · have : p.val = r + 10 := by rw [h10]
      rw [ite_eq_left h10, one_mul, ite_eq_left ⟨by simp only; omega, by simp [this]⟩]
    · rw [ite_eq_right h10, zero_mul, ite_eq_right]
      rintro ⟨h1, -⟩
      exact h10 (Fin.ext (by simp only at h1 ⊢; omega))

/-- The seats with `p ≤ i` and `y ≤ p + 1`, weighted by the two inverse units. -/
noncomputable def seatSum (r r' i y : ℕ) : HField :=
  ∑ p ∈ ({r, r + 5, r + 10} : Finset ℕ),
    (if p ≤ i then inc r (i - p) else 0) * (if y ≤ p + 1 then inc r' (p + 1 - y) else 0)

/-- **The individual entries near and below the diagonal.** -/
theorem kernel {r' : ℕ} (hr : r = 2 ∨ r = 3) (hr' : r' = 2 ∨ r' = 3)
    (hY : boundaryY A = {0, r, r + 5, r + 10})
    (hX : boundaryX A = {r + 1, r + 6, r + 11, 16})
    (hY' : boundaryY (rotate A) = {0, r', r' + 5, r' + 10})
    (hX' : boundaryX (rotate A) = {r' + 1, r' + 6, r' + 11, 16})
    {i y : ℕ} (hi : i ≤ 16) (hy : y ≤ 16) (hiy : i ≤ y + 3) :
    SkewExistenceAyb.ent (cM hA hN) i (16 - y) = -(hK 1)⁻¹ * seatSum r r' i y := by
  have hN' : span (rotate A) = 16 := span_rotate.trans hN
  rw [ent_of_lt _ (by omega) (by omega), cM_eq hA hN, Matrix.neg_apply, submatrix_apply, id_eq]
  have hrev : (⟨16 - y, by omega⟩ : Fin 17).rev = ⟨y, by omega⟩ :=
    Fin.ext (by simp only [Fin.val_rev]; omega)
  rw [hrev, neg_mul, neg_inj, mul_apply]
  simp only [mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  have term : ∀ p q : Fin 17,
      toep 16 (uS hA)⁻¹ ⟨i, by omega⟩ p * lM hA hN p q
          * toep 16 (uS (isConnectedSkew_rotate hA))⁻¹ q ⟨y, by omega⟩
        = if p.val + 1 = q.val then
            (hK 1)⁻¹ * (if p.val ∈ ({r, r + 5, r + 10} : Finset ℕ) then
              (if p.val ≤ i then inc r (i - p.val) else 0)
                * (if y ≤ p.val + 1 then inc r' (p.val + 1 - y) else 0) else 0) else 0 := by
    intro p q
    simp only [toep, of_apply, Fin.le_def]
    by_cases hpi : p.val ≤ i
    swap
    · rw [ite_eq_right hpi, zero_mul, zero_mul, ite_eq_right hpi]
      simp
    by_cases hyq : y ≤ q.val
    swap
    · rw [ite_eq_right hyq, mul_zero]
      split_ifs <;> first | (exfalso; omega) | simp
    rw [ite_eq_left hpi, ite_eq_left hyq, lM_low hA hN hr hY hX p q (by omega), ite_eq_left hpi]
    by_cases h1 : p.val + 1 = q.val
    swap
    · rw [ite_eq_right (fun c => h1 c.1), ite_eq_right h1, mul_zero, zero_mul]
    rw [ite_eq_left h1]
    by_cases hP : p.val ∈ ({r, r + 5, r + 10} : Finset ℕ)
    swap
    · rw [ite_eq_right (fun c => hP c.2), ite_eq_right hP, mul_zero, zero_mul, mul_zero]
    rw [ite_eq_left ⟨h1, hP⟩, ite_eq_left hP, ite_eq_left (by omega : y ≤ p.val + 1), ← h1]
    by_cases hdeg : i - p.val ≤ 4 ∧ p.val + 1 - y ≤ 4
    swap
    · omega
    rw [inv_low hA hN hr hY hX hdeg.1,
      inv_low (isConnectedSkew_rotate hA) hN' hr' hY' hX' hdeg.2]
    ring
  simp only [term]
  have inner : ∀ p : Fin 17, (∑ q : Fin 17, if p.val + 1 = q.val then
        (hK 1)⁻¹ * (if p.val ∈ ({r, r + 5, r + 10} : Finset ℕ) then
          (if p.val ≤ i then inc r (i - p.val) else 0)
            * (if y ≤ p.val + 1 then inc r' (p.val + 1 - y) else 0) else 0) else 0)
      = (hK 1)⁻¹ * (if p.val ∈ ({r, r + 5, r + 10} : Finset ℕ) then
          (if p.val ≤ i then inc r (i - p.val) else 0)
            * (if y ≤ p.val + 1 then inc r' (p.val + 1 - y) else 0) else 0) := by
    intro p
    by_cases hP : p.val ∈ ({r, r + 5, r + 10} : Finset ℕ)
    swap
    · simp [hP]
    have h16 : p.val + 1 < 17 := by
      simp only [mem_insert, mem_singleton] at hP
      omega
    rw [sum_eq_single (⟨p.val + 1, h16⟩ : Fin 17)]
    · rw [ite_eq_left rfl]
    · intro q _ hq
      exact ite_eq_right fun c => hq (Fin.ext c.symm)
    · simp
  simp only [inner]
  rw [← mul_sum, Fin.sum_univ_eq_sum_range
    (fun p => if p ∈ ({r, r + 5, r + 10} : Finset ℕ) then
      (if p ≤ i then inc r (i - p) else 0) * (if y ≤ p + 1 then inc r' (p + 1 - y) else 0)
      else 0) 17, sum_ite_mem, seatSum, inter_eq_right.2]
  intro p hp
  simp only [mem_insert, mem_singleton] at hp
  rw [mem_range]
  omega

end Kernel

/-! ## The lists -/

/-- The seat of residue `d` in a list of grade `u`. -/
noncomputable def part (a b : ℕ → HField) (u d : ℕ) : HField := if d ≤ u then a d * b (u - d) else 0

/-- The profiles of the diagram. -/
noncomputable def sF (u : ℕ) (z : ZMod 5) : HField :=
  (hK 1)⁻¹ * (part (inc 3) (inc 2) u (z - 3).val - part (inc 2) (inc 3) u (z - 2).val)

set_option maxHeartbeats 2000000 in
-- seventeen positions times five grades, each a finite computation
theorem seatSum_eq (r r' : ℕ) (hr : r = 2 ∨ r = 3) {i u : ℕ} (hi : i ≤ 16) (hu : u < 5)
    (hui : u ≤ 1 + i) :
    seatSum r r' i (i + 1 - u) = part (inc r) (inc r') u ((i : ZMod 5) - r).val := by
  have v : ((i : ZMod 5) - r).val = (i + 5 - r) % 5 := by
    have h5 : r ≤ i + 5 := by omega
    rw [← ZMod.val_natCast, Nat.cast_sub h5, Nat.cast_add, ZMod.natCast_self, add_zero]
  rw [v]
  unfold seatSum part
  generalize inc r = a
  generalize inc r' = b
  rcases hr with rfl | rfl <;> interval_cases u <;> interval_cases i <;>
    first | omega | norm_num [sum_insert, mem_insert, mem_singleton]

theorem part_reflect (a b : ℕ → HField) {u : ℕ} (hu : u < 5) (z : ZMod 5) :
    part a b u ((u : ZMod 5) - z - 3).val = part b a u (z - 2).val := by
  unfold part
  obtain ⟨w, rfl⟩ : ∃ w, z = w + 2 := ⟨z - 2, by ring⟩
  rw [show (u : ZMod 5) - (w + 2) - 3 = (u : ZMod 5) - w by
      have : (5 : ZMod 5) = 0 := by decide
      linear_combination -this, add_sub_cancel_right]
  have v : ((u : ZMod 5) - w).val = (u + 5 - w.val) % 5 := by
    have h5 : w.val ≤ u + 5 := by have := ZMod.val_lt w; omega
    rw [← ZMod.val_natCast, Nat.cast_sub h5, Nat.cast_add, ZMod.natCast_self, add_zero,
      ZMod.natCast_zmod_val]
  rw [v]
  have hw := ZMod.val_lt w
  generalize w.val = k at hw ⊢
  interval_cases u <;> interval_cases k <;> norm_num [mul_comm]

theorem sF_reflect {u : ℕ} (hu : u < 5) (z : ZMod 5) : sF u (u - (0 : ℕ) - z) = -sF u z := by
  unfold sF
  rw [Nat.cast_zero, sub_zero, part_reflect _ _ hu]
  have h := part_reflect (inc 3) (inc 2) hu ((u : ZMod 5) - z)
  rw [sub_sub_cancel] at h
  have h' : part (inc 2) (inc 3) u ((u : ZMod 5) - z - 2).val
      = part (inc 3) (inc 2) u (z - 3).val :=
    h.symm
  rw [h']
  ring

/-! ## The comparison -/

/-- The diagram compared with itself; the reading of the mate by its turn has `Y ≠ 0`. -/
theorem stairPair : Coequal stair stair 16 :=
  ⟨stair_connected, stair_connected, rfl, stair_span⟩

/-- The individual entries of the diagram. -/
theorem stair_entry {i y : ℕ} (hi : i ≤ 16) (hy : y ≤ 16) (hiy : i ≤ y + 3) :
    SkewExistenceAyb.ent (cM stairPair.turn.left stairPair.turn.span_left) i (16 - y)
      = -(hK 1)⁻¹ * seatSum 3 2 i y :=
  kernel _ _ (Or.inr rfl) (Or.inl rfl) stair_boundaryY stair_boundaryX turn_boundaryY
    turn_boundaryX hi hy hiy

theorem turn_entry {i y : ℕ} (hi : i ≤ 16) (hy : y ≤ 16) (hiy : i ≤ y + 3) :
    SkewExistenceAyb.ent (cM stairPair.turn.right stairPair.turn.span_right) i (16 - y)
      = -(hK 1)⁻¹ * seatSum 2 3 i y := by
  refine kernel _ _ (Or.inl rfl) (Or.inr rfl) turn_boundaryY turn_boundaryX ?_ ?_ hi hy hiy
  · rw [rotate_rotate]; exact stair_boundaryY
  · rw [rotate_rotate]; exact stair_boundaryX

theorem stair_Y {i y : ℕ} (hi : i ≤ 16) (hy : y ≤ 16) (hiy : i ≤ y + 3) :
    SkewExistenceAyb.ent stairPair.turn.xM i (16 - y)
      = (hK 1)⁻¹ * (seatSum 3 2 i y - seatSum 2 3 i y) := by
  rw [stairPair.turn.ent_xM, turn_entry hi hy hiy, stair_entry hi hy hiy]
  ring

theorem seatSum_upper (r r' : ℕ) {i y : ℕ} (h : i + 2 ≤ y) : seatSum r r' i y = 0 := by
  refine sum_eq_zero fun p _ => ?_
  split_ifs <;> first | omega | simp

theorem stair_reach : ∀ i j, i + j + (0 + 1) < 16 →
    SkewExistenceAyb.ent stairPair.turn.xM i j = 0 := by
  intro i j h
  have := stair_Y (i := i) (y := 16 - j) (by omega) (by omega) (by omega)
  rw [show 16 - (16 - j) = j by omega] at this
  rw [this, seatSum_upper _ _ (by omega), seatSum_upper _ _ (by omega), sub_self, mul_zero]

theorem sF_lead (z : ZMod 5) : sF 0 z
    = (hK 1)⁻¹ * ((if z = 3 then 1 else 0) - (if z = 2 then 1 else 0)) := by
  have p : ∀ (r r' : ℕ) (w : ZMod 5), part (inc r) (inc r') 0 w.val = if w = 0 then 1 else 0 := by
    intro r r' w
    unfold part
    simp only [Nat.le_zero, ZMod.val_eq_zero]
    split_ifs with h
    · subst h; simp [inc]
    · rfl
  unfold sF
  simp only [p, sub_eq_zero]

/-- **`eq:shorter-lists` on an actual diagram**: `H = 0`, `c = 1`, `b = d = 5`, `N = 16`. -/
theorem stair_shorter : ShorterLists stairPair 0 5 1 5 sF where
  width := by norm_num
  step := by norm_num
  dvd := dvd_rfl
  span := by norm_num
  reach := stair_reach
  lists u hu i hi hui hfit _ hiN := by
    have h := stair_Y (i := i) (y := i + 1 - u) hiN (by omega) (by omega)
    rw [show 16 + u - (0 + 1) - i = 16 - (i + 1 - u) by omega, h, seatSum_eq 3 2 (Or.inr rfl) hiN
      hu (by omega), seatSum_eq 2 3 (Or.inl rfl) hiN hu (by omega)]
    rfl
  reflect u hu z := sF_reflect hu z
  lead_period x := by rw [ZMod.natCast_self, add_zero]
  lead_least p hp := by
    have one : (hK 1 : HField) ≠ 0 := CenterWitness.hK_one_ne
    have h := hp 3
    rw [sF_lead, sF_lead] at h
    have key : p = 0 := by
      by_contra hp0
      have n3 : (3 : ZMod 5) + p ≠ 3 := fun c => hp0 (add_left_cancel (c.trans (add_zero _).symm))
      rw [ite_eq_right n3, ite_eq_left rfl, ite_eq_right (show (3 : ZMod 5) ≠ 2 by decide),
        sub_zero, mul_one,
        zero_sub] at h
      split_ifs at h
      · rw [mul_neg, mul_one] at h
        have two : (2 : HField) * (hK 1)⁻¹ = 0 := by linear_combination -h
        exact (mul_ne_zero two_ne_zero (inv_ne_zero one)) two
      · rw [neg_zero, mul_zero] at h
        exact (inv_ne_zero one) h.symm
    subst key
    simp
  lead_blank z h1 h2 := by
    have : z = -1 ∨ z = 0 ∨ z = 1 := by omega
    rw [sF_lead]
    rcases this with rfl | rfl | rfl <;> push_cast <;>
      rw [ite_eq_right (by decide), ite_eq_right (by decide), sub_zero, mul_zero]
  lower_blank u hu z h _ := by
    obtain rfl : u = 0 := by omega
    have : z = -1 ∨ z = 1 := by omega
    rw [sF_lead]
    rcases this with rfl | rfl <;> push_cast <;>
      rw [ite_eq_right (by decide), ite_eq_right (by decide), sub_zero, mul_zero]

/-- The growth of `lem:two-offsets` holds at once, `d` being `b`. -/
theorem stair_growth : OffsetGrowth sF 0 5 5 := .base

theorem stairMeasured : Measured stairPair 0 5 1 sF := Measured.of_shorter stair_shorter le_rfl

/-- Every individual entry of reach at least two vanishes. -/
theorem stair_ent_upper (x j : ℤ) (h : x + 2 ≤ j) : (root stairMeasured).ent x j = 0 := by
  change SkewExistenceAyb.cint
    (SkewExistenceAyb.ent (cM stairPair.turn.left stairPair.turn.span_left)) x ((16 : ℕ) - j) = 0
  unfold SkewExistenceAyb.cint
  split_ifs with hc
  swap
  · rfl
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hc.1
  obtain ⟨y, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ j by omega)
  rw [Int.toNat_natCast, show (((16 : ℕ) : ℤ) - (y : ℤ)).toNat = 16 - y by omega,
    stair_entry (by omega) (by omega) (by omega), seatSum_upper _ _ (by omega), mul_zero]

/-- **`shifted_upper` on an actual diagram**: placements `3` and `8`, `a = 5`, reach `2`,
`t = 4`, `I = 6`. -/
theorem stair_shifted_upper :
    ∑ u ∈ Finset.range 5,
      ((sF u (6 : ℕ) + sF u ((16 - 4 : ℕ) : ZMod 5))
          * ((root stairMeasured).ent (((3 : ℕ) : ℤ) - u) (3 + 2 : ℕ)
            - (root stairMeasured).ent (((3 + 5 : ℕ) : ℤ) - u) (3 + 2 + 5 : ℕ))
        - (sF u ((16 - (3 + 2) : ℕ) : ZMod 5) + sF u ((16 - 4 : ℕ) : ZMod 5))
          * ((root stairMeasured).ent (6 : ℕ) (((3 + 2 : ℕ) : ℤ) + (4 : ℕ) - (0 + 1 : ℕ) + u)
            - (root stairMeasured).ent (6 + 5 : ℕ)
                (((3 + 2 + 5 : ℕ) : ℤ) + (4 : ℕ) - (0 + 1 : ℕ) + u))) = 0 := by
  refine shifted_upper stairMeasured (a := 5) (i := 3) (I := 6) (T := 2) (t := 4) dvd_rfl
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) fun u hu _ => ?_
  unfold moving
  rw [stair_ent_upper (((3 : ℕ) : ℤ) - u) (3 + 2 : ℕ) (by push_cast; omega),
    stair_ent_upper (6 : ℕ) _ (by push_cast; omega),
    stair_ent_upper (((3 + 5 : ℕ) : ℤ) - u) (3 + 2 + 5 : ℕ) (by push_cast; omega),
    stair_ent_upper (6 + 5 : ℕ) _ (by push_cast; omega)]
  simp only [mul_zero]

/-- The multiplier of the leading grade at that test is nonzero. -/
theorem stair_nonzero : sF 0 (6 : ℕ) + sF 0 ((16 - 4 : ℕ) : ZMod 5) ≠ 0 := by
  have one : (hK 1 : HField) ≠ 0 := CenterWitness.hK_one_ne
  rw [sF_lead, sF_lead, ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (show ((16 - 4 : ℕ) : ZMod 5) ≠ 3 by decide),
    ite_eq_left (show ((16 - 4 : ℕ) : ZMod 5) = 2 by decide)]
  simp [one]

end SkewExistenceAyb.TwoWords
