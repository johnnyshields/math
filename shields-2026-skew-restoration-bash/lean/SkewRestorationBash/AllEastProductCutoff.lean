/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.MixedPrivateBirth

/-!
# The product pole order of an all-east source below its terminal start

For the all-east source the starts of the forward reading are `A ++ (c :: T₂)` and those of the turned
reading `reflect_c A ++ T₁`, with `A` the earlier starts `x_1 ≤ ⋯ ≤ x_n` below the terminal start
`c`, and every other start at or above `c`.  The coefficient of the coframe product at a degree
`d < c` has pole order at most `n`: a split `k₁ + k₂ > n` of the occurrence indices would put the
sum of the two starts at or above `c`.

Sorry-free.
-/

namespace SkewRestorationBash

private theorem birth_append_left (xs ys : List ℤ) {j : ℕ} (h : j ≤ xs.length) :
    mixedBirthAt (xs ++ ys) j = mixedBirthAt xs j := by
  cases j with
  | zero => rfl
  | succ j => exact List.getD_append xs ys 0 j (by omega)

private theorem mem_of_birth {xs : List ℤ} {j : ℕ} (hj : 0 < j) (hj' : j ≤ xs.length) :
    mixedBirthAt xs j ∈ xs := by
  cases j with
  | zero => omega
  | succ j =>
    have h : j < xs.length := by omega
    change xs.getD j 0 ∈ xs
    rw [List.getD_eq_getElem xs 0 h]
    exact List.getElem_mem h

private theorem birth_append_right (xs ys : List ℤ) {j : ℕ} (h : xs.length < j) :
    mixedBirthAt (xs ++ ys) j = mixedBirthAt ys (j - xs.length) := by
  obtain ⟨k, hk⟩ : ∃ k, j = xs.length + (k + 1) := ⟨j - xs.length - 1, by omega⟩
  rw [hk, Nat.add_sub_cancel_left]
  have he : xs.length + (k + 1) = (xs.length + k) + 1 := by omega
  rw [he]
  change (xs ++ ys).getD (xs.length + k) 0 = ys.getD k 0
  rw [List.getD_append_right xs ys 0 _ (by omega), Nat.add_sub_cancel_left]

/-- **The source product pole order below the terminal start.** -/
theorem all_east_source_product_pole_cutoff {K : Type*} [Semiring K] (poleOrder : K → ℕ)
    (hzero : poleOrder 0 = 0) (hadd : ∀ x y, poleOrder (x + y) ≤ max (poleOrder x) (poleOrder y))
    (hmul : ∀ x y, poleOrder (x * y) ≤ poleOrder x + poleOrder y)
    (L R : Polynomial K) {c : ℤ} {A T₁ T₂ : List ℤ} (hA : A.Pairwise (· ≤ ·))
    (hT₁ : ∀ a ∈ T₁, c ≤ a) (hT₂ : ∀ a ∈ T₂, c ≤ a)
    (hL : MixedCoefficientOccurrenceCut poleOrder L (mixedBirthReflect c A ++ T₁))
    (hR : MixedCoefficientOccurrenceCut poleOrder R (A ++ (c :: T₂))) {d : ℕ} (hd : (d : ℤ) < c) :
    poleOrder ((L * R).coeff d) ≤ A.length := by
  classical
  have hs (s : Finset (ℕ × ℕ)) (f : ℕ × ℕ → K) (h : ∀ x ∈ s, poleOrder (f x) ≤ A.length) :
      poleOrder (s.sum f) ≤ A.length := by
    induction s using Finset.induction_on with
    | empty => simp [hzero]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      apply (hadd _ _).trans
      exact max_le (h a (Finset.mem_insert_self _ _))
        (ih (fun x hx => h x (Finset.mem_insert_of_mem hx)))
  rw [Polynomial.coeff_mul]
  apply hs
  intro x hx
  have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  obtain ⟨hLi, hLd⟩ := hL x.1
  obtain ⟨hRj, hRd⟩ := hR x.2
  apply (hmul _ _).trans
  set k₁ := poleOrder (L.coeff x.1) with hk₁
  set k₂ := poleOrder (R.coeff x.2) with hk₂
  have hrl : (mixedBirthReflect c A).length = A.length := by simp
  have hx1 : (x.1 : ℤ) ≤ d := by omega
  have hx2 : (x.2 : ℤ) ≤ d := by omega
  -- the turned index stays in the reflected block
  have hk₁n : k₁ ≤ A.length := by
    by_contra hgt
    have hlen : (mixedBirthReflect c A).length < k₁ := by omega
    rw [birth_append_right _ _ hlen] at hLd
    have hmem := mem_of_birth (xs := T₁) (j := k₁ - (mixedBirthReflect c A).length)
      (by omega) (by have h := hLi; rw [List.length_append] at h; omega)
    have := hT₁ _ hmem
    omega
  have hk₂n : k₂ ≤ A.length := by
    by_contra hgt
    have hlen : A.length < k₂ := by omega
    rw [birth_append_right _ _ hlen] at hRd
    by_cases hk : k₂ - A.length = 1
    · rw [hk] at hRd
      change (c :: T₂).getD 0 0 ≤ _ at hRd
      simp only [List.getD_cons_zero] at hRd
      omega
    · have hmem := mem_of_birth (xs := c :: T₂) (j := k₂ - A.length)
        (by omega) (by have h := hRj; rw [List.length_append, List.length_cons] at h; rw [List.length_cons]; omega)
      rcases List.mem_cons.mp hmem with h | h
      · rw [h] at hRd; omega
      · have := hT₂ _ h
        omega
  by_contra hov
  have hk1 : 0 < k₁ := by omega
  have hk2 : 0 < k₂ := by omega
  have hmix := mixed_two_private_split 0 c 0 (xs := A) hA (i := k₂) (j := k₁) hk₂n hk₁n
    (by omega)
  have e1 : mixedBirthAt (mixedBirthReflect c A ++ T₁) k₁ =
      mixedBirthAt (mixedBirthReflect c A) k₁ := birth_append_left _ _ (by omega)
  have e2 : mixedBirthAt (A ++ (c :: T₂)) k₂ = mixedBirthAt A k₂ :=
    birth_append_left _ _ (by omega)
  rw [e1] at hLd
  rw [e2] at hRd
  simp only [zero_add, add_zero, sub_zero] at hmix
  omega

end SkewRestorationBash
