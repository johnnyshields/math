/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boundary.Ordered

/-!
# The linear part of the ordered identity on two intervals

Formalizes `eq:padded-arms` of `shields-2026-skew-existence-ayb.tex`
(`subsec:ordered-coefficient`): the linear part of `eq:ordered` at exponents `(a, b, k)`,
regrouped by the grade `u`, when the difference has reach at most `e`.

In the paper's letters `I = a`, `l - J = b`, `K = k`, `t = l - k`, `x = a + k + e - l`, and
`f_u(i) = [Y]_{i,i+e-u} = Y_{i, l-e+u-i}`.  An index of `C` below zero contributes nothing.
-/

namespace SkewExistenceAyb

open SkewGluing

variable {K : Type*} [CommRing K]

/-- `f_u(i) = X_{i, l-e+u-i}`, zero when the second index is negative. -/
def armF (X : ℕ → ℕ → K) (l e u i : ℕ) : K := if i + e ≤ l + u then X i (l + u - e - i) else 0

/-- `C` at integer indices, zero below zero. -/
def cint (C : ℕ → ℕ → K) (i j : ℤ) : K := if 0 ≤ i ∧ 0 ≤ j then C i.toNat j.toNat else 0

/-- The linear part of the right side of `eq:ordered` at `(a, b, k)`. -/
def linearPart (C X : ℕ → ℕ → K) (a b k : ℕ) : K :=
  ∑ p ∈ Finset.range (k + 1), (C a p * X (k - p) b + X a p * C (k - p) b)
    + ∑ p ∈ Finset.range (b + 1), (C a p * X (b - p) k - X a p * C k (b - p))
    - ∑ p ∈ Finset.range (a + 1), (X (a - p) k * C p b + C (a - p) k * X p b)

/-- A convolution against the row `m` of `X`, regrouped by the grade. -/
private theorem sum_grade (X : ℕ → ℕ → K) {l e : ℕ}
    (hX : ∀ i j, i + j + e < l → X i j = 0) (m n M : ℕ) (hM : m + n + e < l + M)
    (G : ℕ → K) (G' : ℕ → K)
    (hG : ∀ u, m + e ≤ l + u → l + u - e - m ≤ n → G' u = G (l + u - e - m))
    (hG0 : ∀ u, m + e ≤ l + u → n < l + u - e - m → G' u = 0) :
    ∑ p ∈ Finset.range (n + 1), X m p * G p
      = ∑ u ∈ Finset.range M, armF X l e u m * G' u := by
  symm
  refine Finset.sum_bij_ne_zero (fun u _ _ => l + u - e - m) (fun u hu hne => ?_)
    (fun u hu hne v hv hne' h => ?_) (fun p hp hne => ?_) fun u hu hne => ?_
  · have h1 : m + e ≤ l + u := by
      by_contra c
      exact hne (by rw [armF, ite_eq_right c, zero_mul])
    refine Finset.mem_range.mpr (Nat.lt_succ_of_le (not_lt.mp fun c => hne ?_))
    rw [hG0 u h1 c, mul_zero]
  · have h1 : m + e ≤ l + u := by
      by_contra c
      exact hne (by rw [armF, ite_eq_right c, zero_mul])
    have h2 : m + e ≤ l + v := by
      by_contra c
      exact hne' (by rw [armF, ite_eq_right c, zero_mul])
    omega
  · have h1 : l ≤ m + p + e := by
      by_contra c
      exact hne (by rw [hX m p (by omega), zero_mul])
    have hpn := Finset.mem_range.mp hp
    have e1 : l + (m + p + e - l) - e - m = p := by omega
    have e2 : m + e ≤ l + (m + p + e - l) := by omega
    have val : armF X l e (m + p + e - l) m * G' (m + p + e - l) = X m p * G p := by
      rw [armF, ite_eq_left e2, e1, hG _ e2 (by omega), e1]
    exact ⟨m + p + e - l, Finset.mem_range.mpr (by omega), val ▸ hne, e1⟩
  · have h1 : m + e ≤ l + u := by
      by_contra c
      exact hne (by rw [armF, ite_eq_right c, zero_mul])
    have h2 : l + u - e - m ≤ n := not_lt.mp fun c => hne (by rw [hG0 u h1 c, mul_zero])
    rw [armF, ite_eq_left h1, hG u h1 h2]

/-- **`eq:padded-arms`.**  For a skew difference `X` of reach at most `e` and `a, b, k ≤ l`, the
linear part of `eq:ordered` is the sum over the grades `u` of the four padded arms. -/
theorem padded_arms (C X : ℕ → ℕ → K) {l e a b k : ℕ}
    (hskew : ∀ i j, X i j = -X j i) (hX : ∀ i j, i + j + e < l → X i j = 0)
    (ha : a ≤ l) (hb : b ≤ l) (hk : k ≤ l) :
    linearPart C X a b k
      = ∑ u ∈ Finset.range (2 * l + e + 1),
          ((armF X l e u a + armF X l e u k) * cint C ((a : ℤ) + k + e - l - u) b
            - (armF X l e u b + armF X l e u k) * cint C a ((b : ℤ) + k + e - l - u)
            + armF X l e u b * cint C ((a : ℤ) + b + e - l - u) k
            - armF X l e u a * cint C k ((a : ℤ) + b + e - l - u)) := by
  set M := 2 * l + e + 1 with hM
  -- each of the six convolutions
  have g : ∀ (m n : ℕ), m ≤ l → n ≤ l → ∀ (G : ℕ → K) (G' : ℕ → K),
      (∀ u, m + e ≤ l + u → l + u - e - m ≤ n → G' u = G (l + u - e - m)) →
      (∀ u, m + e ≤ l + u → n < l + u - e - m → G' u = 0) →
      ∑ p ∈ Finset.range (n + 1), X m p * G p = ∑ u ∈ Finset.range M, armF X l e u m * G' u :=
    fun m n hm hn G G' h1 h2 => sum_grade X hX m n M (by omega) G G' h1 h2
  have c1 : ∀ (i j : ℤ) (i' j' : ℕ), i = i' → j = j' → cint C i j = C i' j' := by
    intro i j i' j' h1 h2
    rw [cint, ite_eq_left (by omega), h1, h2, Int.toNat_natCast, Int.toNat_natCast]
  have c0 : ∀ i j : ℤ, i < 0 ∨ j < 0 → cint C i j = 0 := by
    intro i j h
    rw [cint, ite_eq_right (by omega)]
  have s2 : ∑ p ∈ Finset.range (k + 1), X a p * C (k - p) b
      = ∑ u ∈ Finset.range M, armF X l e u a * cint C ((a : ℤ) + k + e - l - u) b := by
    refine g a k ha hk (fun p => C (k - p) b) _ (fun u h1 h2 => ?_) fun u h1 h2 => ?_
    · exact c1 _ _ _ _ (by omega) rfl
    · exact c0 _ _ (Or.inl (by omega))
  have s4 : ∑ p ∈ Finset.range (b + 1), X a p * C k (b - p)
      = ∑ u ∈ Finset.range M, armF X l e u a * cint C k ((a : ℤ) + b + e - l - u) := by
    refine g a b ha hb (fun p => C k (b - p)) _ (fun u h1 h2 => ?_) fun u h1 h2 => ?_
    · exact c1 _ _ _ _ rfl (by omega)
    · exact c0 _ _ (Or.inr (by omega))
  have flip : ∀ (n m : ℕ) (F : ℕ → K),
      ∑ p ∈ Finset.range (n + 1), F p * X (n - p) m
        = -∑ p ∈ Finset.range (n + 1), X m p * F (n - p) := by
    intro n m F
    rw [← Finset.sum_range_reflect, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have := Finset.mem_range.mp hp
    rw [show n + 1 - 1 - p = n - p by omega, show n - (n - p) = p by omega, hskew p m]
    ring
  have s1 : ∑ p ∈ Finset.range (k + 1), C a p * X (k - p) b
      = -∑ u ∈ Finset.range M, armF X l e u b * cint C a ((b : ℤ) + k + e - l - u) := by
    rw [flip k b (fun p => C a p)]
    refine congrArg Neg.neg (g b k hb hk (fun p => C a (k - p)) _ (fun u h1 h2 => ?_)
      fun u h1 h2 => ?_)
    · exact c1 _ _ _ _ rfl (by omega)
    · exact c0 _ _ (Or.inr (by omega))
  have s3 : ∑ p ∈ Finset.range (b + 1), C a p * X (b - p) k
      = -∑ u ∈ Finset.range M, armF X l e u k * cint C a ((b : ℤ) + k + e - l - u) := by
    rw [flip b k (fun p => C a p)]
    refine congrArg Neg.neg (g k b hk hb (fun p => C a (b - p)) _ (fun u h1 h2 => ?_)
      fun u h1 h2 => ?_)
    · exact c1 _ _ _ _ rfl (by omega)
    · exact c0 _ _ (Or.inr (by omega))
  have s5 : ∑ p ∈ Finset.range (a + 1), X (a - p) k * C p b
      = -∑ u ∈ Finset.range M, armF X l e u k * cint C ((a : ℤ) + k + e - l - u) b := by
    have e1 : ∑ p ∈ Finset.range (a + 1), X (a - p) k * C p b
        = ∑ p ∈ Finset.range (a + 1), C p b * X (a - p) k :=
      Finset.sum_congr rfl fun p _ => mul_comm _ _
    rw [e1, flip a k (fun p => C p b)]
    refine congrArg Neg.neg (g k a hk ha (fun p => C (a - p) b) _ (fun u h1 h2 => ?_)
      fun u h1 h2 => ?_)
    · exact c1 _ _ _ _ (by omega) rfl
    · exact c0 _ _ (Or.inl (by omega))
  have s6 : ∑ p ∈ Finset.range (a + 1), C (a - p) k * X p b
      = -∑ u ∈ Finset.range M, armF X l e u b * cint C ((a : ℤ) + b + e - l - u) k := by
    have e1 : ∑ p ∈ Finset.range (a + 1), C (a - p) k * X p b
        = -∑ p ∈ Finset.range (a + 1), X b p * C (a - p) k := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun p _ => by rw [hskew p b]; ring
    rw [e1]
    refine congrArg Neg.neg (g b a hb ha (fun p => C (a - p) k) _ (fun u h1 h2 => ?_)
      fun u h1 h2 => ?_)
    · exact c1 _ _ _ _ (by omega) rfl
    · exact c0 _ _ (Or.inl (by omega))
  unfold linearPart
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, s1, s2, s3, s4, s5,
    s6]
  simp only [add_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

/-- The right side of `eq:ordered` is the linear part plus the cyclic quadratic part. -/
theorem ordered_rhs_eq (C X : ℕ → ℕ → K) (a b k : ℕ) :
    ∑ p ∈ Finset.range (k + 1), (C a p * X (k - p) b + X a p * C (k - p) b + X a p * X (k - p) b)
        + ∑ p ∈ Finset.range (b + 1), (C a p * X (b - p) k - X a p * C k (b - p)
          + X a p * X (b - p) k)
        - ∑ p ∈ Finset.range (a + 1), (X (a - p) k * C p b + C (a - p) k * X p b
          + X (a - p) k * X p b)
      = linearPart C X a b k
        + (∑ p ∈ Finset.range (k + 1), X a p * X (k - p) b
          + ∑ p ∈ Finset.range (b + 1), X a p * X (b - p) k
          - ∑ p ∈ Finset.range (a + 1), X (a - p) k * X p b) := by
  unfold linearPart
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

end SkewExistenceAyb
