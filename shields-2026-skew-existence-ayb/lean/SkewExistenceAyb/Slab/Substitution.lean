/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# Substituted coordinates

A common substitution `z ↦ φ(z) = z θ(z)`, `θ(0) = 1`, applied to both exponents of a
coefficient array `X`.  It is triangular with unit diagonal in every box, and a first nontrivial
coefficient of `θ` at `z ^ r` moves the lowest layer of `X` by the multiplier of its column.
-/

namespace SkewExistenceAyb.Slab

open Finset PowerSeries

variable {K : Type*} [CommRing K] {θ : K⟦X⟧} {Y : ℕ → ℕ → K} {r a b m p q : ℕ}

/-- `X'(u, v) = X(φ u, φ v)`, coefficient by coefficient. -/
noncomputable def subst (θ : K⟦X⟧) (Y : ℕ → ℕ → K) (a b : ℕ) : K :=
  ∑ i ∈ range (a + 1), ∑ j ∈ range (b + 1),
    Y i j * coeff a ((X * θ) ^ i) * coeff b ((X * θ) ^ j)

/-- The coefficient of `φ ^ i` at `a ≥ i`. -/
lemma coeff_phi_pow {i : ℕ} (h : i ≤ a) : coeff a ((X * θ) ^ i) = coeff (a - i) (θ ^ i) := by
  rw [mul_pow, mul_comm, coeff_mul_X_pow', ite_eq_left h]

lemma coeff_phi_pow_self (hθ : constantCoeff θ = 1) : coeff a ((X * θ) ^ a) = 1 := by
  rw [coeff_phi_pow le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff_apply, map_pow, hθ,
    one_pow]

/-- **Triangularity.**  If `X` vanishes strictly below `(a, b)` in the box, the substitution does
not change the entry at `(a, b)`. -/
theorem subst_eq_of_vanishes (hθ : constantCoeff θ = 1)
    (h : ∀ i ≤ a, ∀ j ≤ b, (i, j) ≠ (a, b) → Y i j = 0) : subst θ Y a b = Y a b := by
  unfold subst
  rw [sum_eq_single a, sum_eq_single b]
  · rw [coeff_phi_pow_self hθ, coeff_phi_pow_self hθ, mul_one, mul_one]
  · intro j hj hjb
    rw [h a le_rfl j (Nat.lt_succ_iff.1 (mem_range.1 hj)) (by simp [hjb]), zero_mul, zero_mul]
  · exact fun c => absurd (self_mem_range_succ b) c
  · intro i hi hia
    refine sum_eq_zero fun j hj => ?_
    rw [h i (Nat.lt_succ_iff.1 (mem_range.1 hi)) j (Nat.lt_succ_iff.1 (mem_range.1 hj))
      (by simp [hia]), zero_mul, zero_mul]
  · exact fun c => absurd (self_mem_range_succ a) c

/-- **Zeros are preserved**: the substituted array vanishes on a box exactly when the array
does. -/
theorem subst_vanishes_iff (hθ : constantCoeff θ = 1) :
    (∀ i ≤ a, ∀ j ≤ b, subst θ Y i j = 0) ↔ ∀ i ≤ a, ∀ j ≤ b, Y i j = 0 := by
  constructor
  swap
  · intro h i hi j hj
    refine sum_eq_zero fun i' hi' => sum_eq_zero fun j' hj' => ?_
    have h1 := mem_range.1 hi'
    have h2 := mem_range.1 hj'
    rw [h i' (by omega) j' (by omega), zero_mul, zero_mul]
  intro h
  have key : ∀ n i j, i + j = n → i ≤ a → j ≤ b → Y i j = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro i j hn hi hj
      rw [← subst_eq_of_vanishes (Y := Y) hθ (a := i) (b := j)]
      · exact h i hi j hj
      intro i' hi' j' hj' hne
      refine ih (i' + j') ?_ i' j' rfl (by omega) (by omega)
      rcases lt_or_eq_of_le hi' with h1 | h1
      · omega
      rcases lt_or_eq_of_le hj' with h2 | h2
      · omega
      exact absurd (Prod.ext h1 h2) hne
  exact fun i hi j hj => key _ i j rfl hi hj

/-- `θ ≡ 1` below `z ^ r`. -/
def OneBelow (r : ℕ) (θ : K⟦X⟧) : Prop := constantCoeff θ = 1 ∧ ∀ n, 0 < n → n < r → coeff n θ = 0

lemma coeff_pow_of_oneBelow (hr : 0 < r) (h : OneBelow r θ) (i : ℕ) :
    (∀ n, 0 < n → n < r → coeff n (θ ^ i) = 0) ∧ coeff r (θ ^ i) = i * coeff r θ := by
  have h0 : ∀ i, constantCoeff (θ ^ i) = 1 := fun i => by rw [map_pow, h.1, one_pow]
  induction i with
  | zero =>
    refine ⟨fun n hn _ => ?_, ?_⟩
    · rw [pow_zero, coeff_one, ite_eq_right hn.ne']
    · rw [pow_zero, coeff_one, ite_eq_right hr.ne', Nat.cast_zero, zero_mul]
  | succ i ih =>
    have mid : ∀ n ≤ r, 0 < n → coeff n (θ ^ (i + 1)) = coeff n (θ ^ i) + coeff n θ := by
      intro n hn hn0
      rw [pow_succ, coeff_mul, sum_eq_add_of_mem (n, 0) (0, n)
        (HasAntidiagonal.mem_antidiagonal.2 (by simp))
        (HasAntidiagonal.mem_antidiagonal.2 (by simp))
        (by simp [Prod.ext_iff, hn0.ne'])]
      · rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, h.1, h0,
          mul_one, one_mul]
      · rintro ⟨x, y⟩ hxy ⟨h1, h2⟩
        rw [HasAntidiagonal.mem_antidiagonal] at hxy
        have hx : x ≠ 0 := fun e => h2 (by subst e; simp at hxy; simp [hxy])
        have hy : y ≠ 0 := fun e => h1 (by subst e; simp at hxy; simp [hxy])
        rw [ih.1 x (Nat.pos_of_ne_zero hx) (by omega), zero_mul]
    refine ⟨fun n hn hnr => ?_, ?_⟩
    · rw [mid n hnr.le hn, ih.1 n hn hnr, h.2 n hn hnr, add_zero]
    · rw [mid r le_rfl hr, ih.2, Nat.cast_add, Nat.cast_one, add_mul, one_mul]

/-- **The first nontrivial coefficient.**  Let `X` vanish below the antidiagonal `p + q` and
`θ ≡ 1` below `z ^ r`.  Then `X'_{p, q + r}` differs from `X_{p, q + r}` by the multipliers
`q X_{p,q}` and `(p - r) X_{p - r, q + r}` of the fresh coefficient. -/
theorem subst_first (hr : 0 < r) (h : OneBelow r θ)
    (hY : ∀ i j, i + j < p + q → Y i j = 0) :
    subst θ Y p (q + r) = Y p (q + r) + coeff r θ * (q * Y p q)
      + if r ≤ p then coeff r θ * ((p - r : ℕ) * Y (p - r) (q + r)) else 0 := by
  classical
  have val : ∀ i ≤ p, ∀ j ≤ q + r, p + q ≤ i + j →
      Y i j * coeff p ((X * θ) ^ i) * coeff (q + r) ((X * θ) ^ j)
        = (if i = p ∧ j = q + r then Y p (q + r) else 0)
          + (if i = p ∧ j = q then coeff r θ * (q * Y p q) else 0)
          + (if i + r = p ∧ j = q + r then coeff r θ * ((p - r : ℕ) * Y (p - r) (q + r))
              else 0) := by
    intro i hi j hj hij
    rw [coeff_phi_pow hi, coeff_phi_pow hj]
    have c0 : ∀ i, coeff 0 (θ ^ i) = 1 := fun i => by
      rw [coeff_zero_eq_constantCoeff_apply, map_pow, h.1, one_pow]
    have pw := coeff_pow_of_oneBelow hr h
    by_cases hi0 : i = p
    · subst hi0
      rw [Nat.sub_self, c0, mul_one]
      have n3 : ¬(i + r = i ∧ j = q + r) := by omega
      rw [ite_eq_right n3, add_zero]
      by_cases hj0 : j = q + r
      · subst hj0
        rw [Nat.sub_self, c0, mul_one, ite_eq_left ⟨rfl, rfl⟩, ite_eq_right (by omega), add_zero]
      by_cases hj1 : j = q
      · subst hj1
        rw [show j + r - j = r by omega, (pw j).2, ite_eq_right (by omega), ite_eq_left ⟨rfl, rfl⟩,
          zero_add]
        ring
      rw [(pw j).1 _ (by omega) (by omega), mul_zero, ite_eq_right (fun c => hj0 c.2),
        ite_eq_right (fun c => hj1 c.2), add_zero]
    · rw [ite_eq_right (fun c => hi0 c.1), ite_eq_right (fun c => hi0 c.1), zero_add, zero_add]
      by_cases hlt : p - i < r
      · rw [(pw i).1 _ (by omega) hlt, mul_zero, zero_mul, ite_eq_right (by omega)]
      by_cases hi1 : i + r = p
      · have hj0 : j = q + r := by omega
        subst hj0
        have e : p - r = i := by omega
        rw [ite_eq_left ⟨hi1, rfl⟩, Nat.sub_self, c0, mul_one, show p - i = r by omega, (pw i).2, e]
        ring
      · omega
  unfold subst
  have expand : ∀ i ∈ range (p + 1), ∀ j ∈ range (q + r + 1),
      Y i j * coeff p ((X * θ) ^ i) * coeff (q + r) ((X * θ) ^ j)
        = (if i = p ∧ j = q + r then Y p (q + r) else 0)
          + (if i = p ∧ j = q then coeff r θ * (q * Y p q) else 0)
          + (if i + r = p ∧ j = q + r then coeff r θ * ((p - r : ℕ) * Y (p - r) (q + r))
              else 0) := by
    intro i hi j hj
    have h1 := mem_range.1 hi
    have h2 := mem_range.1 hj
    by_cases hij : p + q ≤ i + j
    · exact val i (by omega) j (by omega) hij
    rw [hY i j (by omega), zero_mul, zero_mul, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), add_zero, add_zero]
  rw [sum_congr rfl fun i hi => sum_congr rfl fun j hj => expand i hi j hj]
  simp only [sum_add_distrib]
  have single : ∀ (i₀ j₀ : ℕ) (v : K), i₀ ≤ p → j₀ ≤ q + r →
      ∑ i ∈ range (p + 1), ∑ j ∈ range (q + r + 1), (if i = i₀ ∧ j = j₀ then v else 0) = v := by
    intro i₀ j₀ v h1 h2
    simp only [ite_and, sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_range,
      Nat.lt_succ_iff, h1, h2, ite_true]
  rw [single p (q + r) _ le_rfl le_rfl, single p q _ le_rfl (by omega)]
  congr 1
  split_ifs with hrp
  · have e : ∀ i j : ℕ, (i + r = p ∧ j = q + r) ↔ (i = p - r ∧ j = q + r) := fun i j => by omega
    simp only [e]
    exact single (p - r) (q + r) _ (Nat.sub_le _ _) le_rfl
  · refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ite_eq_right (by omega)

/-- **The multiplier of a fresh coefficient**: with the other source zero, the coefficient of
`θ` at `z ^ r` moves `X'_{p, q + r}` by `q X_{p,q}`. -/
theorem subst_fresh (hr : 0 < r) (h : OneBelow r θ) (hY : ∀ i j, i + j < p + q → Y i j = 0)
    (other : r ≤ p → Y (p - r) (q + r) = 0) :
    subst θ Y p (q + r) = Y p (q + r) + coeff r θ * (q * Y p q) := by
  rw [subst_first hr h hY]
  split_ifs with c
  · rw [other c, mul_zero, mul_zero, add_zero]
  · rw [add_zero]

end SkewExistenceAyb.Slab
