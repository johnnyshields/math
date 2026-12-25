/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Slab.Substitution

/-!
# Undoing the substitution on a price column

The first step of the proof of `lem:holder-price`.  Let `X'` be the normalized array, vanishing
below the total `m`, with zero diagonal entries at `x + i`, `0 < i < b`, and with the price strips
`eq:price-strips` at `x`.  Undoing the substitution, `X = X'(T u, T v)` with `T = φ⁻¹ / z`, the
column at input `x + H = m - x` is its extreme times `T ^ x` below `b`, and all later inputs
vanish.
-/

namespace SkewExistenceAyb.Closeout

open Finset PowerSeries
open SkewExistenceAyb.Slab (subst coeff_phi_pow coeff_phi_pow_self)

variable {K : Type*} [CommRing K] {T : K⟦X⟧} {X' : ℕ → ℕ → K} {m x b i : ℕ}

/-- The entries of `X'` which the rows `x + i` and the columns up to `m - x` see. -/
private theorem vanish (below : ∀ p q, p + q < m → X' p q = 0) (hxm : x ≤ m)
    (diag : ∀ i, 0 < i → i < b → X' (x + i) (m - (x + i)) = 0)
    (strip : ∀ i j, j < i → i < b → X' (x + i) (m - x - j) = 0) (hib : i < b)
    {p q : ℕ} (hp : p ≤ x + i) (hq : q ≤ m - x) (hne : p ≠ x ∨ q ≠ m - x) : X' p q = 0 := by
  rcases lt_trichotomy p x with h | rfl | h
  · exact below _ _ (by omega)
  · exact below _ _ (by omega)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h.le
  obtain ⟨j, hj⟩ : ∃ j, j = m - x - q := ⟨_, rfl⟩
  rcases lt_trichotomy j k with c | c | c
  · rw [show q = m - x - j by omega]
    exact strip k j c (by omega)
  · by_cases hm : x + k ≤ m
    · rcases Nat.lt_or_ge (x + k + q) m with d | d
      · exact below _ _ d
      rw [show q = m - (x + k) by omega]
      exact diag k (by omega) (by omega)
    · rw [show q = m - x - j by omega, c]
      have := diag k (by omega) (by omega)
      rwa [show m - (x + k) = m - x - k by omega] at this
  · exact below _ _ (by omega)

/-- **The column at `x + H`.**  `[X]_{x+i, x+H} = [X']_{x, x+H} [z^i] T^x` for `i < b`. -/
theorem undo_column (hT : constantCoeff T = 1) (below : ∀ p q, p + q < m → X' p q = 0)
    (hxm : x ≤ m) (diag : ∀ i, 0 < i → i < b → X' (x + i) (m - (x + i)) = 0)
    (strip : ∀ i j, j < i → i < b → X' (x + i) (m - x - j) = 0) (hib : i < b) :
    subst T X' (x + i) (m - x) = X' x (m - x) * coeff i (T ^ x) := by
  unfold SkewExistenceAyb.Slab.subst
  rw [sum_eq_single x, sum_eq_single (m - x)]
  · rw [coeff_phi_pow_self hT, mul_one, coeff_phi_pow (Nat.le_add_right x i),
      Nat.add_sub_cancel_left]
  · intro q hq hne
    rw [mem_range] at hq
    rw [vanish below hxm diag strip hib (Nat.le_add_right x i) (by omega) (Or.inr hne),
      zero_mul, zero_mul]
  · exact fun c => absurd (self_mem_range_succ _) c
  · intro p hp hne
    rw [mem_range] at hp
    refine sum_eq_zero fun q hq => ?_
    rw [mem_range] at hq
    rw [vanish below hxm diag strip hib (by omega) (by omega) (Or.inl hne), zero_mul, zero_mul]
  · exact fun c => absurd (mem_range.2 (by omega)) c

/-- **All later inputs vanish**: `[X]_{x+i, j} = 0` for `j > x + H`, `i < b`. -/
theorem undo_column_later (below : ∀ p q, p + q < m → X' p q = 0) (hxm : x ≤ m)
    (diag : ∀ i, 0 < i → i < b → X' (x + i) (m - (x + i)) = 0)
    (strip : ∀ i j, j < i → i < b → X' (x + i) (m - x - j) = 0) (hib : i < b) {q : ℕ}
    (hq : q < m - x) : subst T X' (x + i) q = 0 := by
  unfold SkewExistenceAyb.Slab.subst
  refine sum_eq_zero fun p hp => sum_eq_zero fun k hk => ?_
  rw [mem_range] at hp hk
  rw [vanish below hxm diag strip hib (by omega) (by omega) (Or.inr (by omega)), zero_mul,
    zero_mul]

end SkewExistenceAyb.Closeout
