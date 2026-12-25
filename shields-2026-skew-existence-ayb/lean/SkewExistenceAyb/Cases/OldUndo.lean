/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boundary.Pure

/-!
# Undoing a change of variable of order at least `b` (`subsec:higher-small`)

`eq:old-undo`: with `ψ = z (1 + ∑_{i ≥ b} λ_i z^i)`, on the totals `m + r + v`, `v < b`, `r < b`,
only the diagonal of total `m` is moved, and only one of its two exponents.
-/

namespace SkewExistenceAyb

open Finset
open PowerSeries (coeff X)

variable {K : Type*} [Field K]

/-- Below `2 b` a power of `1 + Λ` with `z^b ∣ Λ` is linear in `Λ`. -/
theorem coeff_one_add_pow_of_dvd {Λ : PowerSeries K} {b n : ℕ} (hΛ : X ^ b ∣ Λ) (n2 : n < 2 * b)
    (p : ℕ) : coeff n ((1 + Λ) ^ p) = (if n = 0 then 1 else 0) + (p : K) * coeff n Λ := by
  have sq : ∀ p : ℕ, Λ ^ 2 ∣ (1 + Λ) ^ p - 1 - (p : PowerSeries K) * Λ := by
    intro p
    induction p with
    | zero => simp
    | succ p ih =>
      have e : (1 + Λ) ^ (p + 1) - 1 - ((p + 1 : ℕ) : PowerSeries K) * Λ
          = ((1 + Λ) ^ p - 1 - (p : PowerSeries K) * Λ) * (1 + Λ)
            + (p : PowerSeries K) * Λ ^ 2 := by
        push_cast
        ring
      rw [e]
      exact dvd_add (ih.mul_right _) (dvd_mul_left _ _)
  have d : X ^ (2 * b) ∣ (1 + Λ) ^ p - 1 - (p : PowerSeries K) * Λ := by
    rw [mul_comm 2, pow_mul]
    exact (pow_dvd_pow_of_dvd hΛ 2).trans (sq p)
  have z := PowerSeries.X_pow_dvd_iff.1 d n n2
  rw [map_sub, map_sub, PowerSeries.coeff_one, ← map_natCast (PowerSeries.C (R := K)),
    PowerSeries.coeff_C_mul] at z
  linear_combination z

/-- The coefficients of the powers of `z (1 + Λ)` below `2 b`. -/
theorem powC_X_mul_one_add {Λ : PowerSeries K} {b i p : ℕ} (hΛ : X ^ b ∣ Λ) (pi : p ≤ i)
    (i2 : i - p < 2 * b) :
    powC (X * (1 + Λ)) i p = (if p = i then 1 else 0) + (p : K) * coeff (i - p) Λ := by
  rw [powC, mul_pow, PowerSeries.coeff_X_pow_mul', ite_eq_left pi,
    coeff_one_add_pow_of_dvd hΛ i2]
  congr 1
  exact ite_congr (propext (by omega)) (fun _ => rfl) fun _ => rfl

/-- **`eq:old-undo`**: let `M` be skew, vanish below the total `m` and strictly between `m` and
`m + r`, and `z^b ∣ Λ`, `0 < r < b`, `v < b`.  On the total `m + r + v` the substitution
`z (1 + Λ)` moves only the diagonal of total `m`:
`X_{IJ} = X'_{IJ} + λ_{r+v} ((m - I) a_I - (m - J) a_J)`. -/
theorem old_undo {M : ℕ → ℕ → K} {Λ : PowerSeries K} {m r v b I J : ℕ}
    (skew : ∀ i j, M i j = -M j i) (below : ∀ i j, i + j < m → M i j = 0)
    (gap : ∀ i j, m < i + j → i + j < m + r → M i j = 0) (hΛ : X ^ b ∣ Λ) (r0 : 0 < r)
    (rb : r < b) (vb : v < b) (tot : I + J = m + r + v) :
    substXY (X * (1 + Λ)) M I J = M I J + coeff (r + v) Λ *
      (((m - I : ℕ) : K) * (if I ≤ m then M I (m - I) else 0)
        - ((m - J : ℕ) : K) * (if J ≤ m then M J (m - J) else 0)) := by
  have low : ∀ n < b, coeff n Λ = 0 := PowerSeries.X_pow_dvd_iff.1 hΛ
  set l := coeff (r + v) Λ with hl
  have term : ∀ p ∈ range (I + 1), ∀ q ∈ range (J + 1),
      powC (X * (1 + Λ)) I p * powC (X * (1 + Λ)) J q * M p q
        = (if p = I then (if q = J then M I J else 0) else 0)
          + (if q = J then (if p + J = m then (p : K) * l * M p J else 0) else 0)
          + (if p = I then (if I + q = m then (q : K) * l * M I q else 0) else 0) := by
    intro p hp q hq
    rw [mem_range] at hp hq
    by_cases pq : p + q < m
    · rw [below p q pq, mul_zero]
      have e1 : (if p = I then (if q = J then M I J else 0) else 0) = 0 := by
        split_ifs <;> first | rfl | omega
      have e2 : (if q = J then (if p + J = m then (p : K) * l * M p J else 0) else 0) = 0 := by
        split_ifs <;> first | rfl | omega
      have e3 : (if p = I then (if I + q = m then (q : K) * l * M I q else 0) else 0) = 0 := by
        split_ifs <;> first | rfl | omega
      rw [e1, e2, e3, add_zero, add_zero]
    have short : (I - p) + (J - q) < 2 * b := by omega
    rw [powC_X_mul_one_add hΛ (by omega : p ≤ I) (by omega),
      powC_X_mul_one_add hΛ (by omega : q ≤ J) (by omega)]
    -- the two linear terms never both survive
    have quad : coeff (I - p) Λ * coeff (J - q) Λ = 0 := by
      by_cases h : I - p < b
      · rw [low _ h, zero_mul]
      · rw [low (J - q) (by omega), mul_zero]
    -- a linear term survives only on the diagonal of total `m`
    have one : ∀ n, n = I - p → q = J → (p : K) * coeff n Λ * M p J
        = if p + J = m then (p : K) * l * M p J else 0 := by
      intro n hn qJ
      split_ifs with h
      · rw [show n = r + v by omega]
      rcases lt_or_ge n b with c | c
      · rw [low n c, mul_zero, zero_mul]
      · rw [gap p J (by omega) (by omega), mul_zero]
    have two : ∀ n, n = J - q → p = I → (q : K) * coeff n Λ * M I q
        = if I + q = m then (q : K) * l * M I q else 0 := by
      intro n hn pI
      split_ifs with h
      · rw [show n = r + v by omega]
      rcases lt_or_ge n b with c | c
      · rw [low n c, mul_zero, zero_mul]
      · rw [gap I q (by omega) (by omega), mul_zero]
    have c0 : coeff 0 Λ = 0 := low 0 (by omega)
    by_cases hp' : p = I <;> by_cases hq' : q = J
    · simp [hp', hq', c0, show ¬I + J = m by omega]
    · rw [← two _ rfl hp']
      simp [hp', hq', c0]
    · rw [← one _ rfl hq']
      simp [hp', hq', c0]
    · simp only [ite_eq_right hp', ite_eq_right hq', zero_add, add_zero]
      linear_combination (p : K) * (q : K) * M p q * quad
  unfold substXY
  rw [sum_congr rfl fun p hp => sum_congr rfl fun q hq => term p hp q hq]
  simp only [sum_add_distrib]
  have s1 : ∑ p ∈ range (I + 1), ∑ q ∈ range (J + 1),
      (if p = I then (if q = J then M I J else 0) else 0) = M I J := by
    rw [sum_eq_single I, sum_eq_single J]
    · rw [ite_eq_left rfl, ite_eq_left rfl]
    · intro q _ h
      rw [ite_eq_left rfl, ite_eq_right h]
    · simp
    · intro p _ h
      exact sum_eq_zero fun q _ => ite_eq_right h
    · simp
  have s2 : ∑ p ∈ range (I + 1), ∑ q ∈ range (J + 1),
      (if q = J then (if p + J = m then (p : K) * l * M p J else 0) else 0)
        = -(l * (((m - J : ℕ) : K) * (if J ≤ m then M J (m - J) else 0))) := by
    rw [sum_congr rfl fun p _ => sum_ite_eq' (range (J + 1)) J
      (fun _ => if p + J = m then (p : K) * l * M p J else 0)]
    simp only [mem_range, Nat.lt_succ_self, ite_true]
    by_cases Jm : J ≤ m
    · rw [ite_eq_left Jm, sum_eq_single (m - J)]
      · rw [ite_eq_left (by omega), skew (m - J) J]
        ring
      · intro p _ h
        exact ite_eq_right (by omega)
      · intro h
        rw [mem_range] at h
        omega
    · rw [ite_eq_right Jm, mul_zero, mul_zero, neg_zero]
      exact sum_eq_zero fun p _ => ite_eq_right (by omega)
  have s3 : ∑ p ∈ range (I + 1), ∑ q ∈ range (J + 1),
      (if p = I then (if I + q = m then (q : K) * l * M I q else 0) else 0)
        = l * (((m - I : ℕ) : K) * (if I ≤ m then M I (m - I) else 0)) := by
    rw [sum_eq_single I]
    · simp only [ite_true]
      by_cases Im : I ≤ m
      · rw [ite_eq_left Im, sum_eq_single (m - I)]
        · rw [ite_eq_left (by omega)]
          ring
        · intro q _ h
          exact ite_eq_right (by omega)
        · intro h
          rw [mem_range] at h
          omega
      · rw [ite_eq_right Im, mul_zero, mul_zero]
        exact sum_eq_zero fun q _ => ite_eq_right (by omega)
    · intro p _ h
      exact sum_eq_zero fun q _ => ite_eq_right h
    · simp
  rw [s1, s2, s3]
  ring

/-- **The reaches from `η` down to zero are unchanged** (`subsec:higher-small`): below the order
`b` of the change there is no correction. -/
theorem old_undo_low {M : ℕ → ℕ → K} {Λ : PowerSeries K} {m r v b I J : ℕ}
    (skew : ∀ i j, M i j = -M j i) (below : ∀ i j, i + j < m → M i j = 0)
    (gap : ∀ i j, m < i + j → i + j < m + r → M i j = 0) (hΛ : X ^ b ∣ Λ) (r0 : 0 < r)
    (rv : r + v < b) (tot : I + J = m + r + v) :
    substXY (X * (1 + Λ)) M I J = M I J := by
  rw [old_undo skew below gap hΛ r0 (by omega) (by omega) tot,
    PowerSeries.X_pow_dvd_iff.1 hΛ _ rv, zero_mul, add_zero]

end SkewExistenceAyb
