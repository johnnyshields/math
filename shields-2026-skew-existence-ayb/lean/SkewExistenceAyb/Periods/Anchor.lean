/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boundary.Pure

/-!
# The first anchor

The normalization `eq:fixed-first-anchor`: by changing the common variable one order at a time,
in increasing order, the fresh coefficient `X'_{m-Q,Q+o}` is made equal to the leading partner
`X'_{m,o}` at every order `o` of a finite set.
-/

namespace SkewExistenceAyb

open Finset
open PowerSeries (coeff X C)

variable {K : Type*} [Field K]

/-- Entries of total at most `m + k` depend only on the coefficients of `φ` through `k + 1`. -/
theorem substXY_congr {φ ψ : PowerSeries K} (hφ : PowerSeries.constantCoeff φ = 0)
    (hψ : PowerSeries.constantCoeff ψ = 0) {k : ℕ} (h : ∀ c ≤ k + 1, coeff c φ = coeff c ψ)
    {M : ℕ → ℕ → K} {m : ℕ} (hM : ∀ i j, i + j < m → M i j = 0) {i j : ℕ}
    (hij : i + j ≤ m + k) : substXY φ M i j = substXY ψ M i j := by
  obtain ⟨u, hu⟩ := PowerSeries.X_dvd_iff.mpr hφ
  obtain ⟨v, hv⟩ := PowerSeries.X_dvd_iff.mpr hψ
  have duv : (X : PowerSeries K) ^ (k + 1) ∣ u - v := by
    refine PowerSeries.X_pow_dvd_iff.mpr fun c hc => ?_
    have e := h (c + 1) (by omega)
    rw [hu, hv, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul] at e
    rw [map_sub, e, sub_self]
  have pow : ∀ i p : ℕ, p ≤ i → i - p ≤ k → powC φ i p = powC ψ i p := by
    intro i p hp hk
    have d := PowerSeries.X_pow_dvd_iff.mp (duv.trans (sub_dvd_pow_sub_pow u v p))
      (i - p) (by omega)
    rw [map_sub, sub_eq_zero] at d
    rw [powC, powC, hu, hv, mul_pow, mul_pow, PowerSeries.coeff_X_pow_mul',
      PowerSeries.coeff_X_pow_mul', ite_eq_left hp, ite_eq_left hp, d]
  unfold substXY
  refine sum_congr rfl fun p hp => sum_congr rfl fun q hq => ?_
  have := mem_range.1 hp
  have := mem_range.1 hq
  by_cases hpq : p + q < m
  · rw [hM p q hpq, mul_zero, mul_zero]
  rw [pow i p (by omega) (by omega), pow j q (by omega) (by omega)]

/-- **`eq:fixed-first-anchor`.**  Let `X` vanish below the total `m` and `X_{m-Q,Q} ≠ 0`, `Q > 0`.
At the orders `o` of a finite set, suppose neither other first source is present:
`X_{m-Q-o, Q+o} = 0` and `X_{m-o, o} = 0`.  Then a change of variable, altering only the
coefficients `o + 1`, gives `X'_{m-Q, Q+o} = X'_{m, o}` at all these orders. -/
theorem exists_anchor [CharZero K] {M : ℕ → ℕ → K} {m Q : ℕ} (hQ0 : 0 < Q) (hQ : Q ≤ m)
    (hM : ∀ i j, i + j < m → M i j = 0) (lead : M (m - Q) Q ≠ 0) {φ : PowerSeries K}
    (hφ : PowerSeries.constantCoeff φ = 0) (hφ1 : coeff 1 φ = 1) (O : Finset ℕ)
    (pos : ∀ o ∈ O, 1 ≤ o) (first : ∀ o ∈ O, o ≤ m - Q → M (m - Q - o) (Q + o) = 0)
    (partner : ∀ o ∈ O, o ≤ m → M (m - o) o = 0) :
    ∃ ψ : PowerSeries K, PowerSeries.constantCoeff ψ = 0 ∧ coeff 1 ψ = 1 ∧
      (∀ c, (∀ o ∈ O, c ≠ o + 1) → coeff c ψ = coeff c φ) ∧
      ∀ o ∈ O, substXY ψ M (m - Q) (Q + o) = substXY ψ M m o := by
  induction O using Finset.induction_on_max with
  | empty => exact ⟨φ, hφ, hφ1, fun _ _ => rfl, by simp⟩
  | insert o s lt ih =>
    obtain ⟨ψ, h0, h1, keep, eqs⟩ := ih (fun a ha => pos a (mem_insert_of_mem ha))
      (fun a ha => first a (mem_insert_of_mem ha)) (fun a ha => partner a (mem_insert_of_mem ha))
    have ho : 1 ≤ o := pos o (mem_insert_self _ _)
    set δ : K := (substXY ψ M m o - substXY ψ M (m - Q) (Q + o)) / (Q * M (m - Q) Q) with hδ
    set ψ' : PowerSeries K := ψ + C δ * X ^ (o + 1) with hψ'
    have coeff' : ∀ c, coeff c ψ' = coeff c ψ + if c = o + 1 then δ else 0 := by
      intro c
      rw [hψ', map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, mul_ite, mul_one,
        mul_zero]
    have low : ∀ c ≤ o, coeff c ψ' = coeff c ψ := fun c hc => by
      rw [coeff', ite_eq_right (by omega), add_zero]
    have h0' : PowerSeries.constantCoeff ψ' = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, low 0 (by omega),
        PowerSeries.coeff_zero_eq_constantCoeff_apply, h0]
    have h1' : coeff 1 ψ' = 1 := by rw [low 1 ho, h1]
    have top : coeff (o + 1) ψ' = coeff (o + 1) ψ + δ := by rw [coeff', ite_eq_left rfl]
    have f1 := substXY_fresh h0' h0 h1' h1 ho low top hQ hM (first o (mem_insert_self _ _))
    have f2 := substXY_fresh h0' h0 h1' h1 ho low top (M := M) (m := m) (Q := 0)
      (Nat.zero_le _) hM (fun h => by
        rw [Nat.sub_zero] at h ⊢
        rw [Nat.zero_add]
        exact partner o (mem_insert_self _ _) h)
    rw [Nat.cast_zero, mul_zero, zero_mul, Nat.sub_zero, Nat.zero_add, sub_eq_zero] at f2
    have hQM : (Q : K) * M (m - Q) Q ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.2 hQ0.ne') lead
    refine ⟨ψ', h0', h1', fun c hc => ?_, fun a ha => ?_⟩
    · rw [coeff', ite_eq_right (hc o (mem_insert_self _ _)), add_zero]
      exact keep c fun a ha => hc a (mem_insert_of_mem ha)
    rcases mem_insert.1 ha with rfl | ha
    · rw [f2, eq_add_of_sub_eq f1, mul_assoc, hδ, div_mul_cancel₀ _ hQM, sub_add_cancel]
    · have hao := lt a ha
      have c : ∀ c ≤ a + 1, coeff c ψ' = coeff c ψ := fun c hc => low c (by omega)
      rw [substXY_congr h0' h0 c hM (i := m - Q) (j := Q + a) (by omega),
        substXY_congr h0' h0 c hM (i := m) (j := a) le_rfl]
      exact eqs a ha

end SkewExistenceAyb
