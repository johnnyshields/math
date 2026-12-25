/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boundary.Euler
import SkewExistenceAyb.Closeout.StoppedLemma
import SkewExistenceAyb.Layers.NoDropRows

/-!
# `subsec:lag-row` at `s = p`: the whole rows from the two weights

At `s = p` the rows `s + i`, `0 < i < κ`, vanish by `lem:stopped-power` at two weights: the first
activation `a = D` with weight `T` and a second stopped head with weight `T ^ q`, `q ≥ 2`, force
`T = 1`, and then the rows `D + i` of the comparison vanish.  The two stopped heads are
hypotheses (`StoppedHead`).
-/

namespace SkewExistenceAyb.History

open Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb SkewExistenceAyb.Layers
open PowerSeries (coeff)

variable {F G : Diagram} {N : ℕ}

/-- A weak head of width `w` at `a`, with its true stop at `a + e` and weight `T` through `s`:
the hypotheses of `lem:stopped-power`. -/
structure StoppedHead (hF : IsConnectedSkew F) (hG : IsConnectedSkew G) (D a s : ℕ)
    (T : PowerSeries HField) : Prop where
  head : ∃ (w e : ℕ) (ℓ : ℕ+) (B : HField), (ℓ : ℕ) = a + w ∧ B ≠ 0 ∧
    (∀ k < a, coeff k (qS hF ℓ) = 0) ∧ (∀ k < a, coeff k (qS hG ℓ - qS hF ℓ) = 0) ∧
    (∀ i ≤ s, coeff (a + i) (qS hG ℓ - qS hF ℓ) = B * coeff i T) ∧
    s ≤ e ∧ w ≤ e ∧ e < D + w ∧ a + e < span F ∧ a + e < span G ∧
    heightB F (a - 1) = 1 ∧ heightB F (a + e) = 1 ∧
    (∑ i ∈ range (w + 1), gain F G (a + i) = 1) ∧
    ∀ i, w < i → i ≤ e → (a + i ∈ boundaryY F ↔ a + i ∈ boundaryY G) ∧
      (a + i ∈ boundaryX F ↔ a + i ∈ boundaryX G)

/-- **The two weights.**  With the lag `D`, the first head at `a = D` of weight `T` and a second
head of weight `T ^ q`, `q ≥ 2`, the weight is trivial through `s < D` and the rows `D + i`,
`0 < i ≤ s`, of the comparison vanish. -/
theorem rows_of_two_weights (h : Coequal F G N) {D a' s q : ℕ} (sD : s < D)
    (lag : ∀ k < D, uA h.right k = uA h.left k) (first : uA h.right D ≠ uA h.left D)
    (sF : s < span F) (T : PowerSeries HField) (T0 : coeff 0 T = 1) (q2 : 2 ≤ q)
    (one : StoppedHead h.left h.right D D s T)
    (two : StoppedHead h.left h.right D a' s (T ^ q)) :
    (∀ k, 0 < k → k ≤ s → coeff k T = 0) ∧
      ∀ i, 0 < i → i ≤ s → D + i ≤ N → ∀ b ≤ N, ent h.xM (D + i) b = 0 := by
  obtain ⟨w, e, ℓ, B, hℓ, hB, cut, low, series, hse, hwe, heD, hFe, hGe, before, stop, gains,
    literal⟩ := one.head
  obtain ⟨w', e', ℓ', B', hℓ', hB', cut', low', series', hse', hwe', heD', hFe', hGe', before',
    stop', gains', literal'⟩ := two.head
  have Tq0 : coeff 0 (T ^ q) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, T0, one_pow]
  obtain ⟨W, hW, hs, -, input, rows⟩ := Closeout.stopped_power_lemma h.left h.right D D w s e ℓ
    hℓ B T hB T0 sD lag cut low series hse hwe heD hFe hGe before stop gains literal
  obtain ⟨W', hW', hs', -, input', -⟩ := Closeout.stopped_power_lemma h.left h.right D a' w' s
    e' ℓ' hℓ' B' (T ^ q) hB' Tq0 sD lag cut' low' series' hse' hwe' heD' hFe' hGe' before' stop'
    gains' literal'
  have trivial : ∀ k, 0 < k → k ≤ s → coeff k T = 0 :=
    trivial_of_two_powers h.left hW hW' T T0 q s q2 sF (by omega) (by omega) input input'
  refine ⟨trivial, fun i i0 is iN => (h.row_eq_zero_iff iN (by omega)).2 ?_⟩
  set Q := uS h.right * (uS h.left)⁻¹ with hQ
  have u0 : ∀ {A : Diagram} (hA : IsConnectedSkew A), PowerSeries.constantCoeff (uS hA) = 1 :=
    fun hA => by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, uS, PowerSeries.coeff_mk, uA_zero]
  have l0 : PowerSeries.constantCoeff (uS h.left) ≠ 0 := by rw [u0]; exact one_ne_zero
  have Q0 : PowerSeries.constantCoeff Q ≠ 0 := by
    rw [hQ, map_mul, PowerSeries.constantCoeff_inv, u0, u0, inv_one, one_mul]
    exact one_ne_zero
  have prod : uS h.right = Q * uS h.left := by
    rw [hQ, mul_assoc, PowerSeries.inv_mul_cancel _ l0, mul_one]
  -- the coefficients of `Q - 1` below `D`, and on `(D, D + s]`
  have Qlow : ∀ k, 0 < k → k < D → coeff k Q = 0 := by
    have dv : (PowerSeries.X : PowerSeries HField) ^ D ∣ uS h.right - uS h.left := by
      refine PowerSeries.X_pow_dvd_iff.2 fun k hk => ?_
      rw [map_sub, uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk, lag k hk, sub_self]
    have : (PowerSeries.X : PowerSeries HField) ^ D ∣ Q - 1 := by
      have e : Q - 1 = (uS h.right - uS h.left) * (uS h.left)⁻¹ := by
        rw [sub_mul, PowerSeries.mul_inv_cancel _ l0, ← hQ]
      rw [e]
      exact dv.mul_right _
    intro k k0 kD
    have := PowerSeries.X_pow_dvd_iff.1 this k kD
    rwa [map_sub, PowerSeries.coeff_one, ite_eq_right (by omega), sub_zero] at this
  have Qhigh : ∀ j, 0 < j → j ≤ s → coeff (D + j) Q = 0 := fun j j0 js =>
    (rows rfl first trivial j j0 js).1
  -- the logarithmic derivative
  have zlogQ : zlog h.right = zlog h.left
      + PowerSeries.X * PowerSeries.derivative Q * Q⁻¹ := by
    unfold zlog
    rw [prod, PowerSeries.mul_inv_rev, Derivation.leibniz]
    simp only [smul_eq_mul]
    have a := PowerSeries.mul_inv_cancel Q Q0
    have b := PowerSeries.mul_inv_cancel (uS h.left) l0
    linear_combination (PowerSeries.X * PowerSeries.derivative (uS h.left) * (uS h.left)⁻¹) * a
      + (PowerSeries.X * PowerSeries.derivative Q * Q⁻¹) * b
  rw [zlogQ, map_add, add_eq_left, PowerSeries.coeff_mul]
  refine sum_eq_zero fun x hx => ?_
  obtain ⟨k, l⟩ := x
  rw [HasAntidiagonal.mem_antidiagonal] at hx
  have der : ∀ k, coeff k (PowerSeries.X * PowerSeries.derivative Q) = k * coeff k Q := by
    intro k
    cases k with
    | zero => simp
    | succ k =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, Nat.cast_add,
        Nat.cast_one, mul_comm]
  change coeff k (PowerSeries.X * PowerSeries.derivative Q) * coeff l Q⁻¹ = 0
  have hx : k + l = D + i := hx
  rw [der]
  rcases lt_trichotomy k D with c | c | c
  · rcases Nat.eq_zero_or_pos k with k0 | k0
    · rw [k0, Nat.cast_zero, zero_mul, zero_mul]
    · rw [Qlow k k0 c, mul_zero, zero_mul]
  · -- the inverse has no coefficient at `0 < l = i < D`
    have inv : coeff l Q⁻¹ = 0 := by
      have dv : (PowerSeries.X : PowerSeries HField) ^ D ∣ Q⁻¹ - 1 := by
        have d1 : (PowerSeries.X : PowerSeries HField) ^ D ∣ Q - 1 := by
          refine PowerSeries.X_pow_dvd_iff.2 fun j hj => ?_
          rw [map_sub, PowerSeries.coeff_one]
          split_ifs with j0
          · have : PowerSeries.constantCoeff Q = 1 := by
              rw [hQ, map_mul, PowerSeries.constantCoeff_inv, u0, u0, inv_one, one_mul]
            rw [j0, PowerSeries.coeff_zero_eq_constantCoeff_apply, this, sub_self]
          · rw [Qlow j (by omega) hj, sub_zero]
        have e : Q⁻¹ - 1 = -((Q - 1) * Q⁻¹) := by
          rw [sub_mul, PowerSeries.mul_inv_cancel _ Q0, one_mul, neg_sub]
        rw [e]
        exact (d1.mul_right _).neg_right
      have := PowerSeries.X_pow_dvd_iff.1 dv l (by omega)
      rwa [map_sub, PowerSeries.coeff_one, ite_eq_right (by omega), sub_zero] at this
    rw [inv, mul_zero]
  · obtain ⟨j, rfl⟩ : ∃ j, k = D + j := ⟨k - D, by omega⟩
    rw [Qhigh j (by omega) (by omega), mul_zero, zero_mul]

end SkewExistenceAyb.History
