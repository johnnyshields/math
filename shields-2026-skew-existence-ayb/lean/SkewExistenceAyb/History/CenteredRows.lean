/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boundary.Euler
import SkewExistenceAyb.History.FirstRows
import Mathlib.RingTheory.PowerSeries.Expand

/-!
# `subsec:lag-row`: the rows before the first counted cost, centered case

The physical rows `s + i`, `0 < i < f`, vanish by the log identity when the ratio of the two
inputs is a series in `z ^ f`, `f ∣ s`.  Then, in increasing order, the normalized row `s + i` is
the fresh coefficient times `s` times the lag row, and the marker kills this coefficient.
-/

namespace SkewExistenceAyb.History

open Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb SkewExistenceAyb.Induction
open PowerSeries (coeff constantCoeff)

variable {F G : Diagram} {N : ℕ}

/-- The first coefficient of `φ ^ s` past a flat stretch. -/
theorem powC_first {φ : PowerSeries HField} (h0 : constantCoeff φ = 0) (h1 : coeff 1 φ = 1)
    {i s : ℕ} (i0 : 0 < i) (flat : ∀ t, 2 ≤ t → t ≤ i → coeff t φ = 0) :
    powC φ (s + i) s = s * coeff (i + 1) φ := by
  obtain ⟨v, hv⟩ := PowerSeries.X_dvd_iff.2 h0
  have coeffv : ∀ k, coeff k v = coeff (k + 1) φ := fun k => by
    rw [hv, PowerSeries.coeff_succ_X_mul]
  have low : PowerSeries.X ^ i ∣ v - 1 := by
    refine PowerSeries.X_pow_dvd_iff.2 fun j hj => ?_
    rw [map_sub, PowerSeries.coeff_one, coeffv]
    split_ifs with e
    · rw [e, h1, sub_self]
    · rw [flat _ (by omega) (by omega), sub_zero]
  have sq : ∀ n : ℕ, PowerSeries.X ^ (i + 1) ∣ v ^ n - 1 - (n : PowerSeries HField) * (v - 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have e : v ^ (n + 1) - 1 - ((n + 1 : ℕ) : PowerSeries HField) * (v - 1)
          = (v ^ n - 1 - (n : PowerSeries HField) * (v - 1)) * v
            + (n : PowerSeries HField) * ((v - 1) * (v - 1)) := by
        rw [Nat.cast_add, Nat.cast_one, pow_succ]
        ring
      rw [e]
      refine dvd_add (ih.mul_right _) (Dvd.dvd.mul_left ?_ _)
      have := mul_dvd_mul low low
      rw [← pow_add] at this
      exact (pow_dvd_pow _ (by omega)).trans this
  have key := PowerSeries.X_pow_dvd_iff.1 (sq s) i (by omega)
  rw [map_sub, sub_eq_zero, map_sub, PowerSeries.coeff_one, ite_eq_right (by omega), sub_zero,
    ← map_natCast (PowerSeries.C (R := HField)), PowerSeries.coeff_C_mul, map_sub,
    PowerSeries.coeff_one, ite_eq_right (by omega), sub_zero, coeffv] at key
  rw [powC, hv, mul_pow, PowerSeries.coeff_X_pow_mul', ite_eq_left (by omega),
    Nat.add_sub_cancel_left, key, ← hv]

/-- **The normalized rows from the physical rows.**  If the physical rows `s + i`, `0 < i < b`,
vanish, then in increasing order the normalized row `s + i` is a multiple of the lag row, the
marker at the counted site `R - 1` kills the fresh coefficient, and the row vanishes. -/
theorem rows_of_physical_rows (h : Coequal F G N) {R s γ κ b : ℕ} (large : 3 ≤ R) (γs : γ < s)
    (NR : N = R * s + γ) (bκ : b ≤ κ) (κs : κ ≤ s)
    (low : ∀ i < s, uA h.left i = uA h.right i)
    {Ψ : PowerSeries HField} (h0 : constantCoeff Ψ = 0) (h1 : coeff 1 Ψ = 1)
    {X : ℕ → ℕ → HField} (hX : ∀ a c, X a c = substXY Ψ (ent h.xM) a c)
    (grid : ∀ a c, a + c ≤ N → X a c ≠ 0 → s ∣ a ∧ s ∣ c)
    (input : X s ((R - 1) * s) ≠ 0)
    (counted : ∀ i, γ < i → i < κ → X (s + i) ((R - 1) * s) = 0)
    (physical : ∀ i, 0 < i → i < b → ∀ a ≤ N, ent h.xM (s + i) a = 0) :
    ∀ i, 0 < i → i < b → coeff (i + 1) Ψ = 0 ∧ ∀ a ≤ N, X (s + i) a = 0 := by
  obtain ⟨M, rfl⟩ : ∃ M, R = M + 1 := ⟨R - 1, by omega⟩
  rw [Nat.add_sub_cancel] at input counted
  have Ms : 2 * s ≤ M * s := Nat.mul_le_mul_right s (by omega)
  have NR' : N = M * s + s + γ := by rw [NR, add_mul, one_mul]
  have s0 : 0 < s := by omega
  have lagRows : ∀ p < s, ∀ q, ent h.xM p q = 0 := by
    intro p ps q
    by_cases qN : q ≤ N
    · exact Coefficient.rows_below_lag h s0 low ps (by omega) q qN
    · exact dite_eq_right (by omega)
  have lagRow : ∀ c, X s c = ∑ q ∈ range (c + 1), powC Ψ c q * ent h.xM s q := by
    intro c
    rw [hX]
    exact substXY_row (T := 1) h0 h1 (fun t t2 t1 => absurd (t2.trans t1) (by omega))
      fun p pa _ q _ => lagRows p pa q
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro i0 ib
    have flat : ∀ t, 2 ≤ t → t ≤ i → coeff t Ψ = 0 := fun t t2 ti => by
      have := (ih (t - 1) (by omega) (by omega) (by omega)).1
      rwa [show t - 1 + 1 = t by omega] at this
    have row : ∀ c ≤ N, X (s + i) c = powC Ψ (s + i) s * X s c := by
      intro c cN
      rw [hX (s + i), lagRow]
      unfold substXY
      rw [sum_eq_single s]
      · rw [mul_sum]
        exact sum_congr rfl fun q _ => by ring
      · intro p hp ps
        have := mem_range.1 hp
        refine sum_eq_zero fun q hq => ?_
        have := mem_range.1 hq
        rcases Nat.lt_or_gt_of_ne ps with c' | c'
        · rw [lagRows p c', mul_zero]
        rcases (show p ≤ s + i by omega).lt_or_eq with d | rfl
        · rw [powC_eq_zero_of_flat h0 h1 flat d (by omega), zero_mul, zero_mul]
        · rw [physical i i0 ib q (by omega), mul_zero]
      · exact fun c' => absurd (mem_range.2 (by omega)) c'
    have marker : X (s + i) (M * s) = 0 := by
      rcases le_or_gt i γ with iγ | γi
      · by_contra nz
        have d := (grid _ _ (by omega) nz).1
        exact Nat.not_dvd_of_pos_of_lt i0 (by omega) ((Nat.dvd_add_right dvd_rfl).1 d)
      · exact counted i γi (by omega)
    have zero : powC Ψ (s + i) s = 0 := by
      rw [row _ (by omega)] at marker
      exact (mul_eq_zero.1 marker).resolve_right input
    refine ⟨?_, fun c cN => by rw [row c cN, zero, zero_mul]⟩
    rw [powC_first h0 h1 i0 flat] at zero
    exact (mul_eq_zero.1 zero).resolve_left (Nat.cast_ne_zero.2 s0.ne')

/-- **The log identity.**  If the ratio of two inputs agrees below `b` with a series in `z ^ f`,
their logarithmic derivatives agree below `b` off `f ℤ`. -/
theorem zlog_coeff_of_ratio {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    {f b : ℕ} (f0 : f ≠ 0) (S : PowerSeries HField)
    (ratio : ∀ k < b, coeff k (uS hB * (uS hA)⁻¹) = coeff k (PowerSeries.expand f f0 S))
    {n : ℕ} (nb : n < b) (nf : ¬f ∣ n) : coeff n (zlog hB) = coeff n (zlog hA) := by
  set Q := uS hB * (uS hA)⁻¹ with hQ
  have u0 : ∀ {A : Diagram} (hA : IsConnectedSkew A), constantCoeff (uS hA) = 1 :=
    fun hA => by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, uS, PowerSeries.coeff_mk, uA_zero]
  have l0 : constantCoeff (uS hA) ≠ 0 := by rw [u0]; exact one_ne_zero
  have Q1 : constantCoeff Q = 1 := by
    rw [hQ, map_mul, PowerSeries.constantCoeff_inv, u0, u0, inv_one, one_mul]
  have Q0 : constantCoeff Q ≠ 0 := by rw [Q1]; exact one_ne_zero
  have prod : uS hB = Q * uS hA := by
    rw [hQ, mul_assoc, PowerSeries.inv_mul_cancel _ l0, mul_one]
  have zlogQ : zlog hB = zlog hA
      + PowerSeries.X * PowerSeries.derivative Q * Q⁻¹ := by
    unfold zlog
    rw [prod, PowerSeries.mul_inv_rev, Derivation.leibniz]
    simp only [smul_eq_mul]
    have a := PowerSeries.mul_inv_cancel Q Q0
    have b := PowerSeries.mul_inv_cancel (uS hA) l0
    linear_combination (PowerSeries.X * PowerSeries.derivative (uS hA) * (uS hA)⁻¹) * a
      + (PowerSeries.X * PowerSeries.derivative Q * Q⁻¹) * b
  set L := PowerSeries.X * PowerSeries.derivative Q * Q⁻¹ with hL
  have LQ : L * Q = PowerSeries.X * PowerSeries.derivative Q := by
    rw [hL, mul_assoc, PowerSeries.inv_mul_cancel _ Q0, mul_one]
  have off : ∀ k < b, ¬f ∣ k → coeff k Q = 0 := fun k ks nd => by
    rw [ratio k ks, PowerSeries.coeff_expand_of_not_dvd f f0 S nd]
  have der : ∀ k, coeff k (PowerSeries.X * PowerSeries.derivative Q) = k * coeff k Q := by
    intro k
    cases k with
    | zero => simp
    | succ k =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, Nat.cast_add,
        Nat.cast_one, mul_comm]
  have zero : ∀ k < b, ¬f ∣ k → coeff k L = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro ks nd
      have e := congrArg (coeff k) LQ
      rw [der, off k ks nd, mul_zero, PowerSeries.coeff_mul, sum_eq_single (k, 0)] at e
      · rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply, Q1, mul_one] at e
      · rintro ⟨x, y⟩ hxy hne
        rw [HasAntidiagonal.mem_antidiagonal] at hxy
        have hxy : x + y = k := hxy
        have y0 : y ≠ 0 := fun c => hne (by rw [c, show x = k by omega])
        by_cases d : f ∣ x
        · have : ¬f ∣ y := fun dy => nd (hxy ▸ Nat.dvd_add d dy)
          rw [off y (by omega) this, mul_zero]
        · rw [ih x (by omega) (by omega) d, zero_mul]
      · exact fun c => absurd (HasAntidiagonal.mem_antidiagonal.2 (Nat.add_zero k)) c
  rw [zlogQ, map_add, add_eq_left]
  exact zero _ nb nf

/-- **The physical rows from the log identity.**  If the ratio of the two inputs agrees below
`s + f` with a series in `z ^ f`, `f ∣ s`, the physical rows `s + i`, `0 < i < f`, vanish. -/
theorem physical_rows_of_ratio (h : Coequal F G N) {s f : ℕ} (f0 : f ≠ 0) (fs : f ∣ s)
    (S : PowerSeries HField)
    (ratio : ∀ k < s + f, coeff k (uS h.right * (uS h.left)⁻¹)
      = coeff k (PowerSeries.expand f f0 S)) :
    ∀ i, 0 < i → i < f → s + i ≤ N → ∀ a ≤ N, ent h.xM (s + i) a = 0 := by
  intro i i0 i_f iN
  refine (h.row_eq_zero_iff iN (by omega)).2 ?_
  exact zlog_coeff_of_ratio h.left h.right f0 S ratio (by omega) fun d =>
    Nat.not_dvd_of_pos_of_lt i0 i_f ((Nat.dvd_add_right fs).1 d)

/-- **The rows before the first counted cost, centered case**: the whole normalized rows `s + i`
vanish for `0 < i < min κ f`, and the substitution is the identity through `min κ f`. -/
theorem first_rows_vanish_centered (h : Coequal F G N) {R s γ κ f : ℕ} (large : 3 ≤ R)
    (γs : γ < s) (NR : N = R * s + γ) (κs : κ ≤ s)
    (low : ∀ i < s, uA h.left i = uA h.right i) (f0 : f ≠ 0) (fs : f ∣ s)
    (S : PowerSeries HField)
    (ratio : ∀ k < s + f, coeff k (uS h.right * (uS h.left)⁻¹)
      = coeff k (PowerSeries.expand f f0 S))
    {Ψ : PowerSeries HField} (h0 : constantCoeff Ψ = 0) (h1 : coeff 1 Ψ = 1)
    {X : ℕ → ℕ → HField} (hX : ∀ a c, X a c = substXY Ψ (ent h.xM) a c)
    (grid : ∀ a c, a + c ≤ N → X a c ≠ 0 → s ∣ a ∧ s ∣ c)
    (input : X s ((R - 1) * s) ≠ 0)
    (counted : ∀ i, γ < i → i < κ → X (s + i) ((R - 1) * s) = 0) :
    ∀ i, 0 < i → i < min κ f → coeff (i + 1) Ψ = 0 ∧ ∀ a ≤ N, X (s + i) a = 0 := by
  refine rows_of_physical_rows h large γs NR (min_le_left κ f) κs low h0 h1 hX grid input counted
    fun i i0 ib a aN => ?_
  have Rs : 3 * s ≤ R * s := Nat.mul_le_mul_right s large
  exact physical_rows_of_ratio h f0 fs S ratio i i0 (by omega) (by omega) a aN

end SkewExistenceAyb.History
