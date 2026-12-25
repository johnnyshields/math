/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boundary.Polarization
import SkewExistenceAyb.Boundary.Letters
import SkewExistenceAyb.Boundary.Ordered

/-!
# The stopped power

`lem:stopped-power`.  Differentiating the two signal pairs of a comparison in `h_{a+w}`,
subtracting and dividing by `B z^a` gives a solution of the homogeneous system of the union word,
so that proper uniqueness identifies it with the input of that word.

The word `W` is the union of the two weak heads with the common continuation through the true
stop, capped by a fall.  The properties of the stop which the proof uses are stated on it: its
tests are tests of both words and its inputs contain the inputs of either word, both at offset
`a`.
-/

namespace SkewExistenceAyb.Layers

open SkewGluing SkewRestorationClock.Words Matrix
open PowerSeries (coeff X)

/-- The word `W` of span `N'` sits at offset `a` in the comparison of `F` and `G`: every test of
`W` below its span is a proper test of both words, and every input of either word met before the
span of `W` is an input of `W`. -/
structure Stopped (F G W : Diagram) (a : ℕ) : Prop where
  test : ∀ k ∈ boundaryX W, k ≠ span W →
    (a + k ∈ boundaryX F ∧ a + k ≠ span F) ∧ (a + k ∈ boundaryX G ∧ a + k ≠ span G)
  input : ∀ k < span W, a + k ∈ boundaryY F ∨ a + k ∈ boundaryY G → k ∈ boundaryY W

/-- Proper uniqueness through the stop: a list with unit head, supported on the inputs of `W`
and annihilated by its tests, is the input of `W` below its span. -/
theorem eq_uA_below {W : Diagram} (hW : IsConnectedSkew W) (q : ℕ → HField) (h0 : q 0 = 1)
    (supp : ∀ k < span W, k ∉ boundaryY W → q k = 0)
    (test : ∀ k ∈ boundaryX W, k ≠ span W → heat q k = 0) (k : ℕ) (hk : k < span W) :
    uA hW k = q k := by
  set q' : ℕ → HField := fun j => if j < span W then q j else 0 with hq'
  have heq : ∀ m < span W, heat q' m = heat q m := by
    intro m hm
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    simp only [hq']
    rw [if_pos (by omega)]
  have input : IsInput W q' := by
    refine ⟨fun j hj => ?_, ?_, fun m hm hne => ?_⟩
    · simp only [hq']
      split_ifs with h
      · exact supp j h hj
      · rfl
    · simp only [hq']
      rw [if_pos (by omega), h0]
    · have : m < span W := by
        obtain ⟨S⟩ := nonempty_seats hW
        obtain ⟨i, hi⟩ := S.mem_boundaryX.1 hm
        have := S.x_le i
        omega
      rw [heq m this]
      exact test m hm hne
  rw [← eq_uA hW input]
  simp only [hq']
  rw [if_pos hk]

theorem coeff_mul_eq_zero_below {f g : PowerSeries HField} {a b : ℕ}
    (hf : ∀ k < a, coeff k f = 0) (hg : ∀ k < b, coeff k g = 0) :
    ∀ k < a + b, coeff k (f * g) = 0 := by
  have h1 := PowerSeries.X_pow_dvd_iff.2 hf
  have h2 := PowerSeries.X_pow_dvd_iff.2 hg
  have := mul_dvd_mul h1 h2
  rw [← pow_add] at this
  exact PowerSeries.X_pow_dvd_iff.1 this

/-- The coefficient of a series vanishing below `a` against any series. -/
theorem coeff_mul_shift (f g : PowerSeries HField) (a k : ℕ) (hg : ∀ j < a, coeff j g = 0) :
    coeff (a + k) (f * g) = coeff k (f * PowerSeries.mk fun j => coeff (a + j) g) := by
  obtain ⟨g', rfl⟩ := PowerSeries.X_pow_dvd_iff.2 hg
  have : (PowerSeries.mk fun j => coeff (a + j) (X ^ a * g')) = g' := by
    ext j
    rw [PowerSeries.coeff_mk, add_comm, PowerSeries.coeff_X_pow_mul]
  rw [this, mul_left_comm, add_comm, PowerSeries.coeff_X_pow_mul]

variable {F G W : Diagram} (hF : IsConnectedSkew F) (hG : IsConnectedSkew G)
  (hW : IsConnectedSkew W)

/-- The output series of a connected word is `H U`, and its proper tests vanish. -/
theorem coeff_heat_test {A : Diagram} (hA : IsConnectedSkew A) {m : ℕ} (hm : m ∈ boundaryX A)
    (hne : m ≠ span A) : coeff m (hS * uS hA) = 0 := by
  rw [coeff_hS_mul_uS]
  exact vA_test hA hm hne

/-- The derivative of a proper test. -/
theorem coeff_deriv_test {A : Diagram} (hA : IsConnectedSkew A) (ℓ : ℕ+) {m : ℕ}
    (hm : m ∈ boundaryX A) (hne : m ≠ span A) :
    coeff m (hS * dS ℓ (uS hA)) = -coeff m (X ^ (ℓ : ℕ) * uS hA) := by
  have h : coeff m (dS ℓ (hS * uS hA)) = 0 := by
    rw [dS, PowerSeries.coeff_mk, coeff_heat_test hA hm hne, dh_zero]
  rw [dS_mul, dS_hS, map_add] at h
  linear_combination h

theorem uS_ne_zero {A : Diagram} (hA : IsConnectedSkew A) :
    PowerSeries.constantCoeff (uS hA) ≠ 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, uS, PowerSeries.coeff_mk, uA_zero]
  exact one_ne_zero

theorem dS_coeff_eq_zero (ℓ : ℕ+) {A : Diagram} (hA : IsConnectedSkew A) {m : ℕ}
    (h : m ∉ boundaryY A) : coeff m (dS ℓ (uS hA)) = 0 := by
  rw [dS, PowerSeries.coeff_mk, uS, PowerSeries.coeff_mk, (isInput_uA hA).support m h, dh_zero]

/-- The difference of the derivatives of the two inputs, shifted by `a` and divided by `B`:
a solution of the homogeneous system with unit head, equal to `T U_F` through `s`. -/
theorem deriv_solution (D a w s : ℕ) (ℓ : ℕ+) (hℓ : (ℓ : ℕ) = a + w) (B : HField)
    (T : PowerSeries HField) (hB : B ≠ 0) (hT : coeff 0 T = 1) (hsD : s < D)
    (lag : ∀ k < D, uA hG k = uA hF k)
    (cut : ∀ k < a, coeff k (qS hF ℓ) = 0)
    (low : ∀ k < a, coeff k (qS hG ℓ - qS hF ℓ) = 0)
    (series : ∀ i ≤ s, coeff (a + i) (qS hG ℓ - qS hF ℓ) = B * coeff i T) :
    ∃ q : ℕ → HField, q 0 = 1 ∧ (∀ k ≤ s, q k = coeff k (T * uS hF)) ∧
      (∀ j, a + j ∉ boundaryY F → a + j ∉ boundaryY G → q j = 0) ∧
      (∀ m < D + w, a + m ∈ boundaryX F → a + m ≠ span F → a + m ∈ boundaryX G →
        a + m ≠ span G → heat q m = 0) := by
  set Δ := qS hG ℓ - qS hF ℓ with hΔ
  set d := dS ℓ (uS hG) - dS ℓ (uS hF) with hd
  have lagS : ∀ j < D, coeff j (uS hG - uS hF) = 0 := fun j hj => by
    rw [map_sub, uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk, lag j hj, sub_self]
  -- the difference of the derivatives
  have split : d = uS hF * Δ + (uS hG - uS hF) * (qS hF ℓ + Δ) := by
    have eF : qS hF ℓ * uS hF = dS ℓ (uS hF) := by
      rw [qS, mul_assoc, PowerSeries.inv_mul_cancel _ (uS_ne_zero hF), mul_one]
    have eG : qS hG ℓ * uS hG = dS ℓ (uS hG) := by
      rw [qS, mul_assoc, PowerSeries.inv_mul_cancel _ (uS_ne_zero hG), mul_one]
    rw [hd, hΔ]
    linear_combination -eG + eF
  have second : ∀ j < D + a, coeff j ((uS hG - uS hF) * (qS hF ℓ + Δ)) = 0 :=
    coeff_mul_eq_zero_below lagS fun j hj => by rw [map_add, cut j hj, low j hj, add_zero]
  have dlow : ∀ j < a, coeff j d = 0 := by
    intro j hj
    rw [split, map_add, second j (by omega), add_zero]
    have := coeff_mul_eq_zero_below (a := 0) (b := a) (f := uS hF) (g := Δ)
      (fun _ h => absurd h (by omega)) low
    exact this j (by omega)
  have value : ∀ i ≤ s, coeff (a + i) d = B * coeff i (T * uS hF) := by
    intro i hi
    rw [split, map_add, second (a + i) (by omega), add_zero,
      coeff_mul_shift (uS hF) Δ a i low, mul_comm T, ← PowerSeries.coeff_C_mul,
      ← mul_assoc, mul_comm (PowerSeries.C B), mul_assoc, PowerSeries.coeff_mul,
      PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [PowerSeries.coeff_mk, series p.2 (by omega), PowerSeries.coeff_C_mul]
  set q : ℕ → HField := fun j => coeff (a + j) d / B with hq
  have h0 : q 0 = 1 := by
    simp only [hq]
    rw [value 0 (by omega), PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hT, one_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, uS, PowerSeries.coeff_mk, uA_zero, mul_one,
      div_self hB]
  refine ⟨q, h0, fun k hk => ?_, fun j h1 h2 => ?_, fun m hm hmF hneF hmG hneG => ?_⟩
  · simp only [hq]
    rw [value k hk, mul_div_cancel_left₀ _ hB]
  · simp only [hq, hd]
    rw [map_sub, dS_coeff_eq_zero ℓ hG h2, dS_coeff_eq_zero ℓ hF h1, sub_zero, zero_div]
  have hz : coeff (a + m) (hS * d) = 0 := by
    rw [hd, mul_sub, map_sub, coeff_deriv_test hG ℓ hmG hneG, coeff_deriv_test hF ℓ hmF hneF]
    have : coeff (a + m) (X ^ (ℓ : ℕ) * (uS hG - uS hF)) = 0 := by
      have hX : ∀ j < a + w, coeff j (X ^ (ℓ : ℕ) : PowerSeries HField) = 0 := fun j hj => by
        rw [PowerSeries.coeff_X_pow, if_neg (by omega)]
      exact coeff_mul_eq_zero_below hX lagS _ (by omega)
    rw [mul_sub, map_sub] at this
    linear_combination -this
  rw [coeff_mul_shift hS d a m dlow] at hz
  have e : heat q m = coeff m (hS * PowerSeries.mk fun j => coeff (a + j) d) / B := by
    rw [mul_comm, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, heat,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hq, hS, PowerSeries.coeff_mk]
    ring
  rw [e, hz, zero_div]


include hW in
/-- **`lem:stopped-power`.**  Let `D` be the lag, `ℓ = a + w`, and let the logarithmic derivative
of the ratio in `h_ℓ` be `B z^a T` through relative order `s < D`, the earlier inputs of `F` not
responding.  Then the input of the stopped union `W` is `T U_F` through `s`. -/
theorem stopped_power (D a w s : ℕ) (ℓ : ℕ+) (hℓ : (ℓ : ℕ) = a + w) (B : HField)
    (T : PowerSeries HField) (hB : B ≠ 0) (hT : coeff 0 T = 1) (hsD : s < D)
    (lag : ∀ k < D, uA hG k = uA hF k)
    (cut : ∀ k < a, coeff k (qS hF ℓ) = 0)
    (low : ∀ k < a, coeff k (qS hG ℓ - qS hF ℓ) = 0)
    (series : ∀ i ≤ s, coeff (a + i) (qS hG ℓ - qS hF ℓ) = B * coeff i T)
    (stop : Stopped F G W a) (hsW : s < span W) (hWD : span W ≤ D + w)
    (k : ℕ) (hk : k ≤ s) : uA hW k = coeff k (T * uS hF) := by
  obtain ⟨q, h0, value, supp, test⟩ :=
    deriv_solution hF hG D a w s ℓ hℓ B T hB hT hsD lag cut low series
  rw [eq_uA_below hW q h0 (fun j hj hjW => ?_) (fun m hm hne => ?_) k (by omega)]
  · exact value k hk
  · have h : ¬(a + j ∈ boundaryY F ∨ a + j ∈ boundaryY G) := fun h => hjW (stop.input j hj h)
    rw [not_or] at h
    exact supp j h.1 h.2
  · obtain ⟨⟨hmF, hneF⟩, hmG, hneG⟩ := stop.test m hm hne
    have mlt : m < span W := by
      obtain ⟨S⟩ := nonempty_seats hW
      obtain ⟨i, hi⟩ := S.mem_boundaryX.1 hm
      have := S.x_le i
      omega
    exact test m (by omega) hmF hneF hmG hneG

include hW in
/-- **The second part of `lem:stopped-power`.**  At `a = D`, with the input of the stopped union
equal to `U_F` through `s < D`, the ratio `R = U_G / U_F` has no terms at the orders `D + i`,
`0 < i ≤ s`, and neither has its logarithmic derivative in any letter. -/
theorem stopped_rows (D s : ℕ) (hsD : s < D) (lag : ∀ k < D, uA hG k = uA hF k)
    (first : uA hG D ≠ uA hF D) (stop : Stopped F G W D) (hsW : s < span W)
    (unit : ∀ k ≤ s, uA hW k = uA hF k) (i : ℕ) (hi0 : 0 < i) (hi : i ≤ s) :
    coeff (D + i) (uS hG * (uS hF)⁻¹) = 0 ∧
      ∀ ℓ : ℕ+, coeff (D + i) (qS hG ℓ - qS hF ℓ) = 0 := by
  set e := uS hG - uS hF with he
  set r : HField := uA hG D - uA hF D with hr
  have r0 : r ≠ 0 := sub_ne_zero.2 first
  have elow : ∀ j < D, coeff j e = 0 := fun j hj => by
    rw [he, map_sub, uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk, lag j hj, sub_self]
  have ecoeff : ∀ j, coeff j e = uA hG j - uA hF j := fun j => by
    rw [he, map_sub, uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  set q : ℕ → HField := fun j => coeff (D + j) e / r with hq
  have h0 : q 0 = 1 := by
    simp only [hq]
    rw [add_zero, ecoeff, ← hr, div_self r0]
  have supp : ∀ j < span W, j ∉ boundaryY W → q j = 0 := by
    intro j hj hjW
    have h : ¬(D + j ∈ boundaryY F ∨ D + j ∈ boundaryY G) := fun h => hjW (stop.input j hj h)
    rw [not_or] at h
    simp only [hq]
    rw [ecoeff, (isInput_uA hG).support _ h.2, (isInput_uA hF).support _ h.1, sub_zero, zero_div]
  have test : ∀ m ∈ boundaryX W, m ≠ span W → heat q m = 0 := by
    intro m hm hne
    obtain ⟨⟨hmF, hneF⟩, hmG, hneG⟩ := stop.test m hm hne
    have hz : coeff (D + m) (hS * e) = 0 := by
      rw [he, mul_sub, map_sub, coeff_heat_test hG hmG hneG, coeff_heat_test hF hmF hneF,
        sub_zero]
    rw [coeff_mul_shift hS e D m elow] at hz
    have e' : heat q m = coeff m (hS * PowerSeries.mk fun j => coeff (D + j) e) / r := by
      rw [mul_comm, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, heat,
        Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hq, hS, PowerSeries.coeff_mk]
      ring
    rw [e', hz, zero_div]
  have value : ∀ j ≤ s, coeff (D + j) e = r * uA hF j := by
    intro j hj
    have h := eq_uA_below hW q h0 supp test j (by omega)
    rw [unit j hj] at h
    simp only [hq] at h
    rw [h, mul_div_cancel₀ _ r0]
  -- `e = r z^D U_F` through `D + s`
  set err := e - PowerSeries.C r * X ^ D * uS hF with herr
  have errlow : ∀ j < D + s + 1, coeff j err = 0 := by
    intro j hj
    rw [herr, map_sub, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    split_ifs with h
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [value t (by omega), Nat.add_sub_cancel_left, uS, PowerSeries.coeff_mk, sub_self]
    · rw [elow j (by omega), mul_zero, sub_zero]
  have eF : uS hF * (uS hF)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (uS_ne_zero hF)
  have ratio : uS hG * (uS hF)⁻¹ = 1 + PowerSeries.C r * X ^ D + err * (uS hF)⁻¹ := by
    have : uS hG = uS hF + PowerSeries.C r * X ^ D * uS hF + err := by rw [herr, he]; ring
    rw [this]
    linear_combination (1 + PowerSeries.C r * X ^ D) * eF
  have errmul : ∀ f : PowerSeries HField, coeff (D + i) (err * f) = 0 := fun f =>
    coeff_mul_eq_zero_below (a := D + s + 1) (b := 0) errlow (fun _ h => absurd h (by omega))
      _ (by omega)
  refine ⟨?_, fun ℓ => ?_⟩
  · rw [ratio, map_add, map_add, errmul, add_zero, PowerSeries.coeff_one,
      PowerSeries.coeff_C_mul_X_pow, if_neg (by omega), if_neg (by omega), add_zero]
  set Δ := qS hG ℓ - qS hF ℓ with hΔ
  have eqG : qS hG ℓ * uS hG = dS ℓ (uS hG) := by
    rw [qS, mul_assoc, PowerSeries.inv_mul_cancel _ (uS_ne_zero hG), mul_one]
  have eqF : qS hF ℓ * uS hF = dS ℓ (uS hF) := by
    rw [qS, mul_assoc, PowerSeries.inv_mul_cancel _ (uS_ne_zero hF), mul_one]
  have key : Δ * uS hG = dS ℓ e - e * qS hF ℓ := by
    have : dS ℓ e = dS ℓ (uS hG) - dS ℓ (uS hF) := by
      ext n
      rw [he]
      simp only [dS, PowerSeries.coeff_mk, map_sub]
      exact (dhHom ℓ).map_sub _ _
    rw [this, hΔ, he]
    linear_combination eqG - eqF
  have de : dS ℓ e = PowerSeries.C (dh ℓ r) * X ^ D * uS hF
      + PowerSeries.C r * X ^ D * dS ℓ (uS hF) + dS ℓ err := by
    have e1 : e = PowerSeries.C r * X ^ D * uS hF + err := by rw [herr]; ring
    have add : ∀ f g : PowerSeries HField, dS ℓ (f + g) = dS ℓ f + dS ℓ g := fun f g => by
      ext n
      simp only [dS, PowerSeries.coeff_mk, map_add, dh_add]
    have dC : dS ℓ (PowerSeries.C r) = PowerSeries.C (dh ℓ r) := by
      ext n
      simp only [dS, PowerSeries.coeff_mk, PowerSeries.coeff_C]
      split_ifs
      · rfl
      · exact dh_zero ℓ
    have dX : dS ℓ (X ^ D : PowerSeries HField) = 0 := by
      ext n
      simp only [dS, PowerSeries.coeff_mk, PowerSeries.coeff_X_pow, map_zero]
      split_ifs
      · exact dh_one ℓ
      · exact dh_zero ℓ
    conv_lhs => rw [e1]
    rw [add, dS_mul, dS_mul, dC, dX, mul_zero, add_zero]
  have derr : ∀ j < D + s + 1, coeff j (dS ℓ err) = 0 := fun j hj => by
    rw [dS, PowerSeries.coeff_mk, errlow j hj, dh_zero]
  have main : Δ * uS hG = PowerSeries.C (dh ℓ r) * X ^ D * uS hF + (dS ℓ err - err * qS hF ℓ) := by
    have e1 : e = PowerSeries.C r * X ^ D * uS hF + err := by rw [herr]; ring
    rw [key, de]
    conv_lhs => arg 2; rw [e1]
    linear_combination -(PowerSeries.C r * X ^ D) * eqF
  have eG : uS hG * (uS hG)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (uS_ne_zero hG)
  -- `Δ = ∂r z^D` through `D + s`
  have shape : Δ = PowerSeries.C (dh ℓ r) * X ^ D
      + (-(PowerSeries.C (dh ℓ r) * X ^ D * (e * (uS hG)⁻¹))
        + (dS ℓ err - err * qS hF ℓ) * (uS hG)⁻¹) := by
    have e1 : uS hF = uS hG - e := by rw [he]; ring
    rw [e1] at main
    linear_combination (uS hG)⁻¹ * main
      + (PowerSeries.C (dh ℓ r) * X ^ D - Δ) * eG
  have z1 : coeff (D + i) (PowerSeries.C (dh ℓ r) * X ^ D * (e * (uS hG)⁻¹)) = 0 := by
    have h1 : ∀ j < D, coeff j (PowerSeries.C (dh ℓ r) * X ^ D) = 0 := fun j hj => by
      rw [PowerSeries.coeff_C_mul_X_pow, if_neg (by omega)]
    have h2 : ∀ j < D, coeff j (e * (uS hG)⁻¹) = 0 := fun j hj =>
      coeff_mul_eq_zero_below (a := D) (b := 0) elow (fun _ h => absurd h (by omega)) j (by omega)
    exact coeff_mul_eq_zero_below h1 h2 _ (by omega)
  have z2 : coeff (D + i) ((dS ℓ err - err * qS hF ℓ) * (uS hG)⁻¹) = 0 := by
    have h1 : ∀ j < D + s + 1, coeff j (dS ℓ err - err * qS hF ℓ) = 0 := fun j hj => by
      rw [map_sub, derr j hj, coeff_mul_eq_zero_below (a := D + s + 1) (b := 0) errlow
        (fun _ h => absurd h (by omega)) j (by omega), sub_zero]
    exact coeff_mul_eq_zero_below (a := D + s + 1) (b := 0) h1 (fun _ h => absurd h (by omega))
      _ (by omega)
  rw [shape, map_add, map_add, map_neg, z1, z2, PowerSeries.coeff_C_mul_X_pow, if_neg (by omega),
    neg_zero, add_zero, add_zero]

/-- The rows of the physical comparison vanish at the orders where the logarithmic derivatives
do. -/
theorem xM_row_eq_zero {F G : Diagram} {N : ℕ} (h : Coequal F G N) (p : Fin (N + 1))
    (hp : ∀ ℓ : ℕ+, (ℓ : ℕ) < N → coeff (p : ℕ) (qS h.right ℓ - qS h.left ℓ) = 0)
    (j : Fin (N + 1)) : h.xM p j = 0 := by
  -- the columns of `Q_G - Q_F` above zero are the logarithmic derivatives
  have col : ∀ ℓ : ℕ+, (ℓ : ℕ) ≤ N → (h.dQ *ᵥ eVec N ℓ) p = 0 := by
    intro ℓ hℓ
    rcases lt_or_eq_of_le hℓ with hlt | heq
    · rw [Coequal.dQ, Matrix.sub_mulVec, Pi.sub_apply, qM_mulVec_eVec, qM_mulVec_eVec]
      have := hp ℓ hlt
      rwa [map_sub] at this
    · rw [heq, Coequal.dQ, Matrix.sub_mulVec, qM_mulVec_eVec_top, qM_mulVec_eVec_top, sub_zero,
        Pi.zero_apply]
  have entry : ∀ c : Fin (N + 1), (h.dQ *ᵥ eVec N c) p = h.dQ p c := fun c => by
    rw [eVec_eq_single, Matrix.mulVec_single_one]
    rfl
  have row : ∀ c : Fin (N + 1), h.dQ p c = 0 := by
    have pos : ∀ c : Fin (N + 1), c ≠ 0 → h.dQ p c = 0 := fun c hc => by
      have c0 : 0 < (c : ℕ) := Nat.pos_of_ne_zero fun e => hc (Fin.ext e)
      rw [← entry]
      exact col ⟨c, c0⟩ (Nat.le_of_lt_succ c.isLt)
    intro c
    by_cases hc : c = 0
    swap
    · exact pos c hc
    have ann : h.dQ *ᵥ vec N hS = 0 := by
      rw [Coequal.dQ, Matrix.sub_mulVec, qM_mulVec_hS, qM_mulVec_hS, sub_zero]
    have := congrFun ann p
    rw [mulVec, dotProduct, Finset.sum_eq_single 0, Pi.zero_apply] at this
    · rw [hc]
      have h0 : vec N hS 0 = 1 := by
        simp [vec, hS, hK]
      rwa [h0, mul_one] at this
    · intro b _ hb
      rw [pos b hb, zero_mul]
    · simp
  rw [h.xM_eq, Matrix.mul_apply]
  exact Finset.sum_eq_zero fun c _ => by rw [row c, zero_mul]

end SkewExistenceAyb.Layers
