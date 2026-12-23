/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/PrivateSlot.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.PrivateSlot1
import SkewRestorationClock.Domino.PrefixCyc1

/-!
# `eq:slot-response`: the responses at an occupied seat

Formalizes `shields-2026-skew-restoration-clock.tex`, `sec:private-period` (`eq:slot-response`): "For
any occupied seat at `k ≥ 0` the corresponding response `(1 - P)(e_k/u)` or `P(e_k/v)` vanishes at
every private row `0 ≤ i ≤ k + b_*`. ... At an allowed neutral input `L M_H e_{k₀} = e_{k₀}`, and at an
allowed neutral output `L e_{k₀} = 0`. ... For the actual restored seat `ρ` ... the first response at
`k₀ = ρ` is the constant `1/a` ... The translate of this constant is supported at `k - ρ ∈ dℤ`, not
on a private row."

For the cyclic strip `M = cycProj L jtSeries û` with `d` a joint period of the private levels
`v ≤ d - 2` (`g ∣ d ∣ p`):

* `resp_in_exact`, `resp_out_exact`: at a selected input phase `(1 - P)(z^{k₀}/û) = 0`, at an allowed
  output phase `P(z^{k₀}/(H û)) = 0`;
* `slot_in`, `slot_out`: the responses at `k` vanish on the private rows `i ≤ k + d - 2` when
  `k mod d` is the residue of a selected input (resp. allowed output) phase.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix

variable {p : ℕ}

theorem LM_entry {L : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} {C I : Finset (Fin p)}
    (hL : IsPaddedInverse (phaseMat p jtSeries) L C I) {a : Fin p} (ha : a ∈ C) (c : Fin p) :
    (L * phaseMat p jtSeries) c a = if c = a then 1 else 0 := by
  by_cases hc : c ∈ C
  · rw [hL.mul_apply_left, hL.left c hc a ha]
  · rw [Matrix.mul_apply, Finset.sum_eq_zero, if_neg (by rintro rfl; exact hc ha)]
    intro i _
    rw [hL.row_eq_zero c hc, zero_mul]

theorem LM_fix (hp : 0 < p) {L : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} {C I : Finset (Fin p)}
    (hL : IsPaddedInverse (phaseMat p jtSeries) L C I) {b : ℕ}
    (hb : (⟨b % p, Nat.mod_lt _ hp⟩ : Fin p) ∈ C) :
    cycApply (L * phaseMat p jtSeries) (X ^ b) = X ^ b := by
  ext n
  rw [coeff_X_pow]
  show posEntry (L * phaseMat p jtSeries) n b = _
  rw [posEntry_pos hp, LM_entry hL hb]
  by_cases hnb : n = b
  · subst hnb
    rw [if_pos (Nat.mul_div_le n p), if_pos rfl, Nat.sub_self, if_pos rfl]
    simp
  · rw [if_neg hnb]
    by_cases hc : p * (b / p) ≤ n
    · rw [if_pos hc]
      by_cases hf : (⟨n % p, Nat.mod_lt _ hp⟩ : Fin p) = ⟨b % p, Nat.mod_lt _ hp⟩
      · rw [if_pos hf, coeff_one, if_neg]
        intro h0
        apply hnb
        have h5 : b / p ≤ n / p := (Nat.le_div_iff_mul_le hp).mpr (by rw [mul_comm]; exact hc)
        have h6 : n / p = b / p := by omega
        have h7 : n % p = b % p := Fin.mk.inj hf
        rw [← Nat.div_add_mod n p, ← Nat.div_add_mod b p, h6, h7]
      · rw [if_neg hf, map_zero]
    · rw [if_neg hc]

theorem cycApply_zero_of_col (hp : 0 < p) {L : Matrix (Fin p) (Fin p) LambdaField⟦X⟧}
    {C I : Finset (Fin p)} (hL : IsPaddedInverse (phaseMat p jtSeries) L C I) {b : ℕ}
    (hb : (⟨b % p, Nat.mod_lt _ hp⟩ : Fin p) ∉ I) : cycApply L (X ^ b) = 0 := by
  ext n
  show posEntry L n b = _
  rw [posEntry_col_zero hp hL n b hb]
  simp

/-- `cycApply` of the strip projection on a series `f`: `û⁻¹ · L (H û f)`. -/
theorem cycApply_cycProj (hp : 0 < p) (L : Matrix (Fin p) (Fin p) LambdaField⟦X⟧)
    (û f : LambdaField⟦X⟧) :
    cycApply (cycProj L jtSeries û) f = û⁻¹ * cycApply L (jtSeries * û * f) := by
  unfold cycProj
  rw [cycApply_mulMat, cycApply_mulMat, cycApply_phaseMat hp, cycApply_phaseMat hp]

theorem constantCoeff_jt_ne : constantCoeff (jtSeries : LambdaField⟦X⟧) ≠ 0 := by
  simp [constantCoeff_jtSeries]

/-- At a selected input phase the response `(1 - P)(z^{k₀}/û)` is zero. -/
theorem resp_in_exact (hp : 0 < p) {L : Matrix (Fin p) (Fin p) LambdaField⟦X⟧}
    {C I : Finset (Fin p)} (hL : IsPaddedInverse (phaseMat p jtSeries) L C I)
    {û : LambdaField⟦X⟧} (hû0 : constantCoeff û ≠ 0) {k₀ : ℕ}
    (hk : (⟨k₀ % p, Nat.mod_lt _ hp⟩ : Fin p) ∈ C) :
    cycApply (cycProj L jtSeries û) (X ^ k₀ * û⁻¹) = X ^ k₀ * û⁻¹ := by
  rw [cycApply_cycProj hp]
  have h1 : jtSeries * û * (X ^ k₀ * û⁻¹) = jtSeries * X ^ k₀ := by
    have := PowerSeries.mul_inv_cancel û hû0
    calc jtSeries * û * (X ^ k₀ * û⁻¹) = jtSeries * X ^ k₀ * (û * û⁻¹) := by ring
      _ = _ := by rw [this, mul_one]
  have h2 : cycApply L (jtSeries * X ^ k₀) = X ^ k₀ := by
    rw [← cycApply_phaseMat hp jtSeries (X ^ k₀), ← cycApply_mulMat]
    exact LM_fix hp hL hk
  rw [h1, h2, mul_comm]

/-- At an allowed output phase the response `P(z^{k₀}/(H û))` is zero. -/
theorem resp_out_exact (hp : 0 < p) {L : Matrix (Fin p) (Fin p) LambdaField⟦X⟧}
    {C I : Finset (Fin p)} (hL : IsPaddedInverse (phaseMat p jtSeries) L C I)
    {û : LambdaField⟦X⟧} (hû0 : constantCoeff û ≠ 0) {k₀ : ℕ}
    (hk : (⟨k₀ % p, Nat.mod_lt _ hp⟩ : Fin p) ∉ I) :
    cycApply (cycProj L jtSeries û) (X ^ k₀ * (jtSeries * û)⁻¹) = 0 := by
  rw [cycApply_cycProj hp]
  have hW : constantCoeff (jtSeries * û) ≠ 0 := by
    rw [map_mul]; exact mul_ne_zero constantCoeff_jt_ne hû0
  have h1 : jtSeries * û * (X ^ k₀ * (jtSeries * û)⁻¹) = X ^ k₀ := by
    have := PowerSeries.mul_inv_cancel (jtSeries * û) hW
    calc jtSeries * û * (X ^ k₀ * (jtSeries * û)⁻¹)
        = X ^ k₀ * (jtSeries * û * (jtSeries * û)⁻¹) := by ring
      _ = _ := by rw [this, mul_one]
  rw [h1, cycApply_zero_of_col hp hL hk, mul_zero]

/-- The shift `k₀ = c + p k` of an occurrence `c` with `c ≡ k (mod d)`: `k₀ ≥ k`, `k₀ ≡ c (mod p)`,
`k₀ = k + d t`. -/
theorem exists_shift_occ {d : ℕ} (hdp : d ∣ p) (hp : 0 < p) {c k : ℕ} (hcd : c % d = k % d) :
    ∃ t : ℕ, c + p * k = k + d * t := by
  have h1 : (p * k) % d = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hdp k)
  have hmod : k ≡ c + p * k [MOD d] := by
    show k % d = (c + p * k) % d
    rw [Nat.add_mod, h1, add_zero, Nat.mod_mod, hcd]
  have hle : k ≤ c + p * k := by
    have : k ≤ p * k := Nat.le_mul_of_pos_left k hp
    omega
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hle).mp hmod
  exact ⟨t, by omega⟩

/-- **`eq:slot-response`, input label**: if `k mod d` is the residue of a selected input phase, the
response `(1 - P)(z^k/û)` vanishes on the private rows `i ≤ k + d - 2`. -/
theorem slot_in (hp : 0 < p) {L : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} {C I : Finset (Fin p)}
    (hL : IsPaddedInverse (phaseMat p jtSeries) L C I) {û : LambdaField⟦X⟧}
    (hû0 : constantCoeff û ≠ 0) {g d : ℕ} (hd : 0 < d) (hgd : g ∣ d) (hdp : d ∣ p)
    (hJ : PrivJoint g d (cycProj L jtSeries û) ((d : ℤ) - 2)) {k : ℕ}
    (hk : ∃ c ∈ C, (c : ℕ) % d = k % d) {i : ℕ} (hi : ¬ (g : ℤ) ∣ (i : ℤ))
    (hik : (i : ℤ) - k ≤ (d : ℤ) - 2) :
    coeff i (X ^ k * û⁻¹ - cycApply (cycProj L jtSeries û) (X ^ k * û⁻¹)) = 0 := by
  obtain ⟨c, hcC, hcd⟩ := hk
  obtain ⟨t, ht⟩ := exists_shift_occ hdp hp hcd
  have hk0 : (⟨(c + p * k) % p, Nat.mod_lt _ hp⟩ : Fin p) ∈ C := by
    have : (⟨(c + p * k) % p, Nat.mod_lt _ hp⟩ : Fin p) = c := by
      apply Fin.ext
      simp only
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt c.2]
    rw [this]; exact hcC
  have hex := resp_in_exact hp hL hû0 hk0
  rw [ht] at hex
  have htr := respSum_translate hp hd hgd hJ û⁻¹ k t i hi hik
  have hco : coeff i (X ^ k * û⁻¹) = coeff (i + d * t) (X ^ (k + d * t) * û⁻¹) := by
    rw [coeff_X_pow_mul', coeff_X_pow_mul']
    by_cases hki : k ≤ i
    · rw [if_pos hki, if_pos (Nat.add_le_add_right hki _), Nat.add_sub_add_right]
    · rw [if_neg hki, if_neg (fun h => hki (Nat.le_of_add_le_add_right h))]
  rw [map_sub, htr, hco, hex, sub_self]

/-- **`eq:slot-response`, output label**: if `k mod d` is the residue of an allowed output phase, the
response `P(z^k/(H û))` vanishes on the private rows `i ≤ k + d - 2`. -/
theorem slot_out (hp : 0 < p) {L : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} {C I : Finset (Fin p)}
    (hL : IsPaddedInverse (phaseMat p jtSeries) L C I) {û : LambdaField⟦X⟧}
    (hû0 : constantCoeff û ≠ 0) {g d : ℕ} (hd : 0 < d) (hgd : g ∣ d) (hdp : d ∣ p)
    (hJ : PrivJoint g d (cycProj L jtSeries û) ((d : ℤ) - 2)) {k : ℕ}
    (hk : ∃ c : Fin p, c ∉ I ∧ (c : ℕ) % d = k % d) {i : ℕ} (hi : ¬ (g : ℤ) ∣ (i : ℤ))
    (hik : (i : ℤ) - k ≤ (d : ℤ) - 2) :
    coeff i (cycApply (cycProj L jtSeries û) (X ^ k * (jtSeries * û)⁻¹)) = 0 := by
  obtain ⟨c, hcI, hcd⟩ := hk
  obtain ⟨t, ht⟩ := exists_shift_occ hdp hp hcd
  have hk0 : (⟨(c + p * k) % p, Nat.mod_lt _ hp⟩ : Fin p) ∉ I := by
    have : (⟨(c + p * k) % p, Nat.mod_lt _ hp⟩ : Fin p) = c := by
      apply Fin.ext
      simp only
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt c.2]
    rw [this]; exact hcI
  have hex := resp_out_exact hp hL hû0 hk0
  rw [ht] at hex
  rw [respSum_translate hp hd hgd hJ (jtSeries * û)⁻¹ k t i hi hik, hex]
  simp

theorem cycSigOut_eq_cycApply (hp : 0 < p) (L : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) (r : Fin p) :
    cycSigOut L r = cycApply L (X ^ (r : ℕ)) := by
  unfold cycSigOut cycApply
  congr 2
  funext l
  unfold phaseVec
  rw [phase_X_pow]
  simp [Pi.single_apply]

/-- At the input seat `s` (`û = z^s - L H z^s`), the response at `k₀ = s + p k` is `z^{p k}`. -/
theorem resp_inseat_exact (hp : 0 < p) {L : Matrix (Fin p) (Fin p) LambdaField⟦X⟧}
    {û : LambdaField⟦X⟧} (hû0 : constantCoeff û ≠ 0) (s : Fin p)
    (hû : û = cycSig L jtSeries s) (k : ℕ) :
    X ^ ((s : ℕ) + p * k) * û⁻¹ - cycApply (cycProj L jtSeries û) (X ^ ((s : ℕ) + p * k) * û⁻¹) =
      X ^ (p * k) := by
  rw [cycApply_cycProj hp]
  have h1 : jtSeries * û * (X ^ ((s : ℕ) + p * k) * û⁻¹) = jtSeries * X ^ ((s : ℕ) + p * k) := by
    have := PowerSeries.mul_inv_cancel û hû0
    calc jtSeries * û * (X ^ ((s : ℕ) + p * k) * û⁻¹)
        = jtSeries * X ^ ((s : ℕ) + p * k) * (û * û⁻¹) := by ring
      _ = _ := by rw [this, mul_one]
  have h2 : jtSeries * X ^ ((s : ℕ) + p * k) = X ^ (p * k) * (jtSeries * X ^ (s : ℕ)) := by
    rw [pow_add]; ring
  rw [h1, h2, cycApply_X_pow_mul_pow hp]
  have hinv : û⁻¹ * û = 1 := PowerSeries.inv_mul_cancel û hû0
  have hu : û = X ^ (s : ℕ) - cycApply L (jtSeries * X ^ (s : ℕ)) := by
    rw [hû]; rfl
  rw [pow_add]
  linear_combination (X ^ (p * k)) * hinv - (û⁻¹ * X ^ (p * k)) * hu

/-- At the output seat `r` (`û = L e_r`), the response at `k₀ = r + p k` is `z^{p k}`. -/
theorem resp_outseat_exact (hp : 0 < p) {L : Matrix (Fin p) (Fin p) LambdaField⟦X⟧}
    {û : LambdaField⟦X⟧} (hû0 : constantCoeff û ≠ 0) (r : Fin p)
    (hû : û = cycSigOut L r) (k : ℕ) :
    cycApply (cycProj L jtSeries û) (X ^ ((r : ℕ) + p * k) * (jtSeries * û)⁻¹) = X ^ (p * k) := by
  rw [cycApply_cycProj hp]
  have hW : constantCoeff (jtSeries * û) ≠ 0 := by
    rw [map_mul]; exact mul_ne_zero constantCoeff_jt_ne hû0
  have h1 : jtSeries * û * (X ^ ((r : ℕ) + p * k) * (jtSeries * û)⁻¹) = X ^ ((r : ℕ) + p * k) := by
    have := PowerSeries.mul_inv_cancel (jtSeries * û) hW
    calc jtSeries * û * (X ^ ((r : ℕ) + p * k) * (jtSeries * û)⁻¹)
        = X ^ ((r : ℕ) + p * k) * (jtSeries * û * (jtSeries * û)⁻¹) := by ring
      _ = _ := by rw [this, mul_one]
  have h2 : (X : LambdaField⟦X⟧) ^ ((r : ℕ) + p * k) = X ^ (p * k) * X ^ (r : ℕ) := by
    rw [pow_add]; ring
  rw [h1, h2, cycApply_X_pow_mul_pow hp, ← cycSigOut_eq_cycApply hp, ← hû]
  have hinv : û⁻¹ * û = 1 := PowerSeries.inv_mul_cancel û hû0
  linear_combination (X ^ (p * k)) * hinv

theorem coeff_X_pow_ne_of_private {g d s k i t : ℕ} (hgd : g ∣ d) (hk : s % d = k % d)
    (ht : s + p * k = k + d * t) (hi : ¬ (g : ℤ) ∣ (i : ℤ)) : i + d * t ≠ p * k := by
  intro h
  have hik' : s + i = k := by
    generalize p * k = a at *
    generalize d * t = b at *
    omega
  have h1 : (s + i) % d = s % d := by rw [hik']; exact hk.symm
  have h2 : s + i ≡ s + 0 [MOD d] := by
    show (s + i) % d = (s + 0) % d
    rw [add_zero]; exact h1
  have h3 : i ≡ 0 [MOD d] := Nat.ModEq.add_left_cancel' s h2
  have h4 : d ∣ i := (Nat.modEq_zero_iff_dvd).mp h3
  exact hi (Int.natCast_dvd_natCast.2 (dvd_trans hgd h4))

/-- **`eq:slot-response`, input seat**: for `k ≡ s (mod d)` the response `(1 - P)(z^k/û)` vanishes on
the private rows `i ≤ k + d - 2` (the constant at the seat is supported at `k - s ∈ dℤ`). -/
theorem slot_inseat (hp : 0 < p) {L : Matrix (Fin p) (Fin p) LambdaField⟦X⟧}
    {û : LambdaField⟦X⟧} (hû0 : constantCoeff û ≠ 0) (s : Fin p) (hû : û = cycSig L jtSeries s)
    {g d : ℕ} (hd : 0 < d) (hgd : g ∣ d) (hdp : d ∣ p)
    (hJ : PrivJoint g d (cycProj L jtSeries û) ((d : ℤ) - 2)) {k : ℕ}
    (hk : (s : ℕ) % d = k % d) {i : ℕ} (hi : ¬ (g : ℤ) ∣ (i : ℤ))
    (hik : (i : ℤ) - k ≤ (d : ℤ) - 2) :
    coeff i (X ^ k * û⁻¹ - cycApply (cycProj L jtSeries û) (X ^ k * û⁻¹)) = 0 := by
  obtain ⟨t, ht⟩ := exists_shift_occ hdp hp hk
  have hex := resp_inseat_exact hp hû0 s hû k
  rw [ht] at hex
  have htr := respSum_translate hp hd hgd hJ û⁻¹ k t i hi hik
  have hco : coeff i (X ^ k * û⁻¹) = coeff (i + d * t) (X ^ (k + d * t) * û⁻¹) := by
    rw [coeff_X_pow_mul', coeff_X_pow_mul']
    by_cases hki : k ≤ i
    · rw [if_pos hki, if_pos (Nat.add_le_add_right hki _), Nat.add_sub_add_right]
    · rw [if_neg hki, if_neg (fun h => hki (Nat.le_of_add_le_add_right h))]
  rw [map_sub, htr, hco, ← map_sub, hex, coeff_X_pow, if_neg (coeff_X_pow_ne_of_private hgd hk ht hi)]

/-- **`eq:slot-response`, output seat**: for `k ≡ r (mod d)` the response `P(z^k/(H û))` vanishes on
the private rows `i ≤ k + d - 2`. -/
theorem slot_outseat (hp : 0 < p) {L : Matrix (Fin p) (Fin p) LambdaField⟦X⟧}
    {û : LambdaField⟦X⟧} (hû0 : constantCoeff û ≠ 0) (r : Fin p) (hû : û = cycSigOut L r)
    {g d : ℕ} (hd : 0 < d) (hgd : g ∣ d) (hdp : d ∣ p)
    (hJ : PrivJoint g d (cycProj L jtSeries û) ((d : ℤ) - 2)) {k : ℕ}
    (hk : (r : ℕ) % d = k % d) {i : ℕ} (hi : ¬ (g : ℤ) ∣ (i : ℤ))
    (hik : (i : ℤ) - k ≤ (d : ℤ) - 2) :
    coeff i (cycApply (cycProj L jtSeries û) (X ^ k * (jtSeries * û)⁻¹)) = 0 := by
  obtain ⟨t, ht⟩ := exists_shift_occ hdp hp hk
  have hex := resp_outseat_exact hp hû0 r hû k
  rw [ht] at hex
  rw [respSum_translate hp hd hgd hJ (jtSeries * û)⁻¹ k t i hi hik, hex, coeff_X_pow,
    if_neg (coeff_X_pow_ne_of_private hgd hk ht hi)]

end SkewRestorationClock.Domino
