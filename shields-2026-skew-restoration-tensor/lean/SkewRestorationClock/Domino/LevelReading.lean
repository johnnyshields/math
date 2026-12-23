/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/LevelReading.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.HorizonTriple
import SkewRestorationClock.Domino.SmallerChain

/-!
# Reading the coefficients of a cyclic operator as signed levels

Formalizes `shields-2026-skew-restoration-clock.tex`, «Signed levels on the two actual copies»
(`sec:lifts`, `lem:lift-horizon`): "On physical inputs `z^i`, `z^j` read degree `i + j + τ` in
`eq:mixed` with the two-sided differences."

* `coeff_cycApply_monomial`: `[z^m] M z^i = M_{m - i}(i)`, the signed level `sLevel M (m - i) i`.
* `sLevel_congr`: signed levels depend on the input modulo `p`.
* `sLevel_eq_zero_of_reach`: levels below `-h` vanish for a matrix of greatest reach `h`.
* `coeff_cycApply_series`: `[z^n] M (z^i g) = Σ_m g_m M_{n - i - m}(i + m)`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix

variable {p : ℕ}

theorem cycApply_X_pow_mul_pow (hp : 0 < p) (M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) (s : ℕ)
    (f : LambdaField⟦X⟧) : cycApply M (X ^ (p * s) * f) = X ^ (p * s) * cycApply M f := by
  induction s with
  | zero => simp
  | succ s ih =>
    have : (X : LambdaField⟦X⟧) ^ (p * (s + 1)) * f = X ^ p * (X ^ (p * s) * f) := by
      rw [← mul_assoc, ← pow_add]; congr 2; ring
    rw [this, cycApply_X_pow_mul hp, ih, ← mul_assoc, ← pow_add]
    congr 2; ring

theorem coeff_cycApply_monomial (hp : 0 < p) (M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧)
    (i m : ℕ) : coeff m (cycApply M (X ^ i)) = sLevel M ((m : ℤ) - i) i := by
  have hdr := Nat.div_add_mod i p
  have hi : (X : LambdaField⟦X⟧) ^ i = X ^ (p * (i / p)) * X ^ (i % p) := by
    rw [← pow_add, hdr]
  rw [hi, cycApply_X_pow_mul_pow hp, coeff_X_pow_mul']
  unfold sLevel
  generalize p * (i / p) = d at hdr hi ⊢
  generalize i % p = r at hdr hi ⊢
  have hd' : (d : ℤ) + (r : ℤ) = i := by exact_mod_cast hdr
  by_cases h : d ≤ m
  · rw [if_pos h]
    have h1 : (0 : ℤ) ≤ (r : ℤ) + ((m : ℤ) - i) := by omega
    rw [if_pos h1]
    have e : m - d = ((r : ℤ) + ((m : ℤ) - i)).toNat := by omega
    rw [e]
  · rw [if_neg h]
    have h1 : ¬ (0 ≤ (r : ℤ) + ((m : ℤ) - i)) := by omega
    rw [if_neg h1]

theorem sLevel_congr (M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) (v : ℤ) {a b : ℕ}
    (h : (a : ℤ) ≡ b [ZMOD p]) : sLevel M v a = sLevel M v b := by
  unfold sLevel
  have : a % p = b % p := by
    have := h
    unfold Int.ModEq at this
    exact_mod_cast this
  rw [this]

/-- A matrix whose upper levels of reach beyond `h` vanish has no signed level below `-h`. -/
theorem sLevel_eq_zero_of_reach (hp : 0 < p) (M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) {h : ℕ}
    (hh : ∀ a, h < a → a < p → levelPoly (constMat M) p a = 0) {v : ℤ} (hv : v < -(h : ℤ))
    (c : ℕ) : sLevel M v c = 0 := by
  have hcp : c % p < p := Nat.mod_lt _ hp
  unfold sLevel
  generalize hr : c % p = r at hcp
  by_cases hneg : (0 : ℤ) ≤ (r : ℤ) + v
  · rw [if_pos hneg]
    obtain ⟨a, rfl⟩ : ∃ a : ℕ, v = -(a : ℤ) := ⟨(-v).toNat, by omega⟩
    have ha : h < a := by omega
    have hca : a ≤ r := by omega
    have e2 : ((r : ℤ) + -(a : ℤ)).toNat = r - a := by omega
    rw [e2]
    have hl := sLevel_neg M hca hcp
    unfold sLevel at hl
    have hmod : r % p = r := Nat.mod_eq_of_lt hcp
    rw [hmod, if_pos hneg, e2] at hl
    rw [hl]
    have hlp := hh a ha (by omega)
    have hco := congrArg (fun q : Polynomial LambdaField => q.coeff (r - a)) hlp
    simp only [levelPoly, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_zero] at hco
    rw [Finset.sum_eq_single (r - a)] at hco
    · simp only [if_true, mul_one] at hco
      unfold constMat at hco
      rw [dif_pos ⟨by omega, by omega⟩] at hco
      have e3 : (r - a + a) = r := by omega
      simpa [e3] using hco
    · intro b _ hb; simp [Ne.symm hb]
    · intro hn; exfalso; apply hn; rw [Finset.mem_range]; omega
  · rw [if_neg hneg]

/-- **The coefficient of `M (z^i g)`**: `[z^n] M (z^i g) = Σ_m g_m M_{n - i - m}(i + m)`, the sum being
finite (`m < n + p`). -/
theorem coeff_cycApply_series (hp : 0 < p) (M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) (i n : ℕ)
    (g : LambdaField⟦X⟧) :
    coeff n (cycApply M (X ^ i * g)) =
      ∑ m ∈ Finset.range (n + p), coeff m g * sLevel M ((n : ℤ) - ((i + m : ℕ) : ℤ)) (i + m) := by
  set K := n + p with hK
  have hdec : ∃ g' : LambdaField⟦X⟧, g = (∑ m ∈ Finset.range K, C (coeff m g) * X ^ m) +
      X ^ K * g' := by
    have : (X : LambdaField⟦X⟧) ^ K ∣ g - ∑ m ∈ Finset.range K, C (coeff m g) * X ^ m := by
      rw [PowerSeries.X_pow_dvd_iff]
      intro k hk
      rw [map_sub, map_sum]
      simp only [coeff_C_mul, coeff_X_pow]
      rw [Finset.sum_eq_single k]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · intro hn'; exfalso; exact hn' (Finset.mem_range.mpr hk)
    obtain ⟨g', hg'⟩ := this
    exact ⟨g', by rw [← hg']; ring⟩
  obtain ⟨g', hg'⟩ := hdec
  have hsplit : X ^ i * g = (∑ m ∈ Finset.range K, C (coeff m g) * X ^ (i + m)) +
      X ^ (i + K) * g' := by
    have e : X ^ i * g = X ^ i * ((∑ m ∈ Finset.range K, C (coeff m g) * X ^ m) + X ^ K * g') := by
      rw [← hg']
    rw [e, mul_add, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [pow_add]; ring
    · rw [pow_add]; ring
  rw [hsplit, cycApply_arg_add, map_add]
  have htail : coeff n (cycApply M (X ^ (i + K) * g')) = 0 := by
    have hdr := Nat.div_add_mod (i + K) p
    have hx : (X : LambdaField⟦X⟧) ^ (i + K) = X ^ (p * ((i + K) / p)) * X ^ ((i + K) % p) := by
      rw [← pow_add, hdr]
    rw [hx, mul_assoc, cycApply_X_pow_mul_pow hp, coeff_X_pow_mul']
    rw [if_neg]
    have hr := Nat.mod_lt (i + K) hp
    generalize p * ((i + K) / p) = d at hdr
    generalize (i + K) % p = r at hdr hr
    omega
  rw [htail, add_zero]
  have hh : cycApply M (∑ m ∈ Finset.range K, C (coeff m g) * X ^ (i + m)) =
      ∑ m ∈ Finset.range K, cycApply M (C (coeff m g) * X ^ (i + m)) :=
    map_sum (cycHom M) _ _
  rw [hh, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [cycApply_C_mul, coeff_C_mul, coeff_cycApply_monomial hp]

end SkewRestorationClock.Domino
