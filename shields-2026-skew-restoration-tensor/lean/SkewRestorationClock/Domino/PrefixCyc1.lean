/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/PrefixCyc1.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.PrivateReading
import SkewRestorationClock.Domino.PeriodSumDomino
import SkewRestorationClock.Domino.StripData

/-!
# The cyclic padded inverse in positions

Formalizes `shields-2026-skew-restoration-clock.tex`, `sec:private-period` ("Use integer indices by
simultaneously translating row and column by `p`") for the cyclic padded inverse `L` of
`phaseMat p H` on the phase masks `C, I`.

* `posEntry L a b = [z^a] (L z^b)`: the entry of the cyclic matrix at output position `a` and input
  position `b` (`P0cyc` is `posEntry` of `cycProj`).
* `posEntry_pos`: `posEntry L a b` is the coefficient `[X^{⌊a/p⌋ - ⌊b/p⌋}] L(a mod p, b mod p)` if `p ⌊b/p⌋ ≤ a`.
* `posEntry_row_zero`, `posEntry_col_zero`: `posEntry L a b = 0` unless `a mod p ∈ C` and `b mod p ∈ I`.
* `right_pos`: `Σ_{a ≤ i} H_{i-a} posEntry L a i' = [i = i']` for `i mod p, i' mod p ∈ I`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix

variable {p : ℕ}

/-- The entry of a cyclic matrix at output position `a` and input position `b`. -/
noncomputable def posEntry (L : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) (a b : ℕ) : LambdaField :=
  coeff a (cycApply L (X ^ b))

theorem posEntry_pos (hp : 0 < p) (L : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) (a b : ℕ) :
    posEntry L a b = if p * (b / p) ≤ a then
      coeff (a / p - b / p) (L ⟨a % p, Nat.mod_lt _ hp⟩ ⟨b % p, Nat.mod_lt _ hp⟩) else 0 := by
  unfold posEntry
  have hb : (X : LambdaField⟦X⟧) ^ b = X ^ (p * (b / p)) * X ^ (b % p) := by
    rw [← pow_add]
    congr 1
    exact (Nat.div_add_mod b p).symm
  rw [hb, cycApply_X_pow_mul_pow hp, coeff_X_pow_mul']
  split_ifs with h
  · rw [coeff_cycApply_X_pow_lt hp L (Nat.mod_lt _ hp)]
    have e : (⟨(a - p * (b / p)) % p, Nat.mod_lt _ hp⟩ : Fin p) = ⟨a % p, Nat.mod_lt _ hp⟩ :=
      Fin.ext (Nat.sub_mul_mod h)
    rw [e, Nat.sub_mul_div a p (b / p)]
  · rfl

theorem posEntry_row_zero (hp : 0 < p) {L : Matrix (Fin p) (Fin p) LambdaField⟦X⟧}
    {C I : Finset (Fin p)} (hL : IsPaddedInverse (phaseMat p jtSeries) L C I) (a b : ℕ)
    (ha : (⟨a % p, Nat.mod_lt _ hp⟩ : Fin p) ∉ C) : posEntry L a b = 0 := by
  rw [posEntry_pos hp, hL.row_eq_zero _ ha]
  simp

theorem posEntry_col_zero (hp : 0 < p) {L : Matrix (Fin p) (Fin p) LambdaField⟦X⟧}
    {C I : Finset (Fin p)} (hL : IsPaddedInverse (phaseMat p jtSeries) L C I) (a b : ℕ)
    (hb : (⟨b % p, Nat.mod_lt _ hp⟩ : Fin p) ∉ I) : posEntry L a b = 0 := by
  rw [posEntry_pos hp, hL.col_eq_zero _ _ hb]
  simp

theorem ML_entry {L : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} {C I : Finset (Fin p)}
    (hL : IsPaddedInverse (phaseMat p jtSeries) L C I) {a b : Fin p} (ha : a ∈ I) (hb : b ∈ I) :
    (phaseMat p jtSeries * L) a b = if a = b then 1 else 0 := by
  rw [Matrix.mul_apply]
  rw [← hL.right a ha b hb]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro c _ hc
  rw [hL.row_eq_zero c hc, mul_zero]

/-- **The right identity in positions**: `Σ_{a ≤ i} H_{i-a} L_∞(a, i') = [i = i']` for the rows `i`
and `i'` of phase in `I`. -/
theorem right_pos (hp : 0 < p) {L : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} {C I : Finset (Fin p)}
    (hL : IsPaddedInverse (phaseMat p jtSeries) L C I) (i i' : ℕ)
    (hi : (⟨i % p, Nat.mod_lt _ hp⟩ : Fin p) ∈ I) (hi' : (⟨i' % p, Nat.mod_lt _ hp⟩ : Fin p) ∈ I) :
    ∑ a ∈ Finset.range (i + 1), coeff (i - a) (jtSeries : LambdaField⟦X⟧) * posEntry L a i' =
      if i = i' then 1 else 0 := by
  have h1 : coeff i (jtSeries * cycApply L (X ^ i')) =
      ∑ a ∈ Finset.range (i + 1), coeff (i - a) (jtSeries : LambdaField⟦X⟧) * posEntry L a i' := by
    rw [mul_comm, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y =>
      coeff x (cycApply L (X ^ i')) * coeff y (jtSeries : LambdaField⟦X⟧))]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [mul_comm]
    rfl
  have h2 : coeff i (jtSeries * cycApply L (X ^ i')) =
      posEntry (phaseMat p jtSeries * L) i i' := by
    unfold posEntry
    rw [cycApply_mulMat, cycApply_phaseMat hp]
  rw [← h1, h2, posEntry_pos hp, ML_entry hL hi hi']
  by_cases hii : i = i'
  · subst hii
    rw [if_pos (Nat.mul_div_le i p), if_pos rfl, Nat.sub_self, if_pos rfl]
    simp
  · rw [if_neg hii]
    by_cases hc : p * (i' / p) ≤ i
    · rw [if_pos hc]
      by_cases hf : (⟨i % p, Nat.mod_lt _ hp⟩ : Fin p) = ⟨i' % p, Nat.mod_lt _ hp⟩
      · rw [if_pos hf, coeff_one, if_neg]
        intro h0
        apply hii
        have h5 : i' / p ≤ i / p := (Nat.le_div_iff_mul_le hp).mpr (by rw [mul_comm]; exact hc)
        have h6 : i / p = i' / p := by omega
        have h7 : i % p = i' % p := Fin.mk.inj hf
        rw [← Nat.div_add_mod i p, ← Nat.div_add_mod i' p, h6, h7]
      · rw [if_neg hf, map_zero]
    · rw [if_neg hc]

end SkewRestorationClock.Domino
