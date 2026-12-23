/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/HorizonAssembly.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.LevelReading

/-!
# The signed-level reading of the mixed identity

Formalizes `shields-2026-skew-restoration-clock.tex`, «Signed levels on the two actual copies»
(`sec:lifts`, `lem:lift-horizon`, `eq:triple`): reading degree `i + j + τ` of the mixed identity
`eq:mixed` for `Z` and `B₀` on the physical inputs `z^i`, `z^j` gives the six-term identity
`Σ_v 𝒴(Z_v, (B₀)_{τ - v}) = 0`, once the feedback terms are reflected to the third input `l` by
the skew symmetry of the levels.

* `LevelSkew w P`: the level skew of `P` for `w`, `P_v(c) = - P_v(c')` when
  `c + c' ≡ w - v (mod p)`, for every level `v ≤ p`.
* `coeff_prod_levels`, `coeff_feedback_P`, `coeff_feedback_Q`: the three readings.
* `ysym_sum_of_mixErr`: the vanishing of the degree-`i + j + τ` coefficient of the mixed
  error on `z^i, z^j` is the sum identity.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix

variable {p : ℕ}

/-- The skew symmetry of the levels of `P` for the shift `w`: for every level `v ≤ p` and inputs
`c, c'` with `c + c' ≡ w - v (mod p)`, `P_v(c) = - P_v(c')`. -/
def LevelSkew (p w : ℕ) (P : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) : Prop :=
  ∀ (v : ℤ) (c c' : ℕ), v ≤ p → (c : ℤ) + c' ≡ (w : ℤ) - v [ZMOD p] →
    sLevel P v c = - sLevel P v c'

theorem sLevel_eq_zero_of_lt_mod (M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) (v : ℤ) (c : ℕ)
    (hv : v < -((c % p : ℕ) : ℤ)) : sLevel M v c = 0 := by
  unfold sLevel
  rw [if_neg]
  omega

theorem sLevel_eq_zero_of_lt (M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) (v : ℤ) (c : ℕ)
    (hv : v < -(c : ℤ)) : sLevel M v c = 0 := by
  apply sLevel_eq_zero_of_lt_mod
  have : c % p ≤ c := Nat.mod_le c p
  omega

theorem sum_range_comp_eq_sum_Icc (F : ℤ → LambdaField) (N : ℕ) (e : ℕ → ℤ)
    (he : Function.Injective e) (L R : ℤ)
    (h1 : ∀ u, F u ≠ 0 → L ≤ u ∧ u ≤ R) (h2 : ∀ u, F u ≠ 0 → ∃ m ∈ range N, e m = u) :
    ∑ m ∈ range N, F (e m) = ∑ u ∈ Icc L R, F u := by
  classical
  rw [← Finset.sum_image (f := F) (s := range N) (g := e) he.injOn]
  rw [← Finset.sum_filter_ne_zero, ← Finset.sum_filter_ne_zero (s := Icc L R)]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext u
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨m, hm, rfl⟩, hne⟩
    exact ⟨h1 _ hne, hne⟩
  · rintro ⟨_, hne⟩
    obtain ⟨m, hm, hmu⟩ := h2 u hne
    exact ⟨⟨m, hm, hmu⟩, hne⟩

theorem coeff_prod_levels (hp : 0 < p) {P Q : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} {h b : ℕ}
    (hP : ∀ v : ℤ, v < -(h : ℤ) → ∀ c, sLevel P v c = 0)
    (hQ : ∀ v : ℤ, v < -(b : ℤ) → ∀ c, sLevel Q v c = 0)
    (τ : ℤ) (a b' n : ℕ) (hn : (n : ℤ) = a + b' + τ) :
    coeff n (cycApply P (X ^ a) * cycApply Q (X ^ b')) =
      ∑ v ∈ Icc (-(h : ℤ)) (τ + b), sLevel P v a * sLevel Q (τ - v) b' := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  set F : ℤ → LambdaField := fun v => sLevel P v a * sLevel Q (τ - v) b' with hF
  have key : ∀ k ∈ range n.succ,
      coeff (k, n - k).1 (cycApply P (X ^ a)) * coeff (k, n - k).2 (cycApply Q (X ^ b')) =
        F (((k : ℕ) : ℤ) - a) := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    simp only [coeff_cycApply_monomial hp, hF]
    have e : (((n - k : ℕ) : ℤ) - b') = τ - ((k : ℤ) - a) := by
      rw [Nat.cast_sub (by omega)]; omega
    rw [e]
  rw [Finset.sum_congr rfl key]
  refine sum_range_comp_eq_sum_Icc F (n + 1) (fun k => (k : ℤ) - a) ?_ _ _ ?_ ?_
  · intro x y hxy; simp only at hxy; omega
  · intro u hu
    constructor
    · by_contra hlt
      push_neg at hlt
      exact hu (by simp only [hF]; rw [hP u hlt a, zero_mul])
    · by_contra hlt
      push_neg at hlt
      exact hu (by simp only [hF]; rw [hQ (τ - u) (by omega) b', mul_zero])
  · intro u hu
    have h1 : -(a : ℤ) ≤ u := by
      by_contra hlt
      push_neg at hlt
      exact hu (by simp only [hF]; rw [sLevel_eq_zero_of_lt _ _ _ hlt, zero_mul])
    have h2 : u ≤ n - a := by
      by_contra hlt
      push_neg at hlt
      exact hu (by
        simp only [hF]
        rw [sLevel_eq_zero_of_lt (Q) (τ - u) b' (by omega), mul_zero])
    refine ⟨(u + a).toNat, ?_, ?_⟩
    · rw [Finset.mem_range]; omega
    · show (((u + a).toNat : ℕ) : ℤ) - a = u
      omega

theorem coeff_feedback_P (hp : 0 < p) {P Q : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} {h b w : ℕ}
    (hP : ∀ v : ℤ, v < -(h : ℤ) → ∀ c, sLevel P v c = 0)
    (hQ : ∀ v : ℤ, v < -(b : ℤ) → ∀ c, sLevel Q v c = 0) (hsP : LevelSkew p w P)
    (τ : ℤ) (a b' l n : ℕ) (hn : (n : ℤ) = a + b' + τ)
    (hl : (a : ℤ) + b' + l ≡ (w : ℤ) - τ [ZMOD p]) (hτ : τ + b ≤ p) :
    coeff n (cycApply P (X ^ a * cycApply Q (X ^ b'))) =
      - ∑ v ∈ Icc (-(h : ℤ)) (τ + b), sLevel P v l * sLevel Q (τ - v) b' := by
  rw [coeff_cycApply_series hp P a n (cycApply Q (X ^ b'))]
  set F : ℤ → LambdaField := fun v => sLevel P v l * sLevel Q (τ - v) b' with hF
  have key : ∀ m ∈ range (n + p),
      coeff m (cycApply Q (X ^ b')) * sLevel P ((n : ℤ) - ((a + m : ℕ) : ℤ)) (a + m) =
        - F ((n : ℤ) - a - m) := by
    intro m _
    rw [coeff_cycApply_monomial hp]
    simp only [hF]
    have e : τ - ((n : ℤ) - a - m) = (m : ℤ) - b' := by omega
    rw [e]
    by_cases hz : sLevel Q ((m : ℤ) - b') b' = 0
    · rw [hz]; ring
    · have hge : -(b : ℤ) ≤ (m : ℤ) - b' := by
        by_contra hlt; push_neg at hlt; exact hz (hQ _ hlt _)
      have hl' : ((a + m : ℕ) : ℤ) + l ≡ (w : ℤ) - ((n : ℤ) - ((a + m : ℕ) : ℤ)) [ZMOD p] := by
        have h1 := Int.modEq_iff_dvd.mp hl
        apply Int.modEq_iff_dvd.mpr
        have e2 : ((w : ℤ) - ((n : ℤ) - ((a + m : ℕ) : ℤ))) - (((a + m : ℕ) : ℤ) + l) =
            ((w : ℤ) - τ) - ((a : ℤ) + b' + l) := by push_cast; omega
        rw [e2]; exact h1
      rw [hsP _ _ _ (by push_cast; omega) hl']
      have e3 : (n : ℤ) - ((a + m : ℕ) : ℤ) = -(m : ℤ) + n - a := by push_cast; ring
      rw [e3]
      ring
  rw [Finset.sum_congr rfl key, Finset.sum_neg_distrib]
  congr 1
  refine sum_range_comp_eq_sum_Icc F (n + p) (fun m => (n : ℤ) - a - m) ?_ _ _ ?_ ?_
  · intro x y hxy; simp only at hxy; omega
  · intro u hu
    constructor
    · by_contra hlt
      push_neg at hlt
      exact hu (by simp only [hF]; rw [hP u hlt l, zero_mul])
    · by_contra hlt
      push_neg at hlt
      exact hu (by simp only [hF]; rw [hQ (τ - u) (by omega) b', mul_zero])
  · intro u hu
    have h1 : u ≤ n - a := by
      by_contra hlt
      push_neg at hlt
      exact hu (by
        simp only [hF]
        rw [sLevel_eq_zero_of_lt Q (τ - u) b' (by omega), mul_zero])
    have h2 : -(a : ℤ) - p < u := by
      by_contra hlt
      push_neg at hlt
      have hlp := Nat.mod_lt l hp
      exact hu (by
        simp only [hF]
        rw [sLevel_eq_zero_of_lt_mod P u l (by omega), zero_mul])
    refine ⟨((n : ℤ) - a - u).toNat, ?_, ?_⟩
    · rw [Finset.mem_range]; omega
    · show (n : ℤ) - a - ((((n : ℤ) - a - u).toNat : ℕ) : ℤ) = u
      omega

theorem coeff_feedback_Q (hp : 0 < p) {P Q : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} {h b w : ℕ}
    (hP : ∀ v : ℤ, v < -(h : ℤ) → ∀ c, sLevel P v c = 0)
    (hQ : ∀ v : ℤ, v < -(b : ℤ) → ∀ c, sLevel Q v c = 0) (hsQ : LevelSkew p w Q)
    (τ : ℤ) (a b' l n : ℕ) (hn : (n : ℤ) = a + b' + τ)
    (hl : (a : ℤ) + b' + l ≡ (w : ℤ) - τ [ZMOD p]) (hτ : τ + h ≤ p) :
    coeff n (cycApply Q (X ^ a * cycApply P (X ^ b'))) =
      - ∑ v ∈ Icc (-(h : ℤ)) (τ + b), sLevel P v b' * sLevel Q (τ - v) l := by
  rw [coeff_cycApply_series hp Q a n (cycApply P (X ^ b'))]
  set F : ℤ → LambdaField := fun v => sLevel P v b' * sLevel Q (τ - v) l with hF
  have key : ∀ m ∈ range (n + p),
      coeff m (cycApply P (X ^ b')) * sLevel Q ((n : ℤ) - ((a + m : ℕ) : ℤ)) (a + m) =
        - F ((m : ℤ) - b') := by
    intro m _
    rw [coeff_cycApply_monomial hp]
    simp only [hF]
    have e : τ - ((m : ℤ) - b') = (n : ℤ) - ((a + m : ℕ) : ℤ) := by push_cast; omega
    rw [e]
    by_cases hz : sLevel P ((m : ℤ) - b') b' = 0
    · rw [hz]; ring
    · have hge : -(h : ℤ) ≤ (m : ℤ) - b' := by
        by_contra hlt; push_neg at hlt; exact hz (hP _ hlt _)
      have hl' : ((a + m : ℕ) : ℤ) + l ≡ (w : ℤ) - ((n : ℤ) - ((a + m : ℕ) : ℤ)) [ZMOD p] := by
        have h1 := Int.modEq_iff_dvd.mp hl
        apply Int.modEq_iff_dvd.mpr
        have e2 : ((w : ℤ) - ((n : ℤ) - ((a + m : ℕ) : ℤ))) - (((a + m : ℕ) : ℤ) + l) =
            ((w : ℤ) - τ) - ((a : ℤ) + b' + l) := by push_cast; omega
        rw [e2]; exact h1
      rw [hsQ _ _ _ (by push_cast; omega) hl']
      ring
  rw [Finset.sum_congr rfl key, Finset.sum_neg_distrib]
  congr 1
  refine sum_range_comp_eq_sum_Icc F (n + p) (fun m => (m : ℤ) - b') ?_ _ _ ?_ ?_
  · intro x y hxy; simp only at hxy; omega
  · intro u hu
    constructor
    · by_contra hlt
      push_neg at hlt
      exact hu (by simp only [hF]; rw [hP u hlt b', zero_mul])
    · by_contra hlt
      push_neg at hlt
      exact hu (by simp only [hF]; rw [hQ (τ - u) (by omega) l, mul_zero])
  · intro u hu
    have h1 : -(b' : ℤ) ≤ u := by
      by_contra hlt
      push_neg at hlt
      exact hu (by
        simp only [hF]
        rw [sLevel_eq_zero_of_lt P u b' (by omega), zero_mul])
    have h2 : u < a + τ + p := by
      by_contra hlt
      push_neg at hlt
      have hlp := Nat.mod_lt l hp
      exact hu (by
        simp only [hF]
        rw [sLevel_eq_zero_of_lt_mod Q (τ - u) l (by omega), mul_zero])
    refine ⟨(u + b').toNat, ?_, ?_⟩
    · rw [Finset.mem_range]; omega
    · show (((u + b').toNat : ℕ) : ℤ) - b' = u
      omega

/-- **The six-term identity** (`eq:triple`): the coefficient of degree `i + j + τ` of the mixed
error of `P, Q` on `z^i, z^j` vanishes exactly as `Σ_v 𝒴(P_v, Q_{τ - v}) = 0` at `i, j, l` for
`i + j + l ≡ w - τ (mod p)`. -/
theorem ysym_sum_of_mixErr (hp : 0 < p) {P Q : Matrix (Fin p) (Fin p) LambdaField⟦X⟧}
    {h b w : ℕ}
    (hP : ∀ v : ℤ, v < -(h : ℤ) → ∀ c, sLevel P v c = 0)
    (hQ : ∀ v : ℤ, v < -(b : ℤ) → ∀ c, sLevel Q v c = 0)
    (hsP : LevelSkew p w P) (hsQ : LevelSkew p w Q)
    (τ : ℤ) (a b' l n : ℕ) (hn : (n : ℤ) = a + b' + τ)
    (hl : (a : ℤ) + b' + l ≡ (w : ℤ) - τ [ZMOD p]) (hτb : τ + b ≤ p) (hτh : τ + h ≤ p)
    (hmix : coeff n (mixErrA P Q (X ^ a) (X ^ b')) = 0) :
    ∑ v ∈ Icc (-(h : ℤ)) (τ + b),
      ysym (sLevel P v) (sLevel Q (τ - v)) a b' l = 0 := by
  have hn' : (n : ℤ) = b' + a + τ := by omega
  have hl' : (b' : ℤ) + a + l ≡ (w : ℤ) - τ [ZMOD p] := by rwa [add_comm (b' : ℤ) a]
  unfold mixErrA at hmix
  simp only [map_sub, map_add, cycApply_arg_add] at hmix
  rw [coeff_prod_levels hp hP hQ τ a b' n hn, coeff_prod_levels hp hP hQ τ b' a n hn',
    coeff_feedback_P hp hP hQ hsP τ a b' l n hn hl hτb,
    coeff_feedback_P hp hP hQ hsP τ b' a l n hn' hl' hτb,
    coeff_feedback_Q hp hP hQ hsQ τ a b' l n hn hl hτh,
    coeff_feedback_Q hp hP hQ hsQ τ b' a l n hn' hl' hτh] at hmix
  simp only [ysym, mul_add, Finset.sum_add_distrib]
  linear_combination hmix


end SkewRestorationClock.Domino
