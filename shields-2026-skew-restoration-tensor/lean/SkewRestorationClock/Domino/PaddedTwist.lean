/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/PaddedTwist.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.HeatTwistField
import SkewRestorationClock.Domino.StripSquare

/-!
# Padded inverses are unique and inherit the sign twist

Formalizes `shields-2026-skew-restoration-clock.tex`, «Collective generation on the pitch cycle»
(`sec:shifts`, `lem:order-two`): the padded proper inverse of the heat matrix on given lists is
unique, so it is homogeneous.

A padded inverse of `M` on `(C, I)` is unique (`IsPaddedInverse.unique`), and `|I| = |C|` in
characteristic zero (`IsPaddedInverse.card_eq`).  If `M` is twisted (`σ (M i j) = (-1)^{i+j} M i j`
for the sign automorphism `σ = signHeatField`), so is every padded inverse
(`IsPaddedInverse.twisted`).

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewRestorationClock.Operators Finset

variable {n : ℕ}

theorem IsPaddedInverse.unique {K : Type*} [Field K] {M L L' : Matrix (Fin n) (Fin n) K}
    {C I : Finset (Fin n)} (h : IsPaddedInverse M L C I) (h' : IsPaddedInverse M L' C I) :
    L = L' := by
  classical
  ext c i'
  by_cases hi' : i' ∈ I
  swap
  · rw [h.col_eq_zero c i' hi', h'.col_eq_zero c i' hi']
  by_cases hc : c ∈ C
  swap
  · rw [h.row_eq_zero c hc i', h'.row_eq_zero c hc i']
  calc L c i' = ∑ i ∈ I, L c i * (if i = i' then 1 else 0) := by simp [hi']
    _ = ∑ i ∈ I, L c i * ∑ c' ∈ C, M i c' * L' c' i' :=
        sum_congr rfl fun i hi => by rw [h'.right i hi i' hi']
    _ = ∑ c' ∈ C, (∑ i ∈ I, L c i * M i c') * L' c' i' := by
        simp_rw [mul_sum, sum_mul]
        rw [sum_comm]
        exact sum_congr rfl fun c' _ => sum_congr rfl fun i _ => by ring
    _ = ∑ c' ∈ C, (if c = c' then 1 else 0) * L' c' i' :=
        sum_congr rfl fun c' hc' => by rw [h.left c hc c' hc']
    _ = L' c i' := by simp [hc]

theorem IsPaddedInverse.card_eq {K : Type*} [Field K] [CharZero K]
    {M L : Matrix (Fin n) (Fin n) K} {C I : Finset (Fin n)} (h : IsPaddedInverse M L C I) :
    I.card = C.card := by
  classical
  let R : Matrix I C K := Matrix.of fun i c => M i c
  let Λ : Matrix C I K := Matrix.of fun c i => L c i
  have h1 : R * Λ = 1 := by
    ext i i'
    rw [Matrix.mul_apply, Matrix.one_apply]
    have := h.right i i.2 i' i'.2
    rw [← Finset.sum_coe_sort C] at this
    simp only [R, Λ, Matrix.of_apply]
    rw [this]; exact if_congr Subtype.coe_inj rfl rfl
  have h2 : Λ * R = 1 := by
    ext c c'
    rw [Matrix.mul_apply, Matrix.one_apply]
    have := h.left c c.2 c' c'.2
    rw [← Finset.sum_coe_sort I] at this
    simp only [R, Λ, Matrix.of_apply]
    rw [this]; exact if_congr Subtype.coe_inj rfl rfl
  have := congrArg Matrix.trace h1
  rw [Matrix.trace_mul_comm, h2, Matrix.trace_one, Matrix.trace_one] at this
  simp only [Fintype.card_coe] at this
  exact_mod_cast this.symm

/-- Sign-twisted matrices: `σ (X i j) = (-1)^{i+j} X i j`. -/
def IsTwisted (X : Matrix (Fin n) (Fin n) LambdaField) : Prop :=
  ∀ i j : Fin n, signHeatField (X i j) = (-1) ^ ((i : ℕ) + j) * X i j

theorem negOne_pow_add_pow {K : Type*} [Field K] (a b c : ℕ) :
    (-1 : K) ^ (a + b) * (-1) ^ (b + c) = (-1) ^ (a + c) := by
  rw [← pow_add]
  have : a + b + (b + c) = a + c + 2 * b := by ring
  rw [this, pow_add, pow_mul]; simp

theorem IsTwisted.mul {X Y : Matrix (Fin n) (Fin n) LambdaField} (hX : IsTwisted X)
    (hY : IsTwisted Y) : IsTwisted (X * Y) := by
  intro i j
  simp only [Matrix.mul_apply, map_sum, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [map_mul, hX, hY]
  calc (-1 : LambdaField) ^ ((i : ℕ) + k) * X i k * ((-1) ^ ((k : ℕ) + j) * Y k j)
      = ((-1) ^ ((i : ℕ) + k) * (-1) ^ ((k : ℕ) + j)) * (X i k * Y k j) := by ring
    _ = _ := by rw [negOne_pow_add_pow]

theorem negOne_pow_mul_self {K : Type*} [Field K] (a : ℕ) : (-1 : K) ^ a * (-1) ^ a = 1 := by
  rw [← mul_pow]; norm_num

/-- A padded inverse of a twisted matrix is twisted. -/
theorem IsPaddedInverse.twisted {M L : Matrix (Fin n) (Fin n) LambdaField} {C I : Finset (Fin n)}
    (hM : IsTwisted M) (h : IsPaddedInverse M L C I) : IsTwisted L := by
  classical
  have hMs : ∀ i j : Fin n, M i j = (-1) ^ ((i : ℕ) + j) * signHeatField (M i j) := fun i j => by
    rw [hM i j, ← mul_assoc, negOne_pow_mul_self, one_mul]
  let L' : Matrix (Fin n) (Fin n) LambdaField :=
    Matrix.of fun c i => (-1) ^ ((c : ℕ) + i) * signHeatField (L c i)
  have hL' : IsPaddedInverse M L' C I := by
    refine ⟨fun c hc i => ?_, fun c i hi => ?_, fun c hc c' hc' => ?_, fun i hi i' hi' => ?_⟩
    · simp [L', h.row_eq_zero c hc i]
    · simp [L', h.col_eq_zero c i hi]
    · have := congrArg signHeatField (h.left c hc c' hc')
      rw [map_sum] at this
      have e : ∑ i ∈ I, L' c i * M i c' =
          (-1) ^ ((c : ℕ) + c') * ∑ i ∈ I, signHeatField (L c i * M i c') := by
        rw [mul_sum]
        refine sum_congr rfl fun i _ => ?_
        simp only [L', Matrix.of_apply, map_mul]
        conv_lhs => rw [hMs i c']
        calc (-1 : LambdaField) ^ ((c : ℕ) + i) * signHeatField (L c i) *
              ((-1) ^ ((i : ℕ) + c') * signHeatField (M i c'))
            = ((-1) ^ ((c : ℕ) + i) * (-1) ^ ((i : ℕ) + c')) *
                (signHeatField (L c i) * signHeatField (M i c')) := by ring
          _ = _ := by rw [negOne_pow_add_pow]
      rw [e, this]
      by_cases hcc : c = c'
      · subst hcc
        simp only [if_true, map_one]
        have := negOne_pow_add_pow (K := LambdaField) c 0 c
        simpa using this
      · simp [hcc]
    · have := congrArg signHeatField (h.right i hi i' hi')
      rw [map_sum] at this
      have e : ∑ c ∈ C, M i c * L' c i' =
          (-1) ^ ((i : ℕ) + i') * ∑ c ∈ C, signHeatField (M i c * L c i') := by
        rw [mul_sum]
        refine sum_congr rfl fun c _ => ?_
        simp only [L', Matrix.of_apply, map_mul]
        conv_lhs => rw [hMs i c]
        calc (-1 : LambdaField) ^ ((i : ℕ) + c) * signHeatField (M i c) *
              ((-1) ^ ((c : ℕ) + i') * signHeatField (L c i'))
            = ((-1) ^ ((i : ℕ) + c) * (-1) ^ ((c : ℕ) + i')) *
                (signHeatField (M i c) * signHeatField (L c i')) := by ring
          _ = _ := by rw [negOne_pow_add_pow]
      rw [e, this]
      by_cases hii : i = i'
      · subst hii
        simp only [if_true, map_one]
        have := negOne_pow_add_pow (K := LambdaField) i 0 i
        simpa using this
      · simp [hii]
  have hLL : L = L' := h.unique hL'
  intro c i
  have := congrFun (congrFun hLL c) i
  simp only [L', Matrix.of_apply] at this
  calc signHeatField (L c i)
      = (-1) ^ ((c : ℕ) + i) * (-1) ^ ((c : ℕ) + i) * signHeatField (L c i) := by
        rw [negOne_pow_mul_self, one_mul]
    _ = (-1) ^ ((c : ℕ) + i) * ((-1) ^ ((c : ℕ) + i) * signHeatField (L c i)) := by rw [mul_assoc]
    _ = _ := by rw [← this]

end SkewRestorationClock.Domino
