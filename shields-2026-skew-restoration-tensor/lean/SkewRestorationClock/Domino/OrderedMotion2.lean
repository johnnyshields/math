/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/OrderedMotion2.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.OrderedMotion

/-!
# Variations of the generic heat with prescribed direction

Formalizes `shields-2026-skew-restoration-clock.tex`, «Individual entries and the smaller pitch»
(`lem:ordered-step`): "Use `f = e_ℓ / W`".

`exists_variation_series`: for every series `f` with zero constant term and every `N` there is a
derivation `∂` of the field of the letters with `∂ 𝓗 = 𝓗 f` through degree `N - 1`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewRestorationClock.Operators PowerSeries SkewRestorationClock.Ribbon

theorem exists_variation_series (N : ℕ) (f : LambdaField⟦X⟧) (hf : constantCoeff f = 0) :
    ∃ D : DerOn LambdaField, IsVariation D N jtSeries f := by
  classical
  let Dk : ℕ → DerOn LambdaField := fun k => extendDer (letterDer k)
  let D : DerOn LambdaField :=
    ∑ k ∈ Finset.range N, (if 0 < k then coeff k (jtSeries * f) else 0) • Dk k
  refine ⟨D, fun n hn => ?_⟩
  have hDk : ∀ k, 0 < k → ∀ m, coeff m (serD (Dk k) jtSeries) = if m = k then 1 else 0 := by
    intro k hk m
    have := serD_letterDer k hk
    change coeff m (serD (extendDer (letterDer k)) jtSeries) = _
    rw [this, coeff_X_pow]
  rw [coeff_serD]
  have hsum : D (coeff n jtSeries) = ∑ k ∈ Finset.range N,
      (if 0 < k then coeff k (jtSeries * f) else 0) * Dk k (coeff n jtSeries) := by
    have key : ∀ (s : Finset ℕ) (c : ℕ → LambdaField) (x : LambdaField),
        (∑ k ∈ s, c k • Dk k) x = ∑ k ∈ s, c k * Dk k x := by
      intro s c x
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        have h1 : ∀ (D1 D2 : DerOn LambdaField) (y : LambdaField), (D1 + D2) y = D1 y + D2 y :=
          fun _ _ _ => rfl
        have h2 : ∀ (c : LambdaField) (D1 : DerOn LambdaField) (y : LambdaField),
            (c • D1) y = c * D1 y := fun _ _ _ => rfl
        rw [Finset.sum_insert ha, Finset.sum_insert ha, h1, ih, h2]
    exact key _ _ _
  rw [hsum]
  have hd : ∀ k, 0 < k → Dk k (coeff n jtSeries) = if n = k then 1 else 0 := by
    intro k hk
    have := hDk k hk n
    rw [coeff_serD] at this
    exact this
  rw [Finset.sum_eq_single n]
  · rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0
      simp [coeff_zero_eq_constantCoeff_apply, hf]
    · rw [if_pos h0, hd n h0, if_pos rfl, mul_one]
  · intro k _ hkn
    by_cases hk : 0 < k
    · rw [if_pos hk, hd k hk, if_neg (Ne.symm hkn), mul_zero]
    · rw [if_neg hk, zero_mul]
  · intro h; exact absurd (Finset.mem_range.mpr hn) h

end SkewRestorationClock.Domino
