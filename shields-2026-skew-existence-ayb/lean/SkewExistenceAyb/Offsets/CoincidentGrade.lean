/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# The positive coincident grade at `v = H`

The last step of the proof of `lem:two-offsets`.  `P` is the list `P_H`, `S` the subgroup of the
multiples of `L` in `ℤ/b`, `a` the changing corner and `Δ` the arriving difference.  From the
tested equation, `eq:zero-changing` and the auxiliary zero `P 0 = 0`, translation by `a` preserves
`P` on `S`.
-/

namespace SkewExistenceAyb.Offsets

/-- **`lem:two-offsets`, the coincident grade.**  `corner` is `eq:zero-changing` at every start
where the arriving difference is nonzero; `eqn` is the tested equation
`c₀ (P(a+t) - P t) + (P a + P t) Δ(a+t) = 0` at the outputs `a + t ≠ 0`. -/
theorem coincident_grade {G K : Type*} [AddCommGroup G] [Finite G] [Field K]
    (S : AddSubgroup G) {a : G} (ha : a ∈ S) (P Δ : G → K) {c₀ : K} (hc₀ : c₀ ≠ 0)
    (zero : P 0 = 0) (changing : P a = 0) (corner : ∀ y, Δ y ≠ 0 → P y = 0)
    (eqn : ∀ t ∈ S, a + t ≠ 0 → c₀ * (P (a + t) - P t) + (P a + P t) * Δ (a + t) = 0) :
    ∀ t ∈ S, P (a + t) = P t := by
  set Z : Set G := {t | t ∈ S ∧ P t = 0} with hZ
  have maps : Set.MapsTo (fun t => a + t) Z Z := by
    rintro t ⟨ht, hP⟩
    refine ⟨S.add_mem ha ht, ?_⟩
    change P (a + t) = 0
    by_cases h0 : a + t = 0
    · rw [h0, zero]
    have e := eqn t ht h0
    rw [hP, changing, sub_zero, add_zero, zero_mul, add_zero] at e
    exact (mul_eq_zero.1 e).resolve_left hc₀
  have onto : Set.SurjOn (fun t => a + t) Z Z :=
    ((Set.toFinite Z).injOn_iff_bijOn_of_mapsTo maps).1
      (add_right_injective a).injOn |>.surjOn
  intro t ht
  by_cases hP : P t = 0
  · rw [(maps ⟨ht, hP⟩).2, hP]
  have h1 : P (a + t) ≠ 0 := fun h => by
    obtain ⟨s, hs, e⟩ := onto ⟨S.add_mem ha ht, h⟩
    exact hP (add_right_injective a e ▸ hs.2)
  have h0 : a + t ≠ 0 := fun h => h1 (by rw [h, zero])
  have hΔ : Δ (a + t) = 0 := by_contra fun h => h1 (corner _ h)
  have e := eqn t ht h0
  rw [hΔ, mul_zero, add_zero] at e
  exact sub_eq_zero.1 ((mul_eq_zero.1 e).resolve_left hc₀)

/-- The list of the witness. -/
def gradeList : ZMod 4 → ℚ := ![0, 1, 0, 1]

/-- The arriving difference of the witness. -/
def gradeDiff : ZMod 4 → ℚ := ![0, 0, 1, 0]

/-- **Non-vacuity**: a nonzero list on `ℤ/4` with a nonzero arriving difference. -/
theorem coincident_grade_witness :
    ∃ (P Δ : ZMod 4 → ℚ), P 0 = 0 ∧ P 2 = 0 ∧ (∀ y, Δ y ≠ 0 → P y = 0) ∧
      (∀ t ∈ (⊤ : AddSubgroup (ZMod 4)), 2 + t ≠ 0 →
        1 * (P (2 + t) - P t) + (P 2 + P t) * Δ (2 + t) = 0) ∧
      P 1 ≠ 0 ∧ Δ 2 ≠ 0 := by
  have corner : ∀ y : Fin 4, (![0, 0, 1, 0] : Fin 4 → ℚ) y ≠ 0
      → (![0, 1, 0, 1] : Fin 4 → ℚ) y = 0 := by decide +kernel
  have eqn : ∀ t : Fin 4, 1 * ((![0, 1, 0, 1] : Fin 4 → ℚ) (2 + t) - (![0, 1, 0, 1] : Fin 4 → ℚ) t)
      + ((![0, 1, 0, 1] : Fin 4 → ℚ) 2 + (![0, 1, 0, 1] : Fin 4 → ℚ) t)
        * (![0, 0, 1, 0] : Fin 4 → ℚ) (2 + t) = 0 := by decide +kernel
  exact ⟨gradeList, gradeDiff, rfl, rfl, corner, fun t _ _ => eqn t,
    by change (![0, 1, 0, 1] : Fin 4 → ℚ) 1 ≠ 0; decide +kernel,
    by change (![0, 0, 1, 0] : Fin 4 → ℚ) 2 ≠ 0; decide +kernel⟩

end SkewExistenceAyb.Offsets
