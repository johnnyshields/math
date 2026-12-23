/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Operators.ResidueSource
import SkewRestorationClock.Operators.RankOne

/-!
# The logical core of `lem:span-head`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:span-head`): the passage from the tensor identity at the pole to the common
factors, and from equal values at the pole to equal supports.

* `one_occurrence_factors`: one occurrence, residue `c ⊗ r = e ⊗ e_w` with `c_0 = 1`: `c = e`,
  `r = e_w`.
* `two_occurrences_equal`: two occurrences with columns `e ± d`, rows `r ± l`, the whole tensor
  `2 e ⊗ r` and the common product `(e + d) ⊗ (r + l) = (e - d) ⊗ (r - l)`: `d = 0` and `l = 0`.
* `zero_iff_of_pole_values`: two polynomials free of `h_ℓ` with the same constant coefficient at
  the pole vanish together; so `U_C` and the initial quotient have the same support below `ℓ`
  once their values at the pole agree.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix SkewRestorationClock.Ribbon SkewGluing

section Tensor

variable {F : Type*} [Field F] {n : Type*} [Fintype n]

/-- One occurrence: the residue `c ⊗ r` equals `e ⊗ e_w`, and `c` agrees with `e` at a coordinate where
`e` is nonzero (the constant `1` of the quotient): the factors are `e` and `e_w`. -/
theorem one_occurrence_factors {c r e ew : n → F} (he : e ≠ 0) (hew : ew ≠ 0)
    (h : vecMulVec c r = vecMulVec e ew) (i0 : n) (hi0 : c i0 = e i0) (hei0 : e i0 ≠ 0) :
    c = e ∧ r = ew := by
  obtain ⟨k, hk0, hk1, hk2⟩ := vecMulVec_eq_iff he hew h.symm
  have hk : k = 1 := by
    have := congrFun hk1 i0
    simp only [Pi.smul_apply, smul_eq_mul] at this
    rw [hi0] at this
    have h1 : (1 : F) * e i0 = k * e i0 := by rw [one_mul]; exact this
    exact (mul_right_cancel₀ hei0 h1).symm
  subst hk
  refine ⟨by simpa using hk1, ?_⟩
  simpa using hk2.symm

/-- Two occurrences with columns `e ± d`, rows `r ± l`: if the whole tensor is `2 e ⊗ r` and the two
tensors agree, then `d = 0` and `l = 0`. -/
theorem two_occurrences_equal [CharZero F] {e d r l : n → F} (he : e ≠ 0) (hr : r ≠ 0)
    (hsum : vecMulVec (e + d) (r + l) + vecMulVec (e - d) (r - l) = (2 : F) • vecMulVec e r)
    (hprod : vecMulVec (e + d) (r + l) = vecMulVec (e - d) (r - l)) : d = 0 ∧ l = 0 := by
  rcases eq_zero_or_eq_zero_of_two_occurrences hsum with hd | hl
  · refine ⟨hd, ?_⟩
    subst hd
    simp only [add_zero, sub_zero] at hprod
    obtain ⟨i0, hi0⟩ : ∃ i, e i ≠ 0 := by
      by_contra hcon; exact he (funext fun i => by_contra fun hi => hcon ⟨i, hi⟩)
    funext j
    have := congrFun (congrFun hprod i0) j
    simp only [vecMulVec_apply, Pi.add_apply, Pi.sub_apply] at this
    have h2 : e i0 * (r j + l j) = e i0 * (r j - l j) := this
    have h3 := mul_left_cancel₀ hi0 h2
    have : (2 : F) * l j = 0 := by linear_combination h3
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h two_ne_zero
    · simpa using h
  · refine ⟨?_, hl⟩
    subst hl
    simp only [add_zero, sub_zero] at hprod
    obtain ⟨j0, hj0⟩ : ∃ j, r j ≠ 0 := by
      by_contra hcon; exact hr (funext fun i => by_contra fun hi => hcon ⟨i, hi⟩)
    funext i
    have := congrFun (congrFun hprod i) j0
    simp only [vecMulVec_apply, Pi.add_apply, Pi.sub_apply] at this
    have h2 : (e i + d i) * r j0 = (e i - d i) * r j0 := this
    have h3 := mul_right_cancel₀ hj0 h2
    have : (2 : F) * d i = 0 := by linear_combination h3
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h two_ne_zero
    · simpa using h

end Tensor

/-- Two polynomials free of the pole letter with the same constant coefficient at the pole vanish
together. -/
theorem zero_iff_of_pole_values (b : ℕ+) (c : KK) (p q : Lambda) (hp : b ∉ p.vars)
    (hq : b ∉ q.vars) (h : (expandHom b c p).coeff 0 = (expandHom b c q).coeff 0) :
    p = 0 ↔ q = 0 := by
  have key : ∀ p : Lambda, b ∉ p.vars → ((expandHom b c p).coeff 0 = 0 ↔ p = 0) := by
    intro p hp
    rw [expandHom_free b c p hp]
    refine ⟨fun h0 => ?_, fun h0 => by rw [h0]; simp⟩
    have h1 : toLexHom (letterHom p) = 0 := by simpa using h0
    have h2 : letterHom p = 0 := toLexHom_injective (by simpa using h1)
    exact letterHom_injective (by simpa using h2)
  rw [← key p hp, ← key q hq, h]

end SkewRestorationClock.Operators
