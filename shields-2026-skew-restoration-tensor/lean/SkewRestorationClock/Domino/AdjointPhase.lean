/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/AdjointPhase.lean (neutral strip)
import SkewRestorationClock.Domino.Adjoint
import SkewRestorationClock.Domino.Phases
import Mathlib.RingTheory.LaurentSeries

/-!
# Multiplication on `𝒜` is self-adjoint for the pairing `[z^w] x y`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two-copy comparisons and prime pitch»
(`sec:domino`, last paragraph of the proof of `lem:period-sum`): under `[z^w] x y` the head pairs
by reversal and the private region by `t` times reversal, and multiplication is self-adjoint.

The pairing has the monomial Gram matrix `G_{i, σ i} = t^{e_i}` with `σ i = w - i` for `i ≤ w`,
`σ i = w + p - i` otherwise (`reflect`), and `e_i = [i > w]`.  The key identity
`t^{e_a} (M_g)_{a b} = t^{e_b} (M_g)_{σ b, σ a}` (`phaseMat_reflect`) says `M_g† = M_g`
(`dag_phaseMat`) over any field into which `K⟦t⟧` maps with `t ≠ 0`, for instance `K((t))`.
With `isPaddedInverse_dag` it gives the padded inverse of the turned mate.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open PowerSeries

variable {K : Type*} [Field K] {p w : ℕ}

/-- The reflection `i ↦ w - i` of the phases modulo `p` (`0 ≤ w < p`). -/
def reflectFun (p w : ℕ) (i : Fin p) : ℕ := if (i : ℕ) ≤ w then w - i else w + p - i

/-- The carry `e_i = [i > w]`. -/
def carry (w : ℕ) (i : ℕ) : ℕ := if i ≤ w then 0 else 1

theorem reflectFun_lt (hw : w < p) (i : Fin p) : reflectFun p w i < p := by
  unfold reflectFun; have := i.2; split_ifs <;> omega

/-- The reflection as a permutation of `Fin p`. -/
def reflect (p w : ℕ) (hw : w < p) : Equiv.Perm (Fin p) where
  toFun i := ⟨reflectFun p w i, reflectFun_lt hw i⟩
  invFun i := ⟨reflectFun p w i, reflectFun_lt hw i⟩
  left_inv i := by
    have := i.2
    apply Fin.ext
    simp only [reflectFun]
    split_ifs <;> omega
  right_inv i := by
    have := i.2
    apply Fin.ext
    simp only [reflectFun]
    split_ifs <;> omega

theorem reflect_apply (hw : w < p) (i : Fin p) :
    ((reflect p w hw i : Fin p) : ℕ) = reflectFun p w i :=
  rfl

/-- **Key identity.**  `t^{e_a} (M_g)_{a b} = t^{e_b} (M_g)_{σ b, σ a}`. -/
theorem phaseMat_reflect (hw : w < p) (g : K⟦X⟧) (a b : Fin p) :
    (X : K⟦X⟧) ^ carry w a * phaseMat p g a b =
      (X : K⟦X⟧) ^ carry w b * phaseMat p g (reflect p w hw b) (reflect p w hw a) := by
  ext n
  rw [coeff_X_pow_mul', coeff_X_pow_mul', coeff_phaseMat, coeff_phaseMat]
  have ha := a.2
  have hb := b.2
  simp only [reflect_apply, reflectFun, carry]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · by_cases h1 : (a : ℕ) ≤ w <;> by_cases h2 : (b : ℕ) ≤ w <;> simp only [h1, h2, ↓reduceIte] <;>
      simp only [Nat.zero_sub, Nat.sub_zero, Nat.zero_mul, Nat.zero_add] <;>
      split_ifs <;> first | rfl | (exfalso; omega) |
        exact congrArg (fun x => (coeff x) g) (by omega)
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    by_cases h1 : (a : ℕ) ≤ w <;> by_cases h2 : (b : ℕ) ≤ w <;> simp only [h1, h2, ↓reduceIte] <;>
      simp only [Nat.succ_sub_one, Nat.sub_zero, Nat.succ_mul] <;> generalize m * p = P <;>
      split_ifs <;> first | rfl | (exfalso; omega) |
        exact congrArg (fun x => (coeff x) g) (by omega)

theorem carry_reflect (hw : w < p) (i : Fin p) :
    carry w ((reflect p w hw i : Fin p) : ℕ) = carry w i := by
  have := i.2
  simp only [reflect_apply, reflectFun, carry]
  split_ifs <;> omega

/-- **Multiplication on `𝒜` is self-adjoint for `[z^w] x y`.**  Over a field `F` into which `K⟦t⟧`
maps with `t ≠ 0` (for instance `K((t))`), `M_g† = M_g` for the monomial Gram matrix
`G_{i, σ i} = t^{e_i}`. -/
theorem dag_phaseMat {F : Type*} [Field F] (ι : K⟦X⟧ →+* F) (hX : ι X ≠ 0) (hw : w < p)
    (g : K⟦X⟧) :
    dag (reflect p w hw) (fun i => Units.mk0 (ι X ^ carry w i) (pow_ne_zero _ hX))
        ((phaseMat p g).map ι) = (phaseMat p g).map ι := by
  ext a b
  rw [dag_apply]
  have key := congrArg ι (phaseMat_reflect hw g a b)
  simp only [map_mul, map_pow] at key
  have e1 : (reflect p w hw).symm b = reflect p w hw b := rfl
  have e2 : (reflect p w hw).symm a = reflect p w hw a := rfl
  rw [e1, e2]
  simp only [Matrix.map_apply, Units.val_mk0, Units.val_inv_eq_inv_val, carry_reflect]
  have h1 : ι X ^ carry w (a : ℕ) ≠ 0 := pow_ne_zero _ hX
  have h2 : ι X ^ carry w (b : ℕ) ≠ 0 := pow_ne_zero _ hX
  field_simp
  linear_combination -key

theorem laurent_X_ne_zero : (HahnSeries.ofPowerSeries ℤ K) (X : K⟦X⟧) ≠ 0 := by
  rw [HahnSeries.ofPowerSeries_X]
  exact HahnSeries.single_ne_zero one_ne_zero

/-- A padded inverse stays a padded inverse under a ring homomorphism. -/
theorem isPaddedInverse_map {R S : Type*} [CommRing R] [CommRing S] {n : Type*} [Fintype n]
    [DecidableEq n] (f : R →+* S) {M L : Matrix n n R} {C I : Finset n}
    (h : SkewRestorationClock.Operators.IsPaddedInverse M L C I) :
    SkewRestorationClock.Operators.IsPaddedInverse (M.map f) (L.map f) C I where
  row_eq_zero c hc i := by simp [h.row_eq_zero c hc i]
  col_eq_zero c i hi := by simp [h.col_eq_zero c i hi]
  left c hc c' hc' := by
    have := congrArg f (h.left c hc c' hc')
    simp only [map_sum, map_mul, Matrix.map_apply] at this ⊢
    rw [this]; split_ifs <;> simp
  right i hi i' hi' := by
    have := congrArg f (h.right i hi i' hi')
    simp only [map_sum, map_mul, Matrix.map_apply] at this ⊢
    rw [this]; split_ifs <;> simp

/-- **The turned strip.**  If `L` is a padded inverse of `M_𝓗` over `K⟦t⟧` for the neutral
selections `(C, I)`, then over `K((t))` the adjoint `L†` is a padded inverse of `M_𝓗` for the
reflected, swapped selections `(σ I, σ C)`, `σ i = w - i`. -/
theorem turned_paddedInverse (hw : w < p) {H : K⟦X⟧} {L : Matrix (Fin p) (Fin p) K⟦X⟧}
    {C I : Finset (Fin p)}
    (hL : SkewRestorationClock.Operators.IsPaddedInverse (phaseMat p H) L C I) :
    SkewRestorationClock.Operators.IsPaddedInverse
      ((phaseMat p H).map (HahnSeries.ofPowerSeries ℤ K))
      (dag (reflect p w hw)
        (fun i => Units.mk0 ((HahnSeries.ofPowerSeries ℤ K) X ^ carry w i)
          (pow_ne_zero _ laurent_X_ne_zero))
        (L.map (HahnSeries.ofPowerSeries ℤ K)))
      (I.map (reflect p w hw).toEmbedding) (C.map (reflect p w hw).toEmbedding) :=
  isPaddedInverse_dag (dag_phaseMat _ laurent_X_ne_zero hw H) (isPaddedInverse_map _ hL)

end SkewRestorationClock.Domino
