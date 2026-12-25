/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.PhaseCoords.ReverseSort

/-!
# A witness for the static form

The bundle `StaticForm` is satisfiable, over polynomials in independent static coefficients, for
every ratio with coefficients in the base ring, all horizons, and constant lists in each class.
-/

namespace SkewExistenceAyb.PhaseCoords

open PowerSeries Finset

/-- One donor with static series `F`, and as opposed coordinate the static series of a second
argument. -/
theorem staticForm_nonempty {R : Type*} [CommRing R] [Nontrivial R] (b : PowerSeries R)
    (c : Fin 2 → ℤ) (h : Fin 2 → ℕ) (cs : ℤ) (hs : ℕ) :
    Nonempty (StaticForm ({0} : Finset (Fin 2)) 0
      (PowerSeries.map (MvPolynomial.C : R →+* MvPolynomial (Fin 2 × ℕ) R) b)
      (fun γ _ => c γ) (fun γ _ => c γ) h (fun _ => cs) (fun _ => cs) hs) := by
  have const : ∀ (j : Fin 2) (l : ℕ) (x : PowerSeries R) (i : ℕ),
      staticDeriv j l (coeff i (PowerSeries.map (MvPolynomial.C : R →+* MvPolynomial (Fin 2 × ℕ) R)
          x))
        = 0 := by
    intro j l x i
    rw [PowerSeries.coeff_map, staticDeriv_apply, MvPolynomial.pderiv_C]
  have zero : ∀ (j : Fin 2) (l i : ℕ),
      staticDeriv (R := R) j l (coeff i (0 : PowerSeries (MvPolynomial (Fin 2 × ℕ) R))) = 0 :=
    fun j l i => by rw [map_zero, map_zero]
  have one : ∀ (j : Fin 2) (l i : ℕ),
      staticDeriv (R := R) j l (coeff i (1 : PowerSeries (MvPolynomial (Fin 2 × ℕ) R))) = 0 :=
    fun j l i => by
      rw [PowerSeries.coeff_one]
      split_ifs <;> simp
  have r0 : ∀ j : Fin 2, Retimed (h 0 + 1) (staticDeriv (R := R) j) 0 0 :=
    fun j => Retimed.const (zero j)
  have r1 : ∀ j : Fin 2, Retimed (h 0 + 1) (staticDeriv (R := R) j) 1 0 :=
    fun j => Retimed.const (one j)
  refine ⟨{
    P := 1, Q := 1, Φs := 0, Ps := 0, Φs1 := 0, Φs2 := 0
    F := fun _ => staticSeries 0, Φ := fun _ => staticSeries 1
    Φ1 := fun _ => 0, Φj := fun _ => 1, Φ2 := fun _ => 0
    δd := staticDeriv 0, δj := staticDeriv 1
    mem := mem_singleton_self _
    zero := ?_
    db := fun l i => const 0 l b i
    jb := fun l i => const 1 l b i
    dP := one 0, jP := one 1, dQ := one 0, jQ := one 1, dPs := zero 0, jPs := zero 1
    dF := fun γ hγ => ?_, jF := fun _ _ => ?_, dΦ := fun _ _ => ?_, jΦ := fun _ _ => ?_
    jΦ1 := fun _ _ => r0 1, dΦs := r0 0, jΦs1 := r0 1
    P0 := by simp, Q0 := by simp, Φ0 := by simp }⟩
  · have van : ∀ (x y : PowerSeries (MvPolynomial (Fin 2 × ℕ) R)) (d : ℤ) (n : ℕ),
        coeff n (y * sortOp (PowerSeries.map MvPolynomial.C b) (fun _ => d) (fun _ => d) x) = 0 :=
            by
      intro x y d n
      rw [coeff_mul]
      refine sum_eq_zero fun p hp => ?_
      rw [HasAntidiagonal.mem_antidiagonal] at hp
      rw [sortOp_of_const _ _ (h := n) (c := d) (fun _ _ => ⟨rfl, rfl⟩) (by omega), mul_zero]
    rw [inverseSum, sum_eq_zero fun _ _ => van _ _ _ _, van, add_zero]
  · rw [mem_singleton] at hγ
    subst hγ
    exact retimed_staticSeries 0 0
  · exact retimed_staticSeries 0 1
  · exact retimed_staticSeries 1 0
  · exact retimed_staticSeries 1 1

end SkewExistenceAyb.PhaseCoords
