/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/PrefixAlg.lean (dependency closure of the cell admission)
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Fintype.Card

/-!
# A right inverse of a square selection is a two-sided inverse

For finite sets `Cs, Is` of equal cardinality, a matrix `R` supported on `Cs × Is` with
`Σ_{c ∈ Cs} Q i c R c i' = [i = i']` on `Is × Is` also satisfies `Σ_{i ∈ Is} R c i Q i c' =
[c = c']` on `Cs × Cs`, and `Q` has trivial kernel on vectors supported on `Cs`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open Matrix Finset

theorem sq_left_of_right {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K]
    (Cs Is : Finset ι) (hcard : Cs.card = Is.card) (Q R : ι → ι → K)
    (hR : ∀ i ∈ Is, ∀ i' ∈ Is, ∑ c ∈ Cs, Q i c * R c i' = if i = i' then 1 else 0) :
    (∀ c ∈ Cs, ∀ c' ∈ Cs, ∑ i ∈ Is, R c i * Q i c' = if c = c' then 1 else 0) ∧
    (∀ y : ι → K, (∀ i ∈ Is, ∑ c ∈ Cs, Q i c * y c = 0) → ∀ c ∈ Cs, y c = 0) := by
  classical
  have hcard' : Fintype.card {c // c ∈ Cs} = Fintype.card {i // i ∈ Is} := by simpa using hcard
  let e : {c // c ∈ Cs} ≃ {i // i ∈ Is} := Fintype.equivOfCardEq hcard'
  let Qm : Matrix {i // i ∈ Is} {i // i ∈ Is} K := fun i j => Q i (e.symm j)
  let Rm : Matrix {i // i ∈ Is} {i // i ∈ Is} K := fun j i => R (e.symm j) i
  have h1 : Qm * Rm = 1 := by
    ext i i'
    rw [Matrix.mul_apply]
    have : ∑ j : {i // i ∈ Is}, Q i (e.symm j) * R (e.symm j) i' =
        ∑ c : {c // c ∈ Cs}, Q i c * R c i' :=
      e.symm.sum_comp (fun c => Q i c * R c i')
    simp only [Qm, Rm]
    rw [this, Finset.sum_coe_sort Cs (fun c => Q i c * R c i'), hR i i.2 i' i'.2,
      Matrix.one_apply]
    by_cases h : i = i'
    · subst h; simp
    · have h' : (i : ι) ≠ i' := fun hh => h (Subtype.ext hh)
      rw [if_neg h', if_neg h]
  have h2 : Rm * Qm = 1 := mul_eq_one_comm.mp h1
  refine ⟨fun c hc c' hc' => ?_, fun y hy c hc => ?_⟩
  · have := congrFun (congrFun h2 (e ⟨c, hc⟩)) (e ⟨c', hc'⟩)
    rw [Matrix.mul_apply] at this
    simp only [Rm, Qm, Equiv.symm_apply_apply] at this
    rw [← Finset.sum_coe_sort Is (fun i => R c i * Q i c')]
    rw [this, Matrix.one_apply]
    by_cases h : c = c'
    · subst h; simp
    · have h' : e ⟨c, hc⟩ ≠ e ⟨c', hc'⟩ := fun hh => h (by simpa using e.injective hh)
      rw [if_neg h', if_neg h]
  · let y' : {i // i ∈ Is} → K := fun j => y (e.symm j)
    have hy' : Qm *ᵥ y' = 0 := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Qm, y', Pi.zero_apply]
      have : ∑ j : {i // i ∈ Is}, Q i (e.symm j) * y (e.symm j) =
          ∑ c : {c // c ∈ Cs}, Q i c * y c :=
        e.symm.sum_comp (fun c => Q i c * y c)
      rw [this, Finset.sum_coe_sort Cs (fun c => Q i c * y c)]
      exact hy i i.2
    have h3 : y' = 0 := by
      have := congrArg (fun v => Rm *ᵥ v) hy'
      simp only [Matrix.mulVec_mulVec, h2, Matrix.one_mulVec, Matrix.mulVec_zero] at this
      exact this
    have := congrFun h3 (e ⟨c, hc⟩)
    simpa [y'] using this

end SkewRestorationClock.Domino
