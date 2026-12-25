/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.LinearAlgebra.Matrix.Block
import SkewRestorationClock.Domino.Phases
import SkewExistenceAyb.PhaseCoords.Instantaneous

/-!
# The heat in the phase module

`subsec:phase-coordinates`: the heat is the second direct signal divided by the first.  In the phase
module its phases solve the linear system of multiplication by the first signal, whose matrix is
unitriangular at `T = 0`.  Hence the phases of the heat, and the matrix of multiplication by the
heat, are regular at `T = 0` and obey the differentiation rule of `eq:instantaneous` whenever the
phases of the two direct signals do.
-/

namespace SkewExistenceAyb.PhaseCoords

open PowerSeries Finset Matrix SkewRestorationClock.Domino

variable {K : Type*} [Field K] {f : ℕ}

/-- At `T = 0` multiplication by `g` is the lower triangular matrix of the first `f` coefficients.
-/
theorem constantCoeff_phaseMat (g : K⟦X⟧) (j i : Fin f) :
    constantCoeff (phaseMat f g j i) = if (i : ℕ) ≤ j then coeff ((j : ℕ) - i) g else 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_phaseMat]
  simp

/-- At `T = 0` the determinant of multiplication by `g` is the `f`-th power of its head. -/
theorem det_constantCoeff_phaseMat (g : K⟦X⟧) :
    ((phaseMat f g).map (constantCoeff (R := K))).det = constantCoeff g ^ f := by
  rw [det_of_isLowerTriangular]
  · conv_rhs => rw [← Fin.prod_const f (constantCoeff g)]
    refine prod_congr rfl fun i _ => ?_
    rw [map_apply, constantCoeff_phaseMat, ite_eq_left le_rfl, Nat.sub_self,
      coeff_zero_eq_constantCoeff_apply]
  · intro i j hij
    have h : (i : ℕ) < j := hij
    rw [map_apply, constantCoeff_phaseMat, ite_eq_right (by omega)]

/-- The entries of the matrix of multiplication, through the phases: a wrap costs one power
of `T`. -/
theorem phaseMat_eq_phase (g : K⟦X⟧) (j i : Fin f) :
    phaseMat f g j i =
      if (i : ℕ) ≤ j then phase f g ((j : ℕ) - i) else X * phase f g (f + j - i) := by
  have := i.isLt
  ext n
  rw [coeff_phaseMat]
  by_cases c : (i : ℕ) ≤ j
  · rw [ite_eq_left c, ite_eq_left (show (i : ℕ) ≤ n * f + j by omega), coeff_phase,
      show n * f + (j : ℕ) - i = n * f + (j - i) by omega]
  rw [ite_eq_right c]
  rcases n with _ | m
  · rw [ite_eq_right (by omega), coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_X,
      zero_mul]
  have e : (m + 1) * f = m * f + f := Nat.succ_mul m f
  rw [ite_eq_left (show (i : ℕ) ≤ (m + 1) * f + j by omega), coeff_succ_X_mul, coeff_phase]
  have := i.isLt
  rw [show (m + 1) * f + (j : ℕ) - i = m * f + (f + j - i) by omega]

/-- **The heat from the direct signals**: the phases of `H` solve the system of multiplication by
the first signal `U` with the phases of the second signal `V = H U` on the right. -/
theorem phaseMat_mulVec_heat {H U V : K⟦X⟧} (h : V = H * U) :
    phaseMat f U *ᵥ (fun i : Fin f => phase f H i) = fun j : Fin f => phase f V j := by
  funext j
  rw [h, mul_comm H U, phase_mul]
  rfl

/-- **The heat is retimed.**  If the phases of the two direct signals obey the rule of
`eq:instantaneous`, so does the matrix of multiplication by the heat. -/
theorem retimed_phaseMat_heat {N : ℕ} {δ : ℕ → Derivation ℤ K K} {H U V : K⟦X⟧} (h : V = H * U)
    (hU : constantCoeff U ≠ 0) {Uψ Vψ : Fin f → K⟦X⟧}
    (dU : ∀ i : Fin f, Retimed N δ (phase f U i) (Uψ i))
    (dV : ∀ i : Fin f, Retimed N δ (phase f V i) (Vψ i)) :
    ∃ Mψ : Matrix (Fin f) (Fin f) K⟦X⟧, ∀ j i, Retimed N δ (phaseMat f H j i) (Mψ j i) := by
  have xr : ∀ (φ ψ : K⟦X⟧), Retimed N δ φ ψ → Retimed N δ (X * φ) (X * ψ) := by
    intro φ ψ hφ
    have x0 : Retimed N δ (X : K⟦X⟧) 0 := Retimed.const fun l i => by
      rw [coeff_X]
      split_ifs <;> simp
    have := x0.mul hφ
    rwa [zero_mul, add_zero] at this
  -- entries of a multiplication matrix from retimed phases
  have entries : ∀ (g : K⟦X⟧) (gψ : Fin f → K⟦X⟧), (∀ i : Fin f, Retimed N δ (phase f g i) (gψ i)) →
      ∀ j i : Fin f, ∃ ψ, Retimed N δ (phaseMat f g j i) ψ := by
    intro g gψ dg j i
    have := i.isLt
    have := j.isLt
    rw [phaseMat_eq_phase]
    split_ifs with c
    · exact ⟨_, dg ⟨(j : ℕ) - i, by omega⟩⟩
    · exact ⟨_, xr _ _ (dg ⟨f + j - i, by omega⟩)⟩
  choose Mψ hM using entries U Uψ dU
  have h0 : IsUnit ((phaseMat f U).map (constantCoeff (R := K))).det := by
    rw [det_constantCoeff_phaseMat]
    exact isUnit_iff_ne_zero.2 (pow_ne_zero _ hU)
  have sol := retimed_solution (δ := δ) (Mψ := Matrix.of Mψ) h0 (phaseMat_mulVec_heat h)
    (fun j i => hM j i) dV
  choose N hN using entries H _ sol
  exact ⟨Matrix.of N, hN⟩

end SkewExistenceAyb.PhaseCoords
