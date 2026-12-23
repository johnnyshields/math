-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Contacts/Leading/DetLift.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Contacts/Leading/DetLift.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Contacts/Leading/DetLift.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Contacts.Leading.Unconditional

/-!
# Nonvanishing of a Jacobi--Trudi board with `h_0 = ν` over the Laurent series

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Same-core contact currents"
(`app:contacts`): the proper matrix of a restored diagram, with the entry `ν` on every diagonal
position, is invertible over `ℝ⟦ν⁻¹⟧` once the real board with `h_0 = hr 0` has nonzero
determinant.  The determinant is a real polynomial in `ν`; its evaluation at `hr 0` is the real
determinant, so the polynomial is nonzero, and `ν ↦ single (-1) 1` is injective on polynomials.

Sorry-free.
-/

namespace SkewRibbonPeriod

namespace Contacts

open Polynomial HahnSeries Finset

theorem nu_pow (k : ℕ) : nu ^ k = HahnSeries.single (-(k : ℤ)) (1 : ℝ) := by
  induction k with
  | zero => simp [HahnSeries.single_zero_one]
  | succ k ih =>
    rw [pow_succ, ih, nu, HahnSeries.single_mul_single]
    simp only [mul_one]
    congr 1
    push_cast; ring

/-- Substitution of `ν` into a real polynomial. -/
noncomputable def substNu : ℝ[X] →+* HahnSeries ℤ ℝ :=
  Polynomial.eval₂RingHom (HahnSeries.C : ℝ →+* HahnSeries ℤ ℝ) nu

theorem substNu_coeff (p : ℝ[X]) (k : ℕ) : (substNu p).coeff (-(k : ℤ)) = p.coeff k := by
  unfold substNu
  rw [Polynomial.coe_eval₂RingHom, eval₂_eq_sum_range, coeff_sum_series]
  have e : ∀ i : ℕ, (HahnSeries.C (p.coeff i) * nu ^ i).coeff (-(k : ℤ)) =
      if i = k then p.coeff i else 0 := by
    intro i
    rw [nu_pow, HahnSeries.C_apply, HahnSeries.single_mul_single]
    by_cases h : i = k
    · subst h; simp
    · have : -(k : ℤ) ≠ -(i : ℤ) := by omega
      simp only [zero_add, h, if_false]
      exact HahnSeries.coeff_single_of_ne this
  refine (Finset.sum_congr rfl (fun i _ => e i)).trans ?_
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · simp only [Finset.mem_range, not_lt] at h
    exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

theorem substNu_injective : Function.Injective substNu := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  ext k
  have := substNu_coeff p k
  rw [hp, HahnSeries.coeff_zero] at this
  simpa using this.symm

variable {n : ℕ}

/-- The board `(h_{u i - v j})` with `h_0 = ν`, over the Laurent series. -/
noncomputable def nuBoard (hr : ℤ → ℝ) (u v : Fin n → ℤ) : Matrix (Fin n) (Fin n) (HahnSeries ℤ ℝ) :=
  Matrix.of fun i j => hSeries hr (u i - v j)

theorem nuBoard_det_ne_zero (hr : ℤ → ℝ) (u v : Fin n → ℤ) (hu : Function.Injective u)
    (hv : Function.Injective v) (hne : (board hr u v).det ≠ 0) : (nuBoard hr u v).det ≠ 0 := by
  classical
  set Mp : Matrix (Fin n) (Fin n) ℝ[X] :=
    Matrix.of fun i j => if u i = v j then X else C (hr (u i - v j)) with hMp
  have hmap : Mp.map substNu = nuBoard hr u v := by
    ext i j
    by_cases h : u i = v j
    · simp [hMp, nuBoard, hSeries, h, nu, substNu]
    · simp [hMp, nuBoard, hSeries, h, sub_ne_zero.mpr h, substNu]
  have hev : (Mp.map (eval (hr 0))).det = (board hr u v).det := by
    congr 1
    ext i j
    by_cases h : u i = v j
    · simp [hMp, board, h]
    · simp [hMp, board, h]
  have hp : Mp.det ≠ 0 := by
    intro h0
    have : (Mp.map (eval (hr 0))).det = 0 := by
      have := RingHom.map_det (Polynomial.evalRingHom (hr 0)) Mp
      rw [h0, map_zero] at this
      exact this.symm
    exact hne (hev ▸ this)
  intro h
  apply hp
  apply substNu_injective
  rw [map_zero, ← h, ← hmap]
  exact RingHom.map_det substNu Mp

end Contacts

end SkewRibbonPeriod
