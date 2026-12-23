-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/Clock/PrivateUnit.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Clock/PrivateUnit.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/Clock/PrivateUnit.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Coincident.Clock.Spec

/-!
# The private blocks of the top matrix are nonsingular at the physical specialization

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:coincident-reader`): "every private block ... is nonzero".

Within one band the top entry of two private residues is the polynomial entry `topPoly`, and at
`t = h_u / ν` it takes the value `ν⁻¹ h_{ρ - κ}` of the sorted real board.  A nonzero sorted
board therefore makes the private block nonsingular over `RF` (`private_det_ne`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open Contacts HahnSeries Polynomial Matrix

theorem hSeries_neg_zero {hr : ℤ → ℝ} (hneg : ∀ k < 0, hr k = 0) {d : ℤ} (hd : d < 0) :
    hSeries hr d = 0 := by
  simp [hSeries, hd.ne, hneg d hd]

/-- The value at `t = h_u / ν` of the polynomial entry of two residues of one band. -/
theorem eval_topPoly_band (hr : ℤ → ℝ) (hneg : ∀ k < 0, hr k = 0) {g u : ℕ} (hg : 0 < g)
    {β γ : ℕ} (h : β / g = γ / g) :
    (topPoly hr g u β γ).eval (hSeries hr u / nu) =
      nu⁻¹ * hSeries hr (((β % g : ℕ) : ℤ) - ((γ % g : ℕ) : ℤ)) := by
  have hb := Nat.div_add_mod β g
  have hc := Nat.div_add_mod γ g
  have hb' := Nat.mod_lt β hg
  have hc' := Nat.mod_lt γ hg
  rw [h] at hb
  generalize g * (γ / g) = Q at hb hc
  unfold topPoly
  by_cases h1 : β % g < γ % g
  · rw [if_pos (Or.inr h1), eval_zero, hSeries_neg_zero hneg (by omega), mul_zero]
  · have h2 : ¬ β < γ := by omega
    rw [if_neg (by tauto)]
    have hm : β - γ < g := by omega
    rw [eval_hpoly_low hr hm, div_eq_inv_mul]
    congr 2
    omega

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **A private block of the top matrix is nonsingular.**  For rows `ρ'` and columns `κ''` in one
band `a`, with injective residues and a nonzero sorted board of the residues, the matrix of top
entries at the physical specialization has nonzero determinant. -/
theorem private_det_ne (hr : ℤ → ℝ) (hneg : ∀ k < 0, hr k = 0) {g u : ℕ} (hg : 0 < g) (hu : 0 < u)
    (ρ' κ'' : ι → ℕ) {a : ℕ} (hρa : ∀ i, ρ' i / g = a) (hκa : ∀ i, κ'' i / g = a)
    (hρi : Function.Injective fun i => ((ρ' i % g : ℕ) : ℤ))
    (hκi : Function.Injective fun i => ((κ'' i % g : ℕ) : ℤ))
    (hs : sdet hr (Finset.univ.image fun i => ((ρ' i % g : ℕ) : ℤ))
      (Finset.univ.image fun i => ((κ'' i % g : ℕ) : ℤ)) ≠ 0) :
    (Matrix.of fun i j => topE g u (loS hr u) xS (ρ' i) (κ'' j) : Matrix ι ι RF).det ≠ 0 := by
  have e : (Matrix.of fun i j => topE g u (loS hr u) xS (ρ' i) (κ'' j) : Matrix ι ι RF) =
      (Matrix.of fun i j => topPoly hr g u (ρ' i) (κ'' j)).map (aeval (RatFunc.X : RF)) := by
    ext i j; simp [topE_eq_aeval hr g u hu]
  rw [e]
  refine det_aeval_ne_zero _ (hSeries hr u / nu) ?_
  refine det_ne_zero_of_sdet hr (R := fun i => ((ρ' i % g : ℕ) : ℤ))
    (C := fun i => ((κ'' i % g : ℕ) : ℤ)) hρi hκi (inv_ne_zero nu_ne_zero) _ ?_ hs
  intro i j
  simp only [Matrix.map_apply, Matrix.of_apply, coe_evalRingHom]
  exact eval_topPoly_band hr hneg hg (by rw [hρa, hκa])

end SkewRibbonPeriod
