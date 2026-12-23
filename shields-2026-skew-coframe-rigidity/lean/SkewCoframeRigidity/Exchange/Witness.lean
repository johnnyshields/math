/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewCoframeRigidity.Exchange.Setting
import SkewCoframeRigidity.SpliceExample
import SkewCoframeRigidity.Stationary.TerminalExample

/-!
# Witnesses for the exchange setting

Formalizes `shields-2026-skew-coframe-rigidity.tex`, «Periodic refinements of coframe exchange»
(`sec:periodic-exchange`): the standing hypotheses are satisfiable.

* The equal hooks `(2,1)` and `(2,2)/(1)` of `ex:same-cell-cap` form a nonliteral comparison of
  span `3`; at the generic point `β = (1 - h₂ z²) / (1 - h₁ z)` has `[β]₁ = h₁ ≠ 0`, so `1 ∈ Σ`,
  and `U_A U_{A*} = U_B U_{B*}` is realized with `A* = B`.
* The single-cell diagram is the case `A = B` at span `1`: `Set.Ioo 0 1` is empty and `Σ = ∅`.

These declarations are non-vacuity witnesses and have no consumers.  Sorry-free.
-/

namespace SkewCoframeRigidity.Exchange

open SkewCofactorIndependence SkewCoframeRigidity.Coframe SkewCoframeRigidity Polynomial
open scoped Polynomial Matrix

/-- The equal hooks `(2,1)` and `(2,2)/(1)` as a comparison. -/
def hooksSetting : Setting 1 where
  A := hookA
  B := hookB
  connected_A := ⟨by norm_num, fun i hi => by
    have h0 : i = 0 := by ext; simp only [Fin.val_zero]; omega
    subst h0; simp [hookA]⟩
  connected_B := ⟨by norm_num, fun i hi => by
    have h0 : i = 0 := by ext; simp only [Fin.val_zero]; omega
    subst h0; simp [hookB]⟩
  normalized_A := rfl
  normalized_B := rfl
  schur_eq := hooks_schur_eq

theorem hooksSetting_M : hooksSetting.M = 3 := hookA_span

section Hooks

/-- The generic point of the graph of the equal hooks. -/
noncomputable abbrev pH : Point hooksSetting (GenField hooksSetting) := genericPoint hooksSetting

theorem hooks_U_A : pH.U hookA = 1 - C (pH.h 1) * X := by
  have := hookA_coframeOf pH.h
  rw [pH.h_zero, div_one] at this
  exact this

theorem hooks_U_B : pH.U hookB = 1 - C (pH.h 2) * X ^ 2 := by
  have := hookB_coframeOf pH.h
  rw [pH.h_zero, div_one] at this
  exact this

theorem hooks_beta_one : PowerSeries.coeff 1 pH.beta = pH.h 1 := by
  have h1 := congrArg (PowerSeries.coeff 1) (pH.beta_mul_U)
  have hA : pH.U hooksSetting.A = 1 - C (pH.h 1) * X := hooks_U_A
  have hB : pH.U hooksSetting.B = 1 - C (pH.h 2) * X ^ 2 := hooks_U_B
  rw [hA, hB] at h1
  have hb0 := pH.constantCoeff_beta
  simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ] at h1
  rw [hb0] at h1
  linear_combination h1

theorem hooks_h_one_ne_zero : pH.h 1 ≠ 0 := by
  have := pH.indep.ne_zero (⟨1, by simp [hooksSetting_M]⟩ : Set.Ioo 0 hooksSetting.M)
  exact this

/-- The nonliteral comparison of the equal hooks has `[β]₁ = h₁ ≠ 0`: `1 ∈ Σ`. -/
theorem hooks_one_mem_sigma : 1 ∈ pH.sigma := by
  simp only [Point.sigma, Finset.mem_filter, Finset.mem_Icc, hooks_beta_one]
  exact ⟨⟨le_rfl, by rw [hooksSetting_M]; norm_num⟩, hooks_h_one_ne_zero⟩

/-- `[β]₂ = h₁² - h₂` and `[β]₃ = h₁ (h₁² - h₂)`: the terminal coefficient `[β]₃` is nonzero. -/
theorem hooks_beta_two_three : PowerSeries.coeff 2 pH.beta = pH.h 1 ^ 2 - pH.h 2 ∧
    PowerSeries.coeff 3 pH.beta = pH.h 1 * (pH.h 1 ^ 2 - pH.h 2) := by
  have hA : pH.U hooksSetting.A = 1 - C (pH.h 1) * X := hooks_U_A
  have hB : pH.U hooksSetting.B = 1 - C (pH.h 2) * X ^ 2 := hooks_U_B
  have hb0 := pH.constantCoeff_beta
  have h2 := congrArg (PowerSeries.coeff 2) (pH.beta_mul_U)
  have h3 := congrArg (PowerSeries.coeff 3) (pH.beta_mul_U)
  rw [hA, hB] at h2 h3
  simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, PowerSeries.coeff_X] at h2 h3
  rw [hooks_beta_one] at h2
  have e2 : PowerSeries.coeff 2 pH.beta = pH.h 1 ^ 2 - pH.h 2 := by linear_combination h2
  refine ⟨e2, ?_⟩
  rw [e2] at h3
  linear_combination h3

theorem hooks_three_mem_sigma : 3 ∈ pH.sigma := by
  simp only [Point.sigma, Finset.mem_filter, Finset.mem_Icc, hooks_beta_two_three.2]
  refine ⟨⟨by norm_num, by rw [hooksSetting_M]⟩, mul_ne_zero hooks_h_one_ne_zero ?_⟩
  intro h0
  have hinj := algebraicIndependent_iff_injective_aeval.mp pH.indep
  let i1 : Set.Ioo 0 hooksSetting.M := ⟨1, by simp [hooksSetting_M]⟩
  let i2 : Set.Ioo 0 hooksSetting.M := ⟨2, by simp [hooksSetting_M]⟩
  have hq : MvPolynomial.aeval (R := ℚ) (fun k : Set.Ioo 0 hooksSetting.M => pH.h k)
      (MvPolynomial.X i1 ^ 2 - MvPolynomial.X i2 : MvPolynomial (Set.Ioo 0 hooksSetting.M) ℚ) =
      MvPolynomial.aeval (R := ℚ) (fun k : Set.Ioo 0 hooksSetting.M => pH.h k) 0 := by
    simp only [map_sub, map_pow, MvPolynomial.aeval_X, map_zero]
    exact h0
  have := hinj hq
  have h5 := congrArg (MvPolynomial.eval (fun k : Set.Ioo 0 hooksSetting.M =>
    if k = i1 then (1 : ℚ) else 0)) this
  simp [i1, i2] at h5

/-- `q = 1` for the equal hooks (witness, no consumer). -/
theorem hooks_q : pH.q = 1 := by
  have hne : pH.sigma.Nonempty := ⟨1, hooks_one_mem_sigma⟩
  unfold Point.q
  rw [dite_eq_left hne]
  apply le_antisymm
  · exact Finset.min'_le _ _ hooks_one_mem_sigma
  · have := Finset.min'_mem pH.sigma hne
    simp only [Point.sigma, Finset.mem_filter, Finset.mem_Icc] at this
    exact this.1.1

/-- The half-turn of the hook `A` is the hook `B`: `A* = B` (witness, no consumer). -/
theorem hooks_rotation : hookA.rotation = hookB := by
  unfold BetaDiagram.rotation
  congr 1 <;> funext i <;> fin_cases i <;> simp [BetaDiagram.largestLabel, hookA, hookB]

end Hooks

section Cell

/-- The single-cell diagram compared with itself: the case `A = B` at span `1`. -/
def cellSetting : Setting 0 where
  A := cellCap
  B := cellCap
  connected_A := ⟨by norm_num, fun i hi => by omega⟩
  connected_B := ⟨by norm_num, fun i hi => by omega⟩
  normalized_A := rfl
  normalized_B := rfl
  schur_eq := rfl

theorem cellSetting_M : cellSetting.M = 1 := by
  simp [Setting.M, span, BetaDiagram.largestLabel, cellSetting, cellCap]

/-- At span `1` there are no free letters: `Set.Ioo 0 1` is empty (witness for the boundary of the
`ℕ` parameter `M`, no consumer). -/
theorem cell_Ioo_empty : Set.Ioo 0 cellSetting.M = ∅ := by
  rw [cellSetting_M]; ext x; simp; omega

end Cell

end SkewCoframeRigidity.Exchange
