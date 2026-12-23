/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleReflection

/-!
# A concrete run: the hypotheses of `gap_run_returns` are jointly satisfiable

The hypotheses of `gap_run_returns` (node equation, edge and self equations at every shift `q`,
the two zero ends) are satisfied by a run of length `L = 2` on `2 × 2` blocks with a nonzero
strictly lower defect: `A₁ = (0, X, 0)` and `A₂ = -A₁` along the run, `X = E₁₀`, the references
`F₁ = F₂ = 0`, the Toeplitz shifts `τ q = δ_q` (the identity matrices), and zero connection
matrices.  The conclusion (the upper triangle of `A₁ - F₁` vanishes) holds and is checked against
the concrete matrices.  The run is the smallest one with `d = 2` whose defect is not zero, so the
statement is not satisfied only by the trivial run.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewCornerDescent.Matrix

section Instance

variable {X : CornerGluing.Diagram} {hX : CornerGluing.IsConnectedSkew X}
  (c : SelectedCoordinate X hX)

/-- The strictly lower unit `E₁₀` on `Fin 2`. -/
def lowerUnit (K : Type*) [CommRing K] : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun i j => if i = 1 ∧ j = 0 then 1 else 0

theorem lowerUnit_sq {K : Type*} [CommRing K] : lowerUnit K * lowerUnit K = 0 := by
  ext i j
  simp only [lowerUnit, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp

/-- The run `(0, X, 0)`. -/
def instRun (K : Type*) [CommRing K] : ℕ → Matrix (Fin 2) (Fin 2) K :=
  fun i => if i = 1 then lowerUnit K else 0

/-- The shift `T_q` for `q < 2` on `Fin 2`: the identity at `q = 0`, `E₁₀` at `q = 1`. -/
theorem toeplitzLower_delta {K : Type*} [CommRing K] (q : ℕ) (hq : q < 2) :
    Shields.toeplitzLower (fun r : ℕ => if q = r then (1 : K) else 0) 2 =
      if q = 0 then 1 else lowerUnit K := by
  interval_cases q
  · ext i j
    rw [Shields.toeplitzLower_apply]
    fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply]
  · ext i j
    rw [Shields.toeplitzLower_apply]
    fin_cases i <;> fin_cases j <;> simp [lowerUnit]

end Instance

/-- **The hypotheses of `gap_run_returns` are satisfiable by a run with a nonzero defect.** -/
theorem gap_run_hypotheses_satisfiable {X : CornerGluing.Diagram}
    {hX : CornerGluing.IsConnectedSkew X} (c : SelectedCoordinate X hX) :
    ∃ (A₁ A₂ : ℕ → Matrix (Fin 2) (Fin 2) (OtherField c.top))
      (F₁ F₂ : Matrix (Fin 2) (Fin 2) (OtherField c.top)),
      (A₁ 1 - F₁ ≠ 0) ∧
      (∀ q < 2, ∀ i < 2,
        pathEdge (Shields.toeplitzLower (fun r : ℕ => if q = r then (1 : OtherField c.top) else 0) 2)
          0 (A₁ (0 + i)) (A₁ (0 + i + 1)) +
        pathEdge (Shields.toeplitzLower (fun r : ℕ => if q = r then (1 : OtherField c.top) else 0) 2)
          0 (A₂ (0 + i)) (A₂ (0 + i + 1)) =
        pathEdge (Shields.toeplitzLower (fun r : ℕ => if q = r then (1 : OtherField c.top) else 0) 2)
          0 F₁ F₁ +
        pathEdge (Shields.toeplitzLower (fun r : ℕ => if q = r then (1 : OtherField c.top) else 0) 2)
          0 F₂ F₂) ∧
      (∀ q < 2, ∀ i ≤ 2,
        tracePair (Shields.toeplitzLower (fun r : ℕ => if q = r then (1 : OtherField c.top) else 0) 2)
            (Shields.toeplitzLower (fun r : ℕ => if q = r then (1 : OtherField c.top) else 0) 2)
            (A₁ (0 + i)) (A₁ (0 + i)) +
          tracePair (Shields.toeplitzLower (fun r : ℕ => if q = r then (1 : OtherField c.top) else 0) 2)
            (Shields.toeplitzLower (fun r : ℕ => if q = r then (1 : OtherField c.top) else 0) 2)
            (A₂ (0 + i)) (A₂ (0 + i)) =
        tracePair (Shields.toeplitzLower (fun r : ℕ => if q = r then (1 : OtherField c.top) else 0) 2)
            (Shields.toeplitzLower (fun r : ℕ => if q = r then (1 : OtherField c.top) else 0) 2)
            F₁ F₁ +
          tracePair (Shields.toeplitzLower (fun r : ℕ => if q = r then (1 : OtherField c.top) else 0) 2)
            (Shields.toeplitzLower (fun r : ℕ => if q = r then (1 : OtherField c.top) else 0) 2)
            F₂ F₂) ∧
      (∀ i ≤ 2, A₁ (0 + i) + A₂ (0 + i) = F₁ + F₂) ∧
      A₁ 0 = F₁ ∧ A₁ (0 + 2) = F₁ := by
  refine ⟨instRun _, fun i => -instRun _ i, 0, 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have := congrFun (congrFun (sub_zero (instRun (OtherField c.top) 1) ▸ h) 1) 0
    simp [instRun, lowerUnit] at this
  · intro q hq i hi
    interval_cases i <;> simp [pathEdge, instRun]
  · intro q hq i hi
    rw [toeplitzLower_delta q hq]
    interval_cases i <;> by_cases hq0 : q = 0 <;>
      simp [tracePair, instRun, hq0, ← Matrix.mul_assoc, lowerUnit_sq, Matrix.mul_assoc]
  · intro i _
    simp
  · simp [instRun]
  · simp [instRun]

end SkewRestorationBash
