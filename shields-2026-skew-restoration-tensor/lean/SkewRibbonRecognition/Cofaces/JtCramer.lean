-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/JtCramer.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/JtCramer.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/JtCramer.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.CofaceGeneric

/-!
# The residual of a square Jacobi-Trudi system by Cramer's rule

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-zero`, `ph:source-chart`: if
`g` is a vector with `g_{j₀} = 1` and the board `JT(ξ, ζ)` satisfies `JT · g = R e_{i₀}`, then
`R · (±det JT(ξ ∖ ξ_{i₀}, ζ ∖ ζ_{j₀})) = det JT(ξ, ζ)`.  For the ordinary chart `g` is the
denominator coefficient vector, `i₀` the row `r + s` and `R = R_1`.

* `residual_mul_minor`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix
open scoped Matrix

variable {K : Type*} [Field K]

/-- **Cramer's rule for the residual.** -/
theorem residual_mul_minor {k : ℕ} (h : ℤ → K) (ξ ζ : Fin (k + 1) → ℤ) (g : Fin (k + 1) → K)
    (i0 j0 : Fin (k + 1)) (R : K) (hg : g j0 = 1)
    (hrows : ∀ i, ∑ j, h (ξ i - ζ j) * g j = if i = i0 then R else 0) :
    R * ((-1) ^ ((i0 : ℕ) + (j0 : ℕ)) *
        (jtG h (fun a => ξ (i0.succAbove a)) (fun b => ζ (j0.succAbove b))).det) =
      (jtG h ξ ζ).det := by
  classical
  set M := jtG h ξ ζ with hM
  have hMg : M *ᵥ g = fun i => if i = i0 then R else 0 := by
    funext i
    simp only [Matrix.mulVec, dotProduct, hM, jtG, Matrix.of_apply]
    exact hrows i
  have h1 : (adjugate M * M) *ᵥ g = M.det • g := by
    rw [adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [← Matrix.mulVec_mulVec, hMg] at h1
  have h2 := congrFun h1 j0
  have e : (adjugate M *ᵥ fun i => if i = i0 then R else 0) j0 = adjugate M j0 i0 * R := by
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single i0]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [e, Pi.smul_apply, hg, smul_eq_mul, mul_one] at h2
  rw [adjugate_fin_succ_eq_det_submatrix] at h2
  have hsub : M.submatrix i0.succAbove j0.succAbove =
      jtG h (fun a => ξ (i0.succAbove a)) (fun b => ζ (j0.succAbove b)) := by
    ext a b; simp [hM, jtG]
  rw [hsub] at h2
  rw [← h2]
  ring

end SkewRibbonRecognition
