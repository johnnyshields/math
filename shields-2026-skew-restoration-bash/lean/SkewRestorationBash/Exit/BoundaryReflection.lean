/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.ReflectionKit

/-!
# The algebra of the boundary reflection (`a20energy:boundary`)

Let `ψ = refl (G C)` be the reflection of the two native caps `G`, `C` (lower Toeplitz, hence
commuting and fixed by `revConj`).  The short-cap equation
`C (P_r - Q) G + G (P_{r'} - Q)^† C = 0` normalizes to `ψ(X_r) = -X_{r'}`
(`boundary_reflection_of_cap_equation`), and `ψ(R_q(A, B)) = R_q(-ψ B, -ψ A)` carries the observed
equation `R_q(X_{t+1}, 0) = 0` to `R_q(0, X_j) = 0` (`boundary_return`).

This module is the algebra only.  The cap equation itself (the reflected splice correction, the raw
ceilings and the injective lift through the selected prime), the skew relation `ψ(D_*) = -D_*`
for the native central operators, and the observed equation are hypotheses.
-/

open scoped Matrix

namespace SkewRestorationBash

variable {d : ℕ} {K : Type*} [CommRing K]

theorem revConj_zero : revConj (0 : Matrix (Fin d) (Fin d) K) = 0 := by
  ext i j; simp

theorem refl_zero (M : Matrix (Fin d) (Fin d) K) : refl M 0 = 0 := by
  unfold refl; rw [revConj_zero]; simp

/-- **The reflection of the short-cap defects.**  The cap equation `C V₁ G + G V₂^† C = 0`, with the
caps invertible, commuting and fixed by the reversed transpose, gives `ψ(G⁻¹ V₁ G) = -G⁻¹ V₂ G`. -/
theorem boundary_reflection_of_cap_equation (G C : Matrix (Fin d) (Fin d) K)
    (hG : IsUnit G.det) (hC : IsUnit C.det) (hGr : revConj G = G) (hCr : revConj C = C)
    (hGC : Commute G C) (V₁ V₂ : Matrix (Fin d) (Fin d) K)
    (h : C * V₁ * G + G * revConj V₂ * C = 0) :
    refl (G * C) (G⁻¹ * V₁ * G) = -(G⁻¹ * V₂ * G) := by
  rw [refl_conj G C hG hC hGr]
  have hdet : IsUnit (G * C).det := by rw [Matrix.det_mul]; exact hG.mul hC
  have h' := congrArg revConj h
  rw [revConj_add, revConj_mul, revConj_mul, revConj_mul, revConj_mul, revConj_revConj, hGr, hCr,
    show revConj (0 : Matrix (Fin d) (Fin d) K) = 0 from revConj_zero] at h'
  -- `h' : G V₁^† C + C V₂ G = 0`
  have e : (G * C) * (C⁻¹ * revConj V₁ * C + G⁻¹ * V₂ * G) = 0 := by
    have h1 : (G * C) * (C⁻¹ * revConj V₁ * C) = G * revConj V₁ * C := by
      calc _ = G * (C * C⁻¹) * revConj V₁ * C := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [Matrix.mul_nonsing_inv _ hC]; simp
    have h2 : (G * C) * (G⁻¹ * V₂ * G) = C * V₂ * G := by
      calc _ = (G * C * G⁻¹) * V₂ * G := by simp only [Matrix.mul_assoc]
        _ = (C * G * G⁻¹) * V₂ * G := by rw [hGC.eq]
        _ = _ := by rw [Matrix.mul_assoc C G, Matrix.mul_nonsing_inv _ hG]; simp
    rw [Matrix.mul_add, h1, h2]
    simpa only [Matrix.mul_assoc] using h'
  have hz : C⁻¹ * revConj V₁ * C + G⁻¹ * V₂ * G = 0 := by
    have := congrArg (fun Y => (G * C)⁻¹ * Y) e
    simpa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet] using this
  exact eq_neg_of_add_eq_zero_left hz

/-- **The boundary return.**  With `ψ(D) = -D`, `ψ(T) = T`, `ψ(K) = K` and the reflection
`ψ(X₁) = -X_j`, the observed equation `R_q(X₁, 0) = 0` gives `R_q(0, X_j) = 0`. -/
theorem boundary_return (M : Matrix (Fin d) (Fin d) K) (hM : IsUnit M.det)
    (T D Kq X₁ Xj : Matrix (Fin d) (Fin d) K)
    (hD : refl M D = -D) (hT : refl M T = T) (hK : refl M Kq = Kq)
    (hrefl : refl M X₁ = -Xj) (h0 : riccatiForm T D Kq X₁ 0 = 0) :
    riccatiForm T D Kq 0 Xj = 0 := by
  have h := congrArg (refl M) h0
  rw [refl_riccatiForm M hM T D Kq hD hT hK, refl_zero, hrefl, neg_neg, neg_zero] at h
  exact h

end SkewRestorationBash
