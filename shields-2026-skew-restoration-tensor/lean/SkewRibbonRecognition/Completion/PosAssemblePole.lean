-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/PosAssemblePole.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/PosAssemblePole.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/PosAssemblePole.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.PosPole
import SkewRibbonRecognition.Completion.SelfEmptyInj
import SkewRibbonRecognition.Completion.SelfEmptyPsi

/-!
# The pole step in `Λ`-language

From the relation `ρ (C_{sc}/B) ψ(Δ) = - (ρ₀ (A/B) ψ(N_f)/ψ(D_f) ψ(Y)) (N/D)` between low elements
(`A` prime, `A ∤ C_{sc}`, `A ∤ D`) and polynomials in the coarse alphabet `φ`, algebraically
independent over the low field, conclude `ψ(Δ) = 0` (`pos_pole_step`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

theorem lowLetters_repr {K : Type} [Field K] [Algebra ℚ K] (Φ : ℕ → K) (hΦ : Φ 0 = 1) {M : ℕ}
    {x : Lambda} (hx : x ∈ lowLetters M) :
    ∃ s : MvPolynomial (Fin M) ℚ,
      MvPolynomial.aeval (fun k : Fin M => hh ((k : ℕ) + 1 : ℕ)) s = x ∧
        psiOf Φ x = MvPolynomial.aeval (fun k : Fin M => Φ ((k : ℕ) + 1)) s := by
  unfold lowLetters at hx
  rw [Algebra.adjoin_range_eq_range_aeval] at hx
  obtain ⟨s, rfl⟩ := hx
  refine ⟨s, rfl, ?_⟩
  have : (psiOf Φ).comp (MvPolynomial.aeval (fun k : Fin M => hh ((k : ℕ) + 1 : ℕ))) =
      MvPolynomial.aeval (fun k : Fin M => Φ ((k : ℕ) + 1)) := by
    ext k
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]
    rw [show (hh (((k : ℕ) + 1 : ℕ) : ℤ)) = hh ((((k : ℕ) + 1 : ℕ)) : ℤ) from rfl, psi_hh _ hΦ]
    simp only [Hl]; rw [if_neg (by omega)]; simp
  exact congrFun (congrArg DFunLike.coe this) s

/-- **The pole step.** -/
theorem pos_pole_step {K : Type} [Field K] [Algebra ℚ K] [Algebra Lambda K]
    [IsFractionRing Lambda K] [IsScalarTower ℚ Lambda K]
    (L0 : IntermediateField ℚ K) {M : ℕ} (Φ : ℕ → K) (hΦ : Φ 0 = 1)
    (hAI : AlgebraicIndependent L0 (fun k : Fin M => Φ ((k : ℕ) + 1)))
    {A B Cc N D : Lambda} (hA : Prime A) (hCA : ¬ A ∣ Cc) (hDA : ¬ A ∣ D) (hD0 : D ≠ 0)
    (hB0 : B ≠ 0) (hAL : algebraMap Lambda K A ∈ L0) (hBL : algebraMap Lambda K B ∈ L0)
    (hCL : algebraMap Lambda K Cc ∈ L0) (hNL : algebraMap Lambda K N ∈ L0)
    (hDL : algebraMap Lambda K D ∈ L0) {ρ ρ0 : ℚ} (hρ : ρ ≠ 0) (hρ0 : ρ0 ≠ 0)
    {Δ Yb Nf Df : Lambda} (hΔ : Δ ∈ lowLetters M) (hY : Yb ∈ lowLetters M)
    (hNf : Nf ∈ lowLetters M) (hDf : Df ∈ lowLetters M) (hDf0 : psiOf Φ Df ≠ 0)
    (hrel : algebraMap ℚ K ρ * (algebraMap Lambda K Cc / algebraMap Lambda K B) * psiOf Φ Δ =
      -(algebraMap ℚ K ρ0 * (algebraMap Lambda K A / algebraMap Lambda K B) * psiOf Φ Nf /
        psiOf Φ Df * psiOf Φ Yb) * (algebraMap Lambda K N / algebraMap Lambda K D)) :
    psiOf Φ Δ = 0 := by
  classical
  have hBK : algebraMap Lambda K B ≠ 0 := fun h => hB0 ((IsFractionRing.injective Lambda K)
    (by rw [h, map_zero]))
  have hDK : algebraMap Lambda K D ≠ 0 := fun h => hD0 ((IsFractionRing.injective Lambda K)
    (by rw [h, map_zero]))
  have hC0 : Cc ≠ 0 := fun h => hCA (h ▸ dvd_zero A)
  have hCK : algebraMap Lambda K Cc ≠ 0 := fun h => hC0 ((IsFractionRing.injective Lambda K)
    (by rw [h, map_zero]))
  have hρK : algebraMap ℚ K ρ ≠ 0 := (map_ne_zero_iff _ (algebraMap ℚ K).injective).2 hρ
  by_cases hN : N = 0
  · subst hN
    simp only [map_zero, zero_div, mul_zero] at hrel
    have := (mul_eq_zero.1 hrel).resolve_left (mul_ne_zero hρK (div_ne_zero hCK hBK))
    exact this
  · obtain ⟨sΔ, -, hψΔ⟩ := lowLetters_repr Φ hΦ hΔ
    obtain ⟨sY, -, hψY⟩ := lowLetters_repr Φ hΦ hY
    obtain ⟨sN, -, hψN⟩ := lowLetters_repr Φ hΦ hNf
    obtain ⟨sD, hsD, hψD⟩ := lowLetters_repr Φ hΦ hDf
    set C : K := algebraMap ℚ K ρ * algebraMap Lambda K Cc with hCdef
    set AZ : K := -(algebraMap ℚ K ρ0 * algebraMap Lambda K A *
      (algebraMap Lambda K N / algebraMap Lambda K D)) with hAZdef
    have hCL' : C ∈ L0 := L0.mul_mem (L0.algebraMap_mem ρ) hCL
    have hAZL : AZ ∈ L0 := L0.neg_mem (L0.mul_mem (L0.mul_mem (L0.algebraMap_mem ρ0) hAL)
      (L0.div_mem hNL hDL))
    have hCne : C ≠ 0 := mul_ne_zero hρK hCK
    have hnc : ∀ q : ℚ, AZ ≠ algebraMap ℚ K q * C := by
      intro q hq
      have hρ0K : algebraMap ℚ K ρ0 ≠ 0 := (map_ne_zero_iff _ (algebraMap ℚ K).injective).2 hρ0
      refine not_ratMultiple (R := Lambda) (K := K) hA hCA hDA hD0 hN (-(q * ρ) / ρ0) ?_
      have h1 : algebraMap ℚ K ρ0 * (algebraMap Lambda K A *
          (algebraMap Lambda K N / algebraMap Lambda K D)) =
          -(algebraMap ℚ K q * (algebraMap ℚ K ρ * algebraMap Lambda K Cc)) := by
        simp only [hAZdef, hCdef] at hq
        linear_combination (-1 : K) * hq
      rw [map_div₀, map_neg, map_mul, div_mul_eq_mul_div, eq_div_iff hρ0K]
      linear_combination h1
    have hψ : C * MvPolynomial.aeval (fun k : Fin M => Φ ((k : ℕ) + 1)) (sD * sΔ) =
        AZ * MvPolynomial.aeval (fun k : Fin M => Φ ((k : ℕ) + 1)) (sN * sY) := by
      rw [map_mul, map_mul, ← hψΔ, ← hψY, ← hψN, ← hψD]
      have hDf0' : psiOf Φ Df ≠ 0 := hDf0
      have e1 : (algebraMap ℚ K ρ * algebraMap Lambda K Cc) * (psiOf Φ Df * psiOf Φ Δ) =
          (algebraMap Lambda K B * psiOf Φ Df) * (algebraMap ℚ K ρ *
            (algebraMap Lambda K Cc / algebraMap Lambda K B) * psiOf Φ Δ) := by
        field_simp
      have e2 : -(algebraMap ℚ K ρ0 * algebraMap Lambda K A *
          (algebraMap Lambda K N / algebraMap Lambda K D)) * (psiOf Φ Nf * psiOf Φ Yb) =
          (algebraMap Lambda K B * psiOf Φ Df) * (-(algebraMap ℚ K ρ0 *
            (algebraMap Lambda K A / algebraMap Lambda K B) * psiOf Φ Nf / psiOf Φ Df *
              psiOf Φ Yb) * (algebraMap Lambda K N / algebraMap Lambda K D)) := by
        field_simp
      simp only [hCdef, hAZdef]
      rw [e1, e2, hrel]
    have h0 := pole_core L0 _ hAI hCL' hAZL hCne hnc _ _ hψ
    rcases mul_eq_zero.1 h0 with h | h
    · exfalso
      apply hDf0
      rw [hψD, h, map_zero]
    · rw [hψΔ, h, map_zero]

end SkewRibbonRecognition
