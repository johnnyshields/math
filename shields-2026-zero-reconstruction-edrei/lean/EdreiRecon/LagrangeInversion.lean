/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import Shields.RingTheory.PowerSeries.LagrangeInversion

/-!
# Lagrange–Bürmann inversion for formal power series

The content of this module now lives in `Shields.RingTheory.PowerSeries.LagrangeInversion`,
shared across the papers
in this repository and written in the form a Mathlib pull request would take.  Nothing was
dropped in the move and no statement changed; what remains here is the re-export, so that every
reference in this development resolves exactly as before.

What stays below is the part specific to this paper, which is not Mathlib material.
-/

namespace EdreiRecon

open PowerSeries

export Shields (sq_mul_derivative_of_mul_eq_one derivative_X_mul hasSubst_X_mul
  subst_C_mul_X_pow coeff_zero_inv_mul_derivative nsmul_coeff_succ_inv_pow_mul_derivative
  coeff_inv_pow_mul_derivative coeff_subst_mul_inv_pow_mul_derivative lagrange_burmann
  lagrange_burmann_coeff exists_compInverse constantCoeff_subst_eq expOf constantCoeff_expOf
  derivative_expOf expOf_zero expOf_mul_expOf_neg expOf_add expOf_nsmul coeff_mul_range
  coeff_zero_expOf coeff_succ_expOf coeff_one_expOf coeff_two_expOf coeff_three_expOf
  coeff_four_expOf)

section LagrangeCoefficients

variable {A : Type*} [CommRing A] [Algebra ℚ A] [IsAddTorsionFree A] {L η : A⟦X⟧}

/-- The paper's `D̂_μ(z) = 1 - η_μ(-z)`. -/
noncomputable def dhatSeries (η : A⟦X⟧) : A⟦X⟧ := 1 - η.subst (-X)

/-- The moments, read off `L_μ(w) = ∑_{j ≥ 1} (m_j / j) w^j`. -/
noncomputable def momentOf (L : A⟦X⟧) (j : ℕ) : A := j * coeff j L

omit [Algebra ℚ A] [IsAddTorsionFree A] in
theorem subst_neg_X (F : A⟦X⟧) : F.subst (-X : A⟦X⟧) = rescale (-1 : A) F := by
  rw [rescale_eq_subst, neg_one_smul]

omit [Algebra ℚ A] [IsAddTorsionFree A] in
theorem coeff_subst_neg_X (F : A⟦X⟧) (n : ℕ) :
    coeff n (F.subst (-X : A⟦X⟧)) = (-1) ^ n * coeff n F := by
  rw [subst_neg_X, coeff_rescale]

omit [Algebra ℚ A] [IsAddTorsionFree A] in
private theorem coeff_neg_nsmul (N : ℕ) (L : A⟦X⟧) (j : ℕ) :
    coeff j (-((N : ℕ) • L)) = -((N : A) * coeff j L) := by
  rw [map_neg, map_nsmul, nsmul_eq_mul]

omit [Algebra ℚ A] [IsAddTorsionFree A] in
private theorem constantCoeff_neg_nsmul (N : ℕ) (hL : constantCoeff L = 0) :
    constantCoeff (-((N : ℕ) • L)) = 0 := by simp [hL]

omit [IsAddTorsionFree A] in
/-- `Ξ = X e^L` always has a compositional inverse `η`, so the hypotheses below are
satisfiable for every `L` of zero constant term. -/
theorem exists_inverse_xi (hL : constantCoeff L = 0) :
    ∃ η : A⟦X⟧, constantCoeff η = 0 ∧ η.subst (X * expOf L) = X := by
  obtain ⟨q, hq, -⟩ :=
    exists_compInverse (expOf L) (by rw [constantCoeff_expOf hL]; exact isUnit_one)
  exact ⟨X * q, by simp, hq⟩

/-- **`prop:app-Lagrange-coefficients`.**  Let `Ξ = X e^L` with `L` of zero constant term,
and let `η` be its compositional inverse.  Then `n [w^n] η = [w^{n-1}] e^{-n L}`. -/
theorem nsmul_coeff_compInverse (hL : constantCoeff L = 0) (hη0 : constantCoeff η = 0)
    (hη : η.subst (X * expOf L) = X) (n : ℕ) :
    (n + 1) • coeff (n + 1) η = coeff n (expOf (-((n + 1) • L))) := by
  have huv : expOf L * expOf (-L) = 1 := expOf_mul_expOf_neg hL
  have h := lagrange_burmann_coeff huv hη0 hη n
  rwa [← expOf_nsmul (show constantCoeff (-L) = 0 by simp [hL]), smul_neg] at h

/-- **`eq:app-dhat`.**  With `D̂ = 1 - η(-z)`, `n d̂_n = (-1)^{n+1} [w^{n-1}] e^{-n L}`. -/
theorem nsmul_coeff_dhatSeries (hL : constantCoeff L = 0) (hη0 : constantCoeff η = 0)
    (hη : η.subst (X * expOf L) = X) (n : ℕ) :
    (n + 1) • coeff (n + 1) (dhatSeries η)
      = (-1) ^ n * coeff n (expOf (-((n + 1) • L))) := by
  have h := nsmul_coeff_compInverse hL hη0 hη n
  have hd : coeff (n + 1) (dhatSeries η) = (-1 : A) ^ n * coeff (n + 1) η := by
    rw [dhatSeries, map_sub, coeff_subst_neg_X, coeff_one, ite_eq_right (Nat.succ_ne_zero n),
      pow_succ]
    ring
  rw [hd, nsmul_eq_mul, ← h, nsmul_eq_mul]
  push_cast
  ring

omit [Algebra ℚ A] [IsAddTorsionFree A] in
/-- `d̂_0 = 1`. -/
theorem coeff_zero_dhatSeries (hη0 : constantCoeff η = 0) :
    coeff 0 (dhatSeries η) = 1 := by
  rw [dhatSeries, coeff_zero_eq_constantCoeff_apply, map_sub, map_one,
    constantCoeff_subst_eq (by simp) η, hη0, sub_zero]

/-- `d̂_1 = 1`. -/
theorem coeff_one_dhatSeries (hL : constantCoeff L = 0) (hη0 : constantCoeff η = 0)
    (hη : η.subst (X * expOf L) = X) : coeff 1 (dhatSeries η) = 1 := by
  have h := nsmul_coeff_dhatSeries hL hη0 hη 0
  rw [coeff_zero_expOf (constantCoeff_neg_nsmul 1 hL)] at h
  simpa using h

/-- `d̂_2 = m_1`. -/
theorem coeff_two_dhatSeries (hL : constantCoeff L = 0) (hη0 : constantCoeff η = 0)
    (hη : η.subst (X * expOf L) = X) :
    coeff 2 (dhatSeries η) = momentOf L 1 := by
  have h := nsmul_coeff_dhatSeries hL hη0 hη 1
  rw [coeff_one_expOf (constantCoeff_neg_nsmul 2 hL), coeff_neg_nsmul] at h
  refine IsAddTorsionFree.nsmul_right_injective (n := 2) (by omega) ?_
  simp only [momentOf, nsmul_eq_mul] at *
  push_cast at *
  linear_combination h

/-- `d̂_3 = (3 m_1² - m_2)/2`, denominator cleared. -/
theorem coeff_three_dhatSeries (hL : constantCoeff L = 0) (hη0 : constantCoeff η = 0)
    (hη : η.subst (X * expOf L) = X) :
    2 * coeff 3 (dhatSeries η) = 3 * momentOf L 1 ^ 2 - momentOf L 2 := by
  have h := nsmul_coeff_dhatSeries hL hη0 hη 2
  have he := coeff_two_expOf (constantCoeff_neg_nsmul 3 hL)
  rw [coeff_neg_nsmul, coeff_neg_nsmul] at he
  refine IsAddTorsionFree.nsmul_right_injective (n := 3) (by omega) ?_
  simp only [momentOf, nsmul_eq_mul] at *
  push_cast at *
  linear_combination 2 * h + he

/-- `d̂_4 = (8 m_1³ - 6 m_1 m_2 + m_3)/3`, denominator cleared. -/
theorem coeff_four_dhatSeries (hL : constantCoeff L = 0) (hη0 : constantCoeff η = 0)
    (hη : η.subst (X * expOf L) = X) :
    3 * coeff 4 (dhatSeries η)
      = 8 * momentOf L 1 ^ 3 - 6 * momentOf L 1 * momentOf L 2 + momentOf L 3 := by
  have h := nsmul_coeff_dhatSeries hL hη0 hη 3
  have he := coeff_three_expOf (constantCoeff_neg_nsmul 4 hL)
  rw [coeff_neg_nsmul, coeff_neg_nsmul, coeff_neg_nsmul] at he
  refine IsAddTorsionFree.nsmul_right_injective (n := 8) (by omega) ?_
  simp only [momentOf, nsmul_eq_mul] at *
  push_cast at *
  linear_combination 6 * h - he

/-- `d̂_5 = (125 m_1⁴ - 150 m_1² m_2 + 40 m_1 m_3 + 15 m_2² - 6 m_4)/24`, cleared. -/
theorem coeff_five_dhatSeries (hL : constantCoeff L = 0) (hη0 : constantCoeff η = 0)
    (hη : η.subst (X * expOf L) = X) :
    24 * coeff 5 (dhatSeries η)
      = 125 * momentOf L 1 ^ 4 - 150 * momentOf L 1 ^ 2 * momentOf L 2
        + 40 * momentOf L 1 * momentOf L 3 + 15 * momentOf L 2 ^ 2
        - 6 * momentOf L 4 := by
  have h := nsmul_coeff_dhatSeries hL hη0 hη 4
  have he := coeff_four_expOf (constantCoeff_neg_nsmul 5 hL)
  rw [coeff_neg_nsmul, coeff_neg_nsmul, coeff_neg_nsmul, coeff_neg_nsmul] at he
  refine IsAddTorsionFree.nsmul_right_injective (n := 5) (by omega) ?_
  simp only [momentOf, nsmul_eq_mul] at *
  push_cast at *
  linear_combination 24 * h + he

end LagrangeCoefficients

section Moments

variable {A : Type*} [CommRing A] [Algebra ℚ A] [IsAddTorsionFree A]
  {a F chiQ hQ hQinv : A⟦X⟧}

omit [Algebra ℚ A] [IsAddTorsionFree A] in
theorem subst_one (ha : HasSubst a) : (1 : A⟦X⟧).subst a = 1 := by
  rw [← coe_substAlgHom ha, map_one]

omit [IsAddTorsionFree A] in

omit [IsAddTorsionFree A] in
/-- `(log F)' F = F'` for a series `F` with constant term one. -/
theorem derivative_logOf_mul (hF : constantCoeff F = 1) :
    d⁄dX (logOf F) * F = d⁄dX F := by
  have h1 : constantCoeff (F - 1) = 0 := by rw [map_sub, map_one, hF, sub_self]
  have hs : HasSubst (F - 1) := HasSubst.of_constantCoeff_zero' h1
  have hg : (d⁄dX (log A)).subst (F - 1) * F = 1 := by
    have h : (d⁄dX (log A) * (1 + X) : A⟦X⟧).subst (F - 1) = (1 : A⟦X⟧).subst (F - 1) := by
      rw [derivative_log_mul_one_add_X]
    rwa [subst_mul hs, subst_add hs, subst_one hs, subst_X hs,
      show (1 : A⟦X⟧) + (F - 1) = F by ring] at h
  rw [logOf_eq, derivative_subst hs, map_sub, derivative_one, sub_zero]
  calc (d⁄dX (log A)).subst (F - 1) * d⁄dX F * F
      = ((d⁄dX (log A)).subst (F - 1) * F) * d⁄dX F := by ring
    _ = d⁄dX F := by rw [hg, one_mul]

omit [IsAddTorsionFree A] in
/-- `log` commutes with substitution. -/
theorem logOf_subst (hF : constantCoeff F = 1) (ha : HasSubst a) :
    (logOf F).subst a = logOf (F.subst a) := by
  have h1 : constantCoeff (F - 1) = 0 := by rw [map_sub, map_one, hF, sub_self]
  have hs : HasSubst (F - 1) := HasSubst.of_constantCoeff_zero' h1
  rw [logOf_eq, subst_comp_subst_apply hs ha, subst_sub ha, subst_one ha, logOf_eq]

/-- **`eq:moments`, second form.**  Let `h = X · hQ` with `hQ` a unit of `A⟦X⟧`
(`hQ · hQinv = 1`) and `d₁ = hQ(0)`, and let `χ = X · chiQ` be the compositional inverse
of `h`.  Then

    ℓ [w^ℓ] log(d₁ χ(w) / w)  =  [t^ℓ] (t / h(t))^ℓ,

which is the paper's `m_ℓ = ℓ[w^ℓ] log(d₁ χ(w)/w) = [t^ℓ](t/(1-f(t)))^ℓ` with
`h = 1 - f`.  Writing `χ = X · chiQ` and `h = X · hQ` keeps every object a power series:
`d₁ χ(w)/w` is `C d₁ * chiQ` and `t/h(t)` is `hQinv`. -/
theorem nsmul_coeff_logOf_chi (huv : hQ * hQinv = 1)
    (hchi1 : (X * chiQ).subst (X * hQ) = X) (hchi2 : (X * hQ).subst (X * chiQ) = X)
    (d₁ : A) (hd₁ : constantCoeff hQ = d₁) (m : ℕ) :
    (m + 1) • coeff (m + 1) (logOf (C d₁ * chiQ)) = coeff (m + 1) (hQinv ^ (m + 1)) := by
  have hchi0 : constantCoeff (X * chiQ : A⟦X⟧) = 0 := by simp
  have hs : HasSubst (X * chiQ : A⟦X⟧) := HasSubst.of_constantCoeff_zero' hchi0
  have hde : d₁ * constantCoeff hQinv = 1 := by
    have h := congrArg constantCoeff huv
    rwa [map_mul, map_one, hd₁] at h
  have hCe : (C (constantCoeff hQinv) : A⟦X⟧) * C d₁ = 1 := by
    rw [← map_mul, mul_comm, hde, map_one]
  have hF : constantCoeff (C d₁ * hQinv : A⟦X⟧) = 1 := by
    rw [map_mul, constantCoeff_C, hde]
  -- `χ` inverts `hQ`, so `hQinv ∘ χ = chiQ`
  have hw : chiQ * hQ.subst (X * chiQ) = 1 := by
    have h := hchi2
    rw [subst_mul hs, subst_X hs] at h
    refine X_mul_cancel ?_
    rw [mul_one, ← mul_assoc]
    exact h
  have h2 : hQ.subst (X * chiQ) * hQinv.subst (X * chiQ) = 1 := by
    rw [← subst_mul hs, huv, subst_one hs]
  have hsub : hQinv.subst (X * chiQ) = chiQ :=
    calc hQinv.subst (X * chiQ)
        = chiQ * (hQ.subst (X * chiQ) * hQinv.subst (X * chiQ)) := by
          rw [← mul_assoc, hw, one_mul]
      _ = chiQ := by rw [h2, mul_one]
  have hCsubst : (C d₁ * hQinv : A⟦X⟧).subst (X * chiQ) = C d₁ * chiQ := by
    rw [subst_mul hs, hsub]
    congr 1
    exact subst_C d₁
  have hHsubst : (logOf (C d₁ * hQinv)).subst (X * chiQ) = logOf (C d₁ * chiQ) := by
    rw [logOf_subst hF hs, hCsubst]
  -- `(log(d₁ hQinv))' hQinv = hQinv'`
  have hdF : d⁄dX (C d₁ * hQinv : A⟦X⟧) = C d₁ * d⁄dX hQinv := by
    rw [Derivation.leibniz]
    simp [smul_eq_mul]
  have hlog := derivative_logOf_mul hF
  rw [hdF] at hlog
  have key : d⁄dX (logOf (C d₁ * hQinv)) * hQinv = d⁄dX hQinv :=
    calc d⁄dX (logOf (C d₁ * hQinv)) * hQinv
        = (C (constantCoeff hQinv) * C d₁)
            * (d⁄dX (logOf (C d₁ * hQinv)) * hQinv) := by rw [hCe, one_mul]
      _ = C (constantCoeff hQinv)
            * (d⁄dX (logOf (C d₁ * hQinv)) * (C d₁ * hQinv)) := by ring
      _ = C (constantCoeff hQinv) * (C d₁ * d⁄dX hQinv) := by rw [hlog]
      _ = (C (constantCoeff hQinv) * C d₁) * d⁄dX hQinv := by ring
      _ = d⁄dX hQinv := by rw [hCe, one_mul]
  -- Lagrange--Bürmann with `H = log(d₁ hQinv)`
  have hLB := lagrange_burmann huv hchi0 hchi1 (logOf (C d₁ * hQinv)) m
  rw [hHsubst] at hLB
  rw [hLB]
  refine IsAddTorsionFree.nsmul_right_injective (n := m + 1) (by omega) ?_
  have hpow : (m + 1) • (d⁄dX (logOf (C d₁ * hQinv)) * hQinv ^ (m + 1))
      = d⁄dX (hQinv ^ (m + 1)) := by
    rw [derivative_pow]
    simp only [Nat.add_sub_cancel, nsmul_eq_mul]
    push_cast
    linear_combination ((m : A⟦X⟧) + 1) * hQinv ^ m * key
  change (m + 1) • coeff m (d⁄dX (logOf (C d₁ * hQinv)) * hQinv ^ (m + 1))
      = (m + 1) • coeff (m + 1) (hQinv ^ (m + 1))
  rw [← map_nsmul, hpow, coeff_derivative, nsmul_eq_mul]
  push_cast
  ring

end Moments

end EdreiRecon
