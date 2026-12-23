/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SingleFaithfulPaper

/-!
# The top derivative of a response

For the response `Ψ_K(B) = (-1)^{r(K)} s_{K⋆B} / (κ_K s_B)` of a head `B` in a context `K` with
`q` proper rows, the derivative at the top raw `h_{N_K + v}` is `-∂_{h_v} s_B / s_B`, independent of
the context.
-/

namespace SkewRestorationBash

namespace Bridge

open SkewGluing SkewRibbonPeriod.Response MvPolynomial Hprod SkewCofactorIndependence
  SkewCoframeRigidity

/-- The response of a head in a context, from the splice profile: `(-1)^{q+1} s_{K⋆B} / (κ_K s_B)`
for a context with `q` proper rows. -/
noncomputable def psiOf {b q : ℕ} (PQ : Profile q) (PB : Profile b) (P : Profile (b + q)) : LamK :=
  (-1) ^ (q + 1) * iota P.schur /
    (iota (jtMatrix (wholeProperRowFlags PQ) (wholeProperColFlags PQ)).det * iota PB.schur)

open SkewCofactorIndependence SkewCoframeRigidity in
/-- `∂_{h_{N_K+v}} Ψ_K(B) = -∂_{h_v} s_B / s_B`. -/
theorem psi_top_derivative {b q : ℕ} (B : BetaDiagram (b + 1)) (Q : BetaDiagram (q + 1))
    (hB : IsNorm B) (hQ : IsNorm Q)
    (PQ : Profile q) (PB : Profile b) (P : Profile (b + q))
    (hxQ : PQ.xi = Q.row) (hzQ : PQ.zeta = Q.col) (hxB : PB.xi = B.row) (hzB : PB.zeta = B.col)
    (hxU : P.xi = (splice B Q hB hQ).row) (hzU : P.zeta = (splice B Q hB hQ).col)
    (N NB : ℕ+) (hN : ((N : ℕ) : ℤ) = P.xi 0) (hNB : ((NB : ℕ) : ℤ) = PB.xi 0)
    (hκN : pderiv N (jtMatrix (wholeProperRowFlags PQ) (wholeProperColFlags PQ)).det = 0)
    (hsN : pderiv N PB.schur = 0)
    (hκ0 : (jtMatrix (wholeProperRowFlags PQ) (wholeProperColFlags PQ)).det ≠ 0)
    (hs0 : PB.schur ≠ 0) :
    gradK N (psiOf PQ PB P) = - (iota (pderiv NB PB.schur) / iota PB.schur) := by
  set κ := (jtMatrix (wholeProperRowFlags PQ) (wholeProperColFlags PQ)).det with hκ
  have hκ' : iota κ ≠ 0 := iota_ne_zero hκ0
  have hs' : iota PB.schur ≠ 0 := iota_ne_zero hs0
  have hD : iota κ * iota PB.schur ≠ 0 := mul_ne_zero hκ' hs'
  have hfac := top_derivative_splice_factor B Q hB hQ PQ PB P hxQ hzQ hxB hzB hxU hzU N NB hN hNB
  have h1 : psiOf PQ PB P * (iota κ * iota PB.schur) = (-1) ^ (q + 1) * iota P.schur :=
    div_mul_cancel₀ _ hD
  have h2 := congrArg (gradK N) h1
  have hgD : gradK N (iota κ * iota PB.schur) = 0 := by
    simp only [Derivation.leibniz, gradK_iota, hκN, hsN, smul_eq_mul, map_zero, mul_zero, add_zero]
  have hgA : gradK N ((-1) ^ (q + 1) * iota P.schur) =
      (-1) ^ (q + 1) * iota (pderiv N P.schur) := by
    rcases neg_one_pow_eq_or LamK (q + 1) with e | e <;> rw [e]
    · simp [gradK_iota]
    · simp [gradK_iota]
  rw [hgA, hfac] at h2
  simp only [Derivation.leibniz, hgD, smul_eq_mul, mul_zero, add_zero, zero_add] at h2
  have h3 : gradK N (psiOf PQ PB P) = (-1) ^ (q + 1) * iota (((-1 : Lambda) ^ q * κ) * pderiv NB PB.schur) /
      (iota κ * iota PB.schur) := by
    rw [eq_div_iff hD, mul_comm]; exact h2
  rw [h3]
  have hsign : ((-1 : LamK) ^ (q + 1)) * ((-1 : LamK) ^ q) = -1 := by
    rw [← pow_add, show q + 1 + q = 2 * q + 1 by ring, pow_succ, pow_mul]; simp
  simp only [map_mul, map_pow, map_neg, map_one]
  rw [show (-1 : LamK) ^ (q + 1) * ((-1) ^ q * iota κ * iota (pderiv NB PB.schur)) =
    ((-1 : LamK) ^ (q + 1) * (-1) ^ q) * (iota κ * iota (pderiv NB PB.schur)) by ring, hsign]
  field_simp

end Bridge

end SkewRestorationBash
