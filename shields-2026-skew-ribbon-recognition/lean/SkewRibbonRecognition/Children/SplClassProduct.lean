/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Endpoints.AllJNeutral

/-!
# The product of the two coframes below `M` is a class invariant

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:matrix-powers`, "below \(M\) the common
class fixes the product".  Over the generic letters the right boundary of the adjugate is
\(\kappa G=\sum_c\mathcal A(c,0)z^{\zeta_c}\) and the left boundary is
\(\kappa C=\sum_r\mathcal A(\mathrm{last},r)z^{M-\xi_r}\).  The coefficient of \(z^{M-d}\) in
\(\kappa^2GC\) is the coupled product \(\sum_{\xi_r-\zeta_c=d}\mathcal A(\mathrm{last},r)
\mathcal A(c,0)=\kappa\partial_d e-e\,\partial_d\kappa\) of `coupled_generic`, so for
Schur-equal profiles of equal top it is the same for both (`coeff_boundaryProd_eq`), in every
degree \(0\le t<M\).

* `boundaryProd_coeff`, `coeff_boundaryProd_eq`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Endpoints

open SkewGluing SkewCofactorIndependence SkewCoframeRigidity.Coframe
  SkewRibbonRecognition.Comparison Finset Matrix MvPolynomial

variable {n : ℕ}

local notation "ι" => algebraMap CohRing CohField

/-- The right boundary of the adjugate as a polynomial in the generic fraction field. -/
noncomputable def rightBoundary (P : Profile n) : Polynomial CohField :=
  ∑ c, Polynomial.C (ι (adjugate (fm (betaDiagramOf P)) c 0)) * Polynomial.X ^ (P.zeta c).toNat

/-- The left boundary of the adjugate, read backwards from the top. -/
noncomputable def leftBoundary (P : Profile n) : Polynomial CohField :=
  ∑ r, Polynomial.C (ι (adjugate (fm (betaDiagramOf P)) (Fin.last n) r)) *
    Polynomial.X ^ (P.xi 0 - P.xi r).toNat

/-- The coupled products of the two boundaries. -/
noncomputable def innerSum (P : Profile n) (d : ℕ) : CohRing :=
  ∑ r, ∑ c, if P.xi r - P.zeta c = (d : ℤ) then
    adjugate (fm (betaDiagramOf P)) (Fin.last n) r * adjugate (fm (betaDiagramOf P)) c 0 else 0

/-- The coefficient of `z^{M-d}` in the product of the boundaries is the coupled product. -/
theorem boundaryProd_coeff (P : Profile n) {d : ℕ} (hd : d ≤ (P.xi 0).toNat) :
    (rightBoundary P * leftBoundary P).coeff ((P.xi 0).toNat - d) = ι (innerSum P d) := by
  unfold rightBoundary leftBoundary innerSum
  rw [Finset.sum_mul, Polynomial.finset_sum_coeff]
  conv_rhs => simp only [map_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum, Polynomial.finset_sum_coeff]
  refine Finset.sum_congr rfl fun r _ => ?_
  have h1 := xi_le_top P r
  have h2 := P.zeta_nonneg c
  have h3 := xi_nonneg P r
  have h4 := xi_nonneg P 0
  rw [show Polynomial.C (ι (adjugate (fm (betaDiagramOf P)) c 0)) *
      Polynomial.X ^ (P.zeta c).toNat *
      (Polynomial.C (ι (adjugate (fm (betaDiagramOf P)) (Fin.last n) r)) *
        Polynomial.X ^ (P.xi 0 - P.xi r).toNat) =
      Polynomial.C (ι (adjugate (fm (betaDiagramOf P)) c 0) *
        ι (adjugate (fm (betaDiagramOf P)) (Fin.last n) r)) *
        Polynomial.X ^ ((P.zeta c).toNat + (P.xi 0 - P.xi r).toNat) by
    rw [Polynomial.C_mul, pow_add]; ring, Polynomial.coeff_C_mul_X_pow]
  by_cases hc : P.xi r - P.zeta c = (d : ℤ)
  · rw [if_pos hc, if_pos (by omega), map_mul]; ring
  · rw [if_neg hc, if_neg (by omega), map_zero]

/-- **The coupled products are class invariants.** -/
theorem innerSum_eq {V V' : Profile n} (h : V.schur = V'.schur) {d : ℕ} (hd : 0 < d) :
    innerSum V d = innerSum V' d := by
  have he := cohSchur_eq_of_profile h
  have hκ := cohCorner_eq_of_profile h
  have k1 := coupled_generic V hd
  have k2 := coupled_generic V' hd
  change _ = innerSum V d at k1
  change _ = innerSum V' d at k2
  rw [← k1, ← k2, he, hκ]

/-- **Below `M` the product of the two boundaries is a class invariant.** -/
theorem coeff_boundaryProd_eq {V V' : Profile n} (hM : V.xi 0 = V'.xi 0) (h : V.schur = V'.schur)
    {t : ℕ} (ht : t < (V.xi 0).toNat) :
    (rightBoundary V * leftBoundary V).coeff t = (rightBoundary V' * leftBoundary V').coeff t := by
  have e1 := boundaryProd_coeff V (d := (V.xi 0).toNat - t) (by omega)
  have e2 := boundaryProd_coeff V' (d := (V.xi 0).toNat - t) (by rw [← hM]; omega)
  rw [show (V.xi 0).toNat - ((V.xi 0).toNat - t) = t by omega] at e1
  rw [show (V'.xi 0).toNat - ((V.xi 0).toNat - t) = t by rw [← hM]; omega] at e2
  rw [e1, e2, innerSum_eq h (by omega)]

end SkewRibbonRecognition.Endpoints
