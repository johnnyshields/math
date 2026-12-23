/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymSchurBridge
import SkewRestorationBash.Exit.RibbonOrdinaryAsymBetaRealize

/-!
# Equal wholes of two realized window heads

Two window heads whose coframe series `Rs` and whose reflected series `Ls` have the same product
through degree `w` have equal Schur functions.
-/

open scoped Polynomial

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCofactorIndependence (BetaDiagram)

/-- The product of two polynomials whose coefficients through `w` are the images of series
coefficients is the image of the series product through degree `w`. -/
theorem coeff_mul_of_agree {L K : Type*} [Field L] [Field K] (f : L →+* K) {w : ℕ}
    (A B : K[X]) (Rs Ls : PowerSeries L)
    (hA : ∀ i ≤ w, f (PowerSeries.coeff i Rs) = A.coeff i)
    (hB : ∀ i ≤ w, f (PowerSeries.coeff i Ls) = B.coeff i) :
    ∀ k ≤ w, (A * B).coeff k = f (PowerSeries.coeff k (Rs * Ls)) := by
  intro k hk
  rw [Polynomial.coeff_mul, PowerSeries.coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [map_mul, hA p.1 (by omega), hB p.2 (by omega)]

/-- Two realized heads with equal series products through `w` and span `w` have equal wholes. -/
theorem realized_heads_schur_eq {m m' w : ℕ} {L : Type*} [Field L]
    [Algebra L PhysicalCoframeField]
    (Ua : BetaDiagram (m + 1)) (hUa : Ua.Connected) (Ub : BetaDiagram (m' + 1))
    (hUb : Ub.Connected) (Rsa Lsa Rsb Lsb S : PowerSeries L)
    (hsa : SkewCoframeRigidity.Coframe.span Ua = w) (hsb : SkewCoframeRigidity.Coframe.span Ub = w)
    (hRa : ∀ i ≤ w, algebraMap L PhysicalCoframeField (PowerSeries.coeff i Rsa) =
      (physicalCoframe Ua).coeff i)
    (hLa : ∀ i ≤ w, algebraMap L PhysicalCoframeField (PowerSeries.coeff i Lsa) =
      (physicalCoframe Ua.rotation).coeff i)
    (hRb : ∀ i ≤ w, algebraMap L PhysicalCoframeField (PowerSeries.coeff i Rsb) =
      (physicalCoframe Ub).coeff i)
    (hLb : ∀ i ≤ w, algebraMap L PhysicalCoframeField (PowerSeries.coeff i Lsb) =
      (physicalCoframe Ub.rotation).coeff i)
    (hPa : PowerSeries.trunc (w + 1) (Rsa * Lsa) = PowerSeries.trunc (w + 1) S)
    (hPb : PowerSeries.trunc (w + 1) (Rsb * Lsb) = PowerSeries.trunc (w + 1) S) :
    cellSchur (betaRealize Ua hUa) = cellSchur (betaRealize Ub hUb) := by
  have hcoeff : ∀ (P Q : PowerSeries L), PowerSeries.trunc (w + 1) P = PowerSeries.trunc (w + 1) Q →
      ∀ k ≤ w, PowerSeries.coeff k P = PowerSeries.coeff k Q := fun P Q h k hk => by
    have := congrArg (fun p : Polynomial L => p.coeff k) h
    simpa [PowerSeries.coeff_trunc, Nat.lt_succ_of_le hk] using this
  apply cellSchur_eq_of_physical_products (betaRealize_connected Ua hUa)
    (betaRealize_connected Ub hUb)
    ((betaRealize_span_eq Ua hUa hsa).trans (betaRealize_span_eq Ub hUb hsb).symm)
  intro k hk
  have hk' : k ≤ w := by
    have := betaRealize_span_eq Ua hUa hsa
    omega
  rw [betaRealize_coframe, betaRealize_rotate_coframe, betaRealize_coframe,
    betaRealize_rotate_coframe]
  rw [coeff_mul_of_agree (algebraMap L PhysicalCoframeField) _ _ Rsa Lsa hRa hLa k hk',
    coeff_mul_of_agree (algebraMap L PhysicalCoframeField) _ _ Rsb Lsb hRb hLb k hk',
    hcoeff _ _ hPa k hk', hcoeff _ _ hPb k hk']

end SkewRestorationBash
