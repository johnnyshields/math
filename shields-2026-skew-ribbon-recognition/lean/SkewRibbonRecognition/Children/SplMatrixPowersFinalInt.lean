/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Children.SplMatrixPowersInst
import SkewRibbonRecognition.Children.SplTwistClockInt
import SkewRibbonRecognition.Children.SplMatrixPowersFinal
import SkewRibbonRecognition.Cofaces.MixedLMZero

/-!
# `ph:matrix-powers` at the landing letters with `hA` and `ρ_0 ≠ 0` discharged

`matrixPowers_of_chart_inst` with `ρ_n = [u^n] twistClockSeries L s m` (integer `m`), the boundary identity
`hA` from `hA_of_monomial_entries'` and `ρ_0 ≠ 0` from `twistClockSeries_zero_ne`.  The inputs left are
the monomial forms of the two first-matrix entries (`hx₀`, `hx₁`, `ha`, `ha0`), the two instances
of the `q = 1` identity (`h1`, `h2`), `ΔA(M, 0) = 0`, and the cutoff sums `hcurl`.

**Vacuous at the landing letters.**  The hypothesis that the full Jacobi-Trudi determinant vanishes
at `hMix L s` cannot hold there (the evaluated determinant is nonzero), so this file's statements
hold only at letters where it does; the landing uses the neutral-letter versions
(`matrixPowers_landing_neutral`, `matrixPowers_final_neutral`, `hGC_neutral'`, `q1Raw_neutral`).

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing Endpoints SkewCofactorIndependence SkewCoframeRigidity SkewCoframeRigidity.Coframe
  SkewCoframeRigidity.FixedCap Matrix Finset Polynomial

variable {L : LandingData}

theorem matrixPowers_of_monomial_int (s : ℕ) {n : ℕ} {P P' : Profile n}
    (hs : P.schur = P'.schur)
    (hT : IsUnit (properMatrixOf (hMix L s) (betaDiagramOf P)).det)
    (hdet : (fullMatrixOf (hMix L s) (betaDiagramOf P)).det = 0)
    (hT' : IsUnit (properMatrixOf (hMix L s) (betaDiagramOf P')).det)
    (hdet' : (fullMatrixOf (hMix L s) (betaDiagramOf P')).det = 0) (hM : P.xi 0 = P'.xi 0)
    (hM1 : 1 ≤ (P.xi 0).toNat)
    (x₀ x₁ a : CoordField (FineCoords L)) (m : ℤ)
    (hx₀ : x₀ = a * coordElt (clockG L s) ^ m) (hx₁ : x₁ = -(a * coordElt (clockG L s) ^ m))
    (ha : partialField (clockG L s) a = 0) (ha0 : a ≠ 0)
    (h1 : ∀ d, 1 ≤ d → d ≤ (P.xi 0).toNat - 1 →
      ∀ c : CoordField (LandingCoords L), mixedTwistMap L s a = PowerSeries.C c →
      Q1Raw (P.xi 0).toNat (arrNat L s P P')
        (fun n => PowerSeries.coeff n (mixedTwistMap L s x₀))
        (fun n => PowerSeries.coeff n (mixedTwistMap L s x₁)) ((P.xi 0).toNat - d) 1)
    (h2 : ∀ d, 1 ≤ d → d ≤ (P.xi 0).toNat - 1 →
      ∀ c : CoordField (LandingCoords L), mixedTwistMap L s a = PowerSeries.C c →
      Q1Raw (P.xi 0).toNat (arrNat L s P P')
        (fun n => PowerSeries.coeff n (mixedTwistMap L s x₀))
        (fun n => PowerSeries.coeff n (mixedTwistMap L s x₁)) 0 ((P.xi 0).toNat - d + 1))
    (hcurl : ∀ a', 1 ≤ a' → a' ≤ (P.xi 0).toNat - 1 →
      ∑ E ∈ Ico a' (P.xi 0).toNat, (coframeOf (hMix L s) (betaDiagramOf P)).coeff E *
          ∑ y ∈ antidiagonal ((P.xi 0).toNat + a' - 1 - E), (PowerSeries.coeff y.1 (twistClockSeries L s m) / PowerSeries.coeff 0 (twistClockSeries L s m)) *
            (leftCoframeOf (hMix L s) (betaDiagramOf P)).coeff y.2 =
      ∑ E ∈ Ico a' (P.xi 0).toNat, (coframeOf (hMix L s) (betaDiagramOf P')).coeff E *
          ∑ y ∈ antidiagonal ((P.xi 0).toNat + a' - 1 - E), (PowerSeries.coeff y.1 (twistClockSeries L s m) / PowerSeries.coeff 0 (twistClockSeries L s m)) *
            (leftCoframeOf (hMix L s) (betaDiagramOf P')).coeff y.2) :
    (coframeOf (hMix L s) (betaDiagramOf P) = coframeOf (hMix L s) (betaDiagramOf P') ∧
      tprod (P.xi 0).toNat (fun k => PowerSeries.coeff k (twistClockSeries L s m) / PowerSeries.coeff 0 (twistClockSeries L s m))
          (leftCoframeOf (hMix L s) (betaDiagramOf P)) =
        tprod (P.xi 0).toNat (fun k => PowerSeries.coeff k (twistClockSeries L s m) / PowerSeries.coeff 0 (twistClockSeries L s m))
          (leftCoframeOf (hMix L s) (betaDiagramOf P'))) ∨
    (coframeOf (hMix L s) (betaDiagramOf P) =
        tprod (P.xi 0).toNat (fun k => PowerSeries.coeff k (twistClockSeries L s m) / PowerSeries.coeff 0 (twistClockSeries L s m))
          (leftCoframeOf (hMix L s) (betaDiagramOf P')) ∧
      tprod (P.xi 0).toNat (fun k => PowerSeries.coeff k (twistClockSeries L s m) / PowerSeries.coeff 0 (twistClockSeries L s m))
          (leftCoframeOf (hMix L s) (betaDiagramOf P)) =
        coframeOf (hMix L s) (betaDiagramOf P')) := by
  have hx0 := xi_nonneg P 0
  have hcast : (((P.xi 0).toNat : ℕ) : ℤ) = P.xi 0 := Int.toNat_of_nonneg hx0
  have hLM : arrNat L s P P' (P.xi 0).toNat 0 = 0 := by
    unfold arrNat
    rw [hcast, hM]
    simpa [← hM] using hLM_of_coframes s hs hT hT' hdet hdet' hM
  refine matrixPowers_of_chart_inst s hs hT hdet hT' hdet' hM hM1 (fun n => PowerSeries.coeff n (twistClockSeries L s m))
    (by simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using twistClockSeries_zero_ne (L := L) s m) ?_ hcurl
  intro d hd1 hdM
  have := hA_of_monomial_entries_int s (P.xi 0).toNat (arrNat L s P P') x₀ x₁ a m hx₀ hx₁ ha ha0 hLM d
    hd1 hdM (h1 d hd1 hdM) (h2 d hd1 hdM)
  unfold arrNat at this
  rw [hcast] at this
  rw [← hM]
  simpa using this

end SkewRibbonRecognition.Comparison
