-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SplTailReduce.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SplTailReduce.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SplTailReduce.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.SplTailTrunc
import SkewRibbonRecognition.Endpoints.EndpointScalarWrapper

/-!
# The tail identity as a numerator identity

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:endpoint-splice`: for a series `H` and
polynomials `G`, `C`, the coefficient at `N + δ` of `H (G C_{≤δ} - C G_{≤δ})` equals the
coefficient at `N + δ` of `[HC]_{<N} G - [HG]_{<N} C` (`tail_reduce`): the terms `H G C` cancel
and each tail term is `tail_truncation`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries Polynomial

variable {K : Type*} [Field K]

theorem coeff_truncPoly_cast (C : K[X]) (δ n : ℕ) :
    PowerSeries.coeff n (((Endpoints.truncPoly C (δ + 1) : K[X]) : PowerSeries K))
      = PowerSeries.coeff n (((PowerSeries.trunc (δ + 1) (C : PowerSeries K) : K[X]) :
          PowerSeries K)) := by
  rw [Polynomial.coeff_coe, Polynomial.coeff_coe, Endpoints.coeff_truncPoly,
    PowerSeries.coeff_trunc, Polynomial.coeff_coe]

theorem truncPoly_cast_eq (C : K[X]) (δ : ℕ) :
    (((Endpoints.truncPoly C (δ + 1) : K[X]) : PowerSeries K))
      = (((PowerSeries.trunc (δ + 1) (C : PowerSeries K) : K[X]) : PowerSeries K)) :=
  PowerSeries.ext fun n => coeff_truncPoly_cast C δ n

/-- **The tail identity reduces to the numerator identity.** -/
theorem tail_reduce (H : PowerSeries K) (G C : K[X]) (N δ : ℕ) :
    PowerSeries.coeff (N + δ) (H * (((G * Endpoints.truncPoly C (δ + 1) -
        C * Endpoints.truncPoly G (δ + 1) : K[X])) : PowerSeries K))
      = PowerSeries.coeff (N + δ)
        ((((PowerSeries.trunc N (H * (C : PowerSeries K)) : K[X]) : PowerSeries K)) *
            (G : PowerSeries K)
          - (((PowerSeries.trunc N (H * (G : PowerSeries K)) : K[X]) : PowerSeries K)) *
            (C : PowerSeries K)) := by
  have h1 := tail_truncation (H * (G : PowerSeries K))
    (((PowerSeries.trunc N (H * (G : PowerSeries K)) : K[X]) : PowerSeries K)) (C : PowerSeries K)
    N δ (fun n => by rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc])
  have h2 := tail_truncation (H * (C : PowerSeries K))
    (((PowerSeries.trunc N (H * (C : PowerSeries K)) : K[X]) : PowerSeries K)) (G : PowerSeries K)
    N δ (fun n => by rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc])
  rw [← truncPoly_cast_eq] at h1 h2
  have e : H * (((G * Endpoints.truncPoly C (δ + 1) - C * Endpoints.truncPoly G (δ + 1) : K[X])) :
      PowerSeries K)
      = (H * (G : PowerSeries K)) * ((Endpoints.truncPoly C (δ + 1) : K[X]) : PowerSeries K)
        - (H * (C : PowerSeries K)) * ((Endpoints.truncPoly G (δ + 1) : K[X]) : PowerSeries K) := by
    push_cast; ring
  rw [e, map_sub, ← h1, ← h2, sub_mul, sub_mul, map_sub, map_sub, map_sub]
  ring_nf

/-- **The tail identity from the skew-sum zero equation.**  With `P' = [HG]_{<N}`,
`P* = [HC]_{<N}`, the equation `[z^{N+δ}] {P'(C - 1) - (G - 1) P*} = 0` (the displayed zero
equation of `ph:endpoint-splice` at the contacts `t = t* = 0`) gives the tail identity. -/
theorem tail_of_skew_zero (H : PowerSeries K) (G C : K[X]) (N δ : ℕ)
    (h : PowerSeries.coeff (N + δ)
      ((((PowerSeries.trunc N (H * (G : PowerSeries K)) : K[X]) : PowerSeries K)) *
          ((C : PowerSeries K) - 1)
        - ((G : PowerSeries K) - 1) *
          (((PowerSeries.trunc N (H * (C : PowerSeries K)) : K[X]) : PowerSeries K))) = 0) :
    PowerSeries.coeff (N + δ) (H * (((G * Endpoints.truncPoly C (δ + 1) -
        C * Endpoints.truncPoly G (δ + 1) : K[X])) : PowerSeries K)) = 0 := by
  rw [tail_reduce]
  set PG : PowerSeries K := (((PowerSeries.trunc N (H * (G : PowerSeries K)) : K[X]) :
    PowerSeries K)) with hPG
  set PC : PowerSeries K := (((PowerSeries.trunc N (H * (C : PowerSeries K)) : K[X]) :
    PowerSeries K)) with hPC
  have hz : ∀ F : PowerSeries K, PowerSeries.coeff (N + δ)
      (((PowerSeries.trunc N F : K[X]) : PowerSeries K)) = 0 := fun F => by
    rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc, if_neg (by omega)]
  have e : PC * (G : PowerSeries K) - PG * (C : PowerSeries K)
      = -(PG * ((C : PowerSeries K) - 1) - ((G : PowerSeries K) - 1) * PC) + (PC - PG) := by
    ring
  rw [e, map_add, map_neg, h, map_sub, hz, hz]
  simp

end SkewRibbonRecognition.Comparison
