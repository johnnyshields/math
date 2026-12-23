-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/SplMatrixPowersChart.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/SplMatrixPowersChart.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/SplMatrixPowersChart.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Children.SplProductEq
import SkewRibbonRecognition.Comparison.SplMatrixPowersSum

/-!
# The crossed-assignment dichotomy of `ph:matrix-powers` from the chart inputs

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:matrix-powers`: the sum equation
(`sum_equation_of_boundary`, `sum_poly_eq`) and the product equation (`product_eq`) give, in the
polynomial ring over the letter field, either `G = G'` and `A = A'`, or `G = A'` and `A = G'`,
with `A = [H̄^p C]_{<M}`.

The inputs are the following, each named.

* `hL`, `hR`: the keyed boundary entries are `κ` times the coframe differences
  (`keyedBoundary_diff`), `L_D = κ (C - C')_{M-D}` and `R_D = κ (G - G')_{M-D}`.
* `hA`: the boundary identity `ρ_0 (L_d + R_d) + ∑_{D>d} ρ_{D-d} L_D = 0` of the all-wave current.
* `hGC`: the coefficients of `G C` and `G' C'` agree below `M`
  (`Endpoints.coeff_boundaryProd_eq`, transported to the letters).
* `hcurl`: the cutoff sums agree in the degrees `M, …, 2M - 2`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Polynomial Finset

variable {K : Type*} [Field K]

/-- **`ph:matrix-powers`, crossed-assignment dichotomy.** -/
theorem matrixPowers_of_chart (M : ℕ) (hM : 1 ≤ M) (κ : K) (hκ : κ ≠ 0) (rho : ℕ → K)
    (hρ : rho 0 ≠ 0) (G C G' C' : K[X])
    (hG : ∀ k, M ≤ k → G.coeff k = 0) (hG' : ∀ k, M ≤ k → G'.coeff k = 0)
    (hG0 : G.coeff 0 = G'.coeff 0) (hC0 : C.coeff 0 = C'.coeff 0)
    (Lrow Rcol : ℕ → K)
    (hL : ∀ D, 0 < D → D < M → Lrow D = κ * (C.coeff (M - D) - C'.coeff (M - D)))
    (hR : ∀ D, 0 < D → D < M → Rcol D = κ * (G.coeff (M - D) - G'.coeff (M - D)))
    (hA : ∀ d, 1 ≤ d → d ≤ M - 1 →
      rho 0 * (Lrow d + Rcol d) + ∑ D ∈ Finset.Ioo d M, rho (D - d) * Lrow D = 0)
    (hGC : ∀ t, t < M → (G * C).coeff t = (G' * C').coeff t)
    (hcurl : ∀ a, 1 ≤ a → a ≤ M - 1 →
      ∑ E ∈ Ico a M, G.coeff E *
          ∑ y ∈ antidiagonal (M + a - 1 - E), (rho y.1 / rho 0) * C.coeff y.2 =
      ∑ E ∈ Ico a M, G'.coeff E *
          ∑ y ∈ antidiagonal (M + a - 1 - E), (rho y.1 / rho 0) * C'.coeff y.2) :
    (G = G' ∧ tprod M (fun k => rho k / rho 0) C = tprod M (fun k => rho k / rho 0) C') ∨
    (G = tprod M (fun k => rho k / rho 0) C' ∧ tprod M (fun k => rho k / rho 0) C = G') := by
  have hsum : ∀ m, 1 ≤ m → m ≤ M - 1 →
      (G.coeff m - G'.coeff m) +
        ∑ k ∈ range m, (rho k / rho 0) * (C.coeff (m - k) - C'.coeff (m - k)) = 0 := by
    intro m hm1 hmM
    refine sum_equation_of_boundary M κ hκ rho hρ (fun k => C.coeff k - C'.coeff k)
      (fun k => G.coeff k - G'.coeff k) ?_ m hm1 hmM
    intro d hd1 hdM
    have e1 : Lrow d = κ * (C.coeff (M - d) - C'.coeff (M - d)) := hL d (by omega) (by omega)
    have e2 : Rcol d = κ * (G.coeff (M - d) - G'.coeff (M - d)) := hR d (by omega) (by omega)
    have e3 : ∑ D ∈ Finset.Ioo d M, rho (D - d) * Lrow D =
        ∑ D ∈ Finset.Ioo d M,
          rho (D - d) * (κ * (C.coeff (M - D) - C'.coeff (M - D))) :=
      Finset.sum_congr rfl fun D hD => by
        rw [hL D (by have := (Finset.mem_Ioo.mp hD).1; omega) (Finset.mem_Ioo.mp hD).2]
    have := hA d hd1 hdM
    rw [e1, e2, e3] at this
    exact this
  exact product_dichotomy M hM (fun k => rho k / rho 0) G C G' C' hG hG' hGC hcurl
    (sum_poly_eq M (fun k => rho k / rho 0) G C G' C' hG hG' hG0 hC0 hsum)

end SkewRibbonRecognition
