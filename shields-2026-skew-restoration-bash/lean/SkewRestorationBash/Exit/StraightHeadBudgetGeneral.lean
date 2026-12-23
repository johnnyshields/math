/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.StraightHeadBudgetKappa
import SkewRestorationBash.Exit.StraightHeadRowsCols

/-!
# The exponents of the corner transport formula for general interior components

For a connected source `D` whose interior has edge components `D_1, …, D_n`, the transport
scalar has exponents `R - 1 - Σ R_i` on `A`, `K - 1 - Σ K_i` on `B` and `span D - Σ span D_i`
on `C`, with `R, K` the rows and columns of `D` and `R_i, K_i` those of `D_i`.  Because a
connected skew diagram has `R + K = span + 1`, the two first exponents add up to the third minus
`1 + n`; with `n` single cells this is `e = M - 2r - 1` of `a27geometry:head-budget`.
-/

namespace SkewRestorationBash

open CornerGluing CornerGluing.MarkedInner

/-- The corner transport formula with the exponents written through the components of the
interior. -/
theorem corner_transport_components {ω : MarkedInner} (h : ω.IsLegal) {D : Diagram}
    (hD : IsConnectedSkew D) (hcard : 2 ≤ D.card) :
    cellSchur (diagramInterior (ω.compose D)) (h.connected_compose hD).1.interior =
      ω.normalTheta h *
        ω.normalA h ^ ((D.image Prod.fst).card - 1 -
          ∑ C ∈ edgeComponents (diagramInterior D), (C.image Prod.fst).card) *
        ω.normalB h ^ ((D.image Prod.snd).card - 1 -
          ∑ C ∈ edgeComponents (diagramInterior D), (C.image Prod.snd).card) *
        ω.normalC h ^ (span D - ∑ C ∈ edgeComponents (diagramInterior D), span C) *
        ω.childProduct h D hD.1 := by
  have hI := hD.1.interior
  rw [h.corner_transport hD hcard]
  unfold transportScalar
  rw [sum_component_rows hI, sum_component_cols hI, sum_component_spans hI]

/-- The two rectangular exponents add up to the span exponent minus `1 + n`. -/
theorem corner_transport_exponent_sum {D : Diagram} (hD : IsConnectedSkew D) :
    (((D.image Prod.fst).card : ℤ) - 1 -
        ∑ C ∈ edgeComponents (diagramInterior D), ((C.image Prod.fst).card : ℤ)) +
      (((D.image Prod.snd).card : ℤ) - 1 -
        ∑ C ∈ edgeComponents (diagramInterior D), ((C.image Prod.snd).card : ℤ)) =
    ((span D : ℤ) - ∑ C ∈ edgeComponents (diagramInterior D), (span C : ℤ)) - 1 -
      (edgeComponents (diagramInterior D)).card := by
  have hI := hD.1.interior
  have h0 := rows_add_cols_eq_span_add_one hD
  have hc : ∀ C ∈ edgeComponents (diagramInterior D),
      ((C.image Prod.fst).card : ℤ) + (C.image Prod.snd).card = (span C : ℤ) + 1 := fun C hC =>
    rows_add_cols_eq_span_add_one (isConnectedSkew_component hI hC)
  have hsum : ∑ C ∈ edgeComponents (diagramInterior D),
      (((C.image Prod.fst).card : ℤ) + (C.image Prod.snd).card) =
      ∑ C ∈ edgeComponents (diagramInterior D), ((span C : ℤ) + 1) :=
    Finset.sum_congr rfl hc
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
  linarith
