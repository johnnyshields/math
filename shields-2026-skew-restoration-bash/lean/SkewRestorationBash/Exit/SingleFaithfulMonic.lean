/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.WholeProductEquivalence
import SkewRestorationBash.Exit.SingleFaithfulRecognition

/-!
# Injectivity on positive heads from equal monic quotients

`monic_whole_eq_iff_cellSchur_eq` is the whole-product equivalence: equal monic quotients
`χ_B = s_B / ∂_{h_S} s_B` of two connected diagrams of one span give equal wholes (irreducible,
degree one in the top raw, nonzero top derivative of degree zero, integral primitivity and
positivity).  With coframe cancellation and half-span recognition this gives the injectivity of
the response on positive heads.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod.Response
open scoped Polynomial

/-- Two positive heads of one span with equal monic quotients, and with the paired caps equal below
the span, are equal up to translation.  The inputs `hχ` (equal top-derivative quotients of the
responses: "At common head span `v\le d`, top derivatives compare `\partial_{h_v}s_B/s_B`") and
`hprod` ("The remaining high derivatives of the now equally normalized caps give
`R_Q L_{B_0}=R_Q L_{B_1}` in every degree below `v`") are the open hypotheses. -/
theorem theta_injective_monic {B₀ B₁ : Diagram} (h₀ : IsConnectedSkew B₀)
    (h₁ : IsConnectedSkew B₁) (hS : span B₀ = span B₁)
    (hχ : profileMonicWhole (cellProfile B₀).2 = profileMonicWhole (cellProfile B₁).2)
    {v : ℕ} (hspan : span B₀ ≤ v) {R : PhysicalCoframeField[X]} (hR : R.coeff 0 = 1)
    (hprod : ∀ k < v, (R * cellPhysicalCoframe B₀).coeff k =
      (R * cellPhysicalCoframe B₁).coeff k) :
    ∃ u, B₀ = translate u B₁ :=
  head_recognition h₀ h₁ ((monic_whole_eq_iff_cellSchur_eq h₀ h₁ hS).mp hχ) hspan
    (Faithful.cancel_coframe hR v hprod)

/-- Equal monic quotients of two connected heads of one span give equal own cap products below the
span: the "equally normalized caps" of the faithful-residue proof. -/
theorem cap_product_eq_of_monic_eq {B₀ B₁ : Diagram} (h₀ : IsConnectedSkew B₀)
    (h₁ : IsConnectedSkew B₁) (hS : span B₀ = span B₁)
    (hχ : profileMonicWhole (cellProfile B₀).2 = profileMonicWhole (cellProfile B₁).2) :
    ∀ k < span B₀, (wholeCapProduct B₀).coeff k = (wholeCapProduct B₁).coeff k :=
  whole_cap_product_eq_of_cellSchur_eq h₀ h₁ hS ((monic_whole_eq_iff_cellSchur_eq h₀ h₁ hS).mp hχ)

end SkewRestorationBash
