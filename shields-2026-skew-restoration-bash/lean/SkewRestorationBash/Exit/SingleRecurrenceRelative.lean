/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SingleRecurrence

/-!
# The native series against the head responses, and the paired product

Algebraic content of the relative form and of the paired product of the native series.  The
series `U` has the response of the current head as its coefficient at the current grid, and the
kernel `C^M` acts on the earlier coefficients to give the response of the native `M` head in the
same preceding context.  Both identifications are the defining relations of the series and of the
kernel and are taken as hypotheses on the response functions.  Then:

* `response_difference`: for an arbitrary current coefficient, the coefficient of
  `V = (1 - C^M) U` is the difference of the two responses;
* `native_head_response`: for a native head, that difference is `ε_j ∑_{i<j} Γ_{j-i} v_i`;
* `native_paired_product`: if the products of the two ends agree modulo `x^M` after the common
  directional generators (units) are cancelled, the products of `V` agree modulo `x^M`.
-/

namespace SkewRestorationBash

namespace Recurrence

open PowerSeries

variable {R : Type*} [CommRing R]

/-- The relative form: for an arbitrary current coefficient `Ψ j = [x^j] U` and the native `M`
response `ΨM j = ∑_{i<j} [x^{j-i}] C^M · [x^i] U` in the same preceding context,
`[x^j] ((1 - C^M) U) = Ψ j - ΨM j`. -/
theorem response_difference (CM U : PowerSeries R) (hM : constantCoeff CM = 0)
    (Ψ ΨM : ℕ → R)
    (hΨ : ∀ j, 1 ≤ j → Ψ j = coeff j U)
    (hΨM : ∀ j, 1 ≤ j → ΨM j = ∑ i ∈ Finset.range j, coeff (j - i) CM * coeff i U)
    (j : ℕ) (hj : 1 ≤ j) :
    coeff j ((1 - CM) * U) = Ψ j - ΨM j := by
  rw [hΨ j hj, hΨM j hj, sub_mul, one_mul, map_sub, coeff_mul_range _ _ hM j]

/-- For a native head, the response difference is the recurrence term
`ε_j ∑_{i<j} Γ_{j-i} v_i`, where `Ψ j` is the response of the head with the label of `w j`. -/
theorem native_head_response (CΦ CM A U : PowerSeries R) (w : ℕ → Bool)
    (hΦ : constantCoeff CΦ = 0) (hM : constantCoeff CM = 0)
    (hA : A * (1 - CM) = 1)
    (hU0 : coeff 0 U = 1)
    (hU : ∀ j, 1 ≤ j → coeff j U =
      ∑ i ∈ Finset.range j,
        coeff (j - i) (if w j then CΦ else CM) * coeff i U)
    (Ψ ΨM : ℕ → R)
    (hΨ : ∀ j, 1 ≤ j → Ψ j =
      ∑ i ∈ Finset.range j, coeff (j - i) (if w j then CΦ else CM) * coeff i U)
    (hΨM : ∀ j, 1 ≤ j → ΨM j = ∑ i ∈ Finset.range j, coeff (j - i) CM * coeff i U)
    (j : ℕ) (hj : 1 ≤ j) :
    Ψ j - ΨM j = (if w j then 1 else 0) * ∑ i ∈ Finset.range j,
      coeff (j - i) (A * (CΦ - CM)) * coeff i ((1 - CM) * U) := by
  rw [← response_difference CM U hM Ψ ΨM (fun j hj => (hΨ j hj).trans (hU j hj).symm) hΨM j hj]
  exact (native_recurrence CΦ CM A U w hΦ hM hA hU0 hU).2 j hj

/-- The paired product.  The two ends of the specified mate (`U¹`) and of the source (`U⁰`) share
the directional generators `Gm`, `Gp` (units) and the all-`M` reference series `Am`, `Ap`, where
`Am (1 - CMm) = 1` and `Ap (1 - CMp) = 1`.  If the products of the two ends agree modulo `x^M`
once the generators are attached, then the products of `V = (1 - C^M) U` agree modulo `x^M`. -/
theorem native_paired_product (M : ℕ)
    (Gm Gp CMm CMp Am Ap Um1 Up1 Um0 Up0 : PowerSeries R)
    (hGm : IsUnit Gm) (hGp : IsUnit Gp)
    (hAm : Am * (1 - CMm) = 1) (hAp : Ap * (1 - CMp) = 1)
    (hprod : (X : PowerSeries R) ^ M ∣
      (Gm * Um1) * (Gp * Up1) - (Gm * Um0) * (Gp * Up0)) :
    (X : PowerSeries R) ^ M ∣
      ((1 - CMm) * Um1) * ((1 - CMp) * Up1) - ((1 - CMm) * Um0) * ((1 - CMp) * Up0) := by
  have hAm' : IsUnit Am := IsUnit.of_mul_eq_one _ hAm
  have hAp' : IsUnit Ap := IsUnit.of_mul_eq_one _ hAp
  -- the generators cancel
  have h1 : (X : PowerSeries R) ^ M ∣ Um1 * Up1 - Um0 * Up0 := by
    have e : (Gm * Um1) * (Gp * Up1) - (Gm * Um0) * (Gp * Up0) =
        (Gm * Gp) * (Um1 * Up1 - Um0 * Up0) := by ring
    rw [e] at hprod
    exact (IsUnit.dvd_mul_left (hGm.mul hGp)).mp hprod
  -- `U = A V`, so the products differ by the unit `Am Ap`
  have hU : ∀ (A C U : PowerSeries R), A * (1 - C) = 1 → A * ((1 - C) * U) = U := by
    intro A C U h
    rw [← mul_assoc, h, one_mul]
  have e2 : Um1 * Up1 - Um0 * Up0 = (Am * Ap) *
      (((1 - CMm) * Um1) * ((1 - CMp) * Up1) - ((1 - CMm) * Um0) * ((1 - CMp) * Up0)) := by
    have a1 := hU Am CMm Um1 hAm
    have a2 := hU Am CMm Um0 hAm
    have a3 := hU Ap CMp Up1 hAp
    have a4 := hU Ap CMp Up0 hAp
    calc Um1 * Up1 - Um0 * Up0
        = (Am * ((1 - CMm) * Um1)) * (Ap * ((1 - CMp) * Up1)) -
          (Am * ((1 - CMm) * Um0)) * (Ap * ((1 - CMp) * Up0)) := by rw [a1, a2, a3, a4]
      _ = _ := by ring
  rw [e2] at h1
  exact (IsUnit.dvd_mul_left (hAm'.mul hAp')).mp h1

end Recurrence

end SkewRestorationBash
