-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/FreshPrimitive.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/FreshPrimitive.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/FreshPrimitive.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.FullImageCore
import SkewRibbonPeriod.Aligned.IntegralContent
import CornerGluing.TransportCoefficient
import CornerGluing.InteriorBounds

/-!
# The fresh pivot coefficients are primitive

Supports `app:aligned` in `shields-2026-skew-ribbon-period.tex`: "Its fresh coefficient at
`h_{jd+v}` ... is nonzero, primitive, and uses only generators below `d`."

`Φ_η(h_j) = A^{j-1} s_{Row_j ∘_η E} = c_j h_{jq+u} + d_j`.  The coefficient `c_j` is the derivative
in the top generator, which is `A^{j-1}` times the signed function of the interior of the row
composite (`CornerGluing.pderiv_cellSchur_corner`).  Skew Schur functions are integral with a
coefficient one, hence primitive, and Gauss's lemma gives `c_j` primitive; `d_j` is integral.
Consequently `Φ_η` sends primitive integral polynomials to primitive integral polynomials.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor MvPolynomial

/-- On every skew diagram the two skew Schur functions agree. -/
theorem skewCellSchur_eq_corner {D : Diagram} (hD : IsSkew D) :
    SkewGluing.cellSchur D = CornerGluing.cellSchur D hD := by
  unfold SkewGluing.cellSchur CornerGluing.cellSchur
  rw [← Finset.prod_attach (SkewGluing.edgeComponents D)]
  apply Finset.prod_congr rfl
  intro C _
  have hC : IsConnectedSkew C.1 := CornerGluing.isConnectedSkew_component hD C.2
  rw [SkewGluing.connectedSchur_of_isConnectedSkew hC,
    ← SkewGluing.cellSchur_of_isConnectedSkew hC, cellSchur_eq_corner hC,
    CornerGluing.cellSchur_eq_connected hC]

/-- The function of a skew diagram is primitive integral. -/
theorem isPrimitiveIntegral_cellSchur {D : Diagram} (hD : IsSkew D) :
    IsPrimitiveIntegral (cellSchur D) :=
  isPrimitiveIntegral_of_coeff (integral_polynomial_cell_schur hD)
    (Or.inl (coefficient_one_minimum_cell_schur hD).1)

theorem isPrimitiveIntegral_one : IsPrimitiveIntegral (1 : Lambda) :=
  isPrimitiveIntegral_of_coeff integral_polynomial_one (m := 0) (Or.inl (by simp))

theorem IsPrimitiveIntegral.pow {f : Lambda} (hf : IsPrimitiveIntegral f) (n : ℕ) :
    IsPrimitiveIntegral (f ^ n) := by
  induction n with
  | zero => simpa using isPrimitiveIntegral_one
  | succ n ih => rw [pow_succ]; exact ih.mul hf

theorem isPrimitiveIntegral_neg_one_pow (n : ℕ) : IsPrimitiveIntegral ((-1 : Lambda) ^ n) :=
  (isPrimitiveIntegral_one.neg).pow n

/-- **The fresh pivot coefficients, primitive form.** -/
theorem compositionMap_primitive_form {η : MarkedInner} (hη : η.IsLegal) :
    ∃ c d : ℕ+ → Lambda, (∀ j, c j ≠ 0) ∧
      (∀ j, c j ∈ supported ℚ {k : ℕ+ | (k : ℕ) < periodPNat η hη}) ∧
      (∀ j, d j ∈ supported ℚ {k : ℕ+ | k < pv (periodPNat η hη) η.width j}) ∧
      (∀ j, IsPrimitiveIntegral (c j)) ∧ (∀ j, IntegralPolynomial (d j)) ∧
      ∀ F : Lambda, compositionMap η F =
        aeval (fun j => c j * X (pv (periodPNat η hη) η.width j) + d j) F := by
  obtain ⟨c, d, hc0, hc, hd, hform⟩ := compositionMap_pivot_form hη
  have hXj : ∀ j, compositionMap η (X j) = c j * X (pv (periodPNat η hη) η.width j) + d j := by
    intro j; rw [hform, aeval_X]
  have hAs : normalizerRow η ∈ supported ℚ {k : ℕ+ | (k : ℕ) < periodPNat η hη} := by
    have := (normalizers_mem_supported hη).1
    refine supported_mono (fun k hk => ?_) this
    simpa [periodPNat_coe] using hk
  have hAprim : IsPrimitiveIntegral (normalizerRow η) := isPrimitiveIntegral_cellSchur hη.isSkew_W
  have hcp : ∀ j, IsPrimitiveIntegral (c j) := by
    intro j
    -- `c_j` is the top derivative of `Φ(h_j)`
    set L := pv (periodPNat η hη) η.width j with hL
    obtain ⟨hcon, hspan⟩ := rowComposite_connected hη j
    have hLs : (L : ℕ) = span (rowComposite η j) := by
      rw [hspan, hL, pv_coe, periodPNat_coe]
    have hdL : pderiv L (d j) = 0 := by
      apply pderiv_eq_zero_of_notMem_vars
      exact notMem_vars_of_mem_supported' (hd j) (by simp [hL])
    have hcj : pderiv L (compositionMap η (X j)) = c j := by
      rw [hXj, map_add, Derivation.leibniz, pderiv_pv_low (hc j), pderiv_X_self, hdL]
      simp
    have hcorner := CornerGluing.pderiv_cellSchur_corner (D := rowComposite η j) hcon L hLs
    rw [← cellSchur_eq_corner hcon,
      ← skewCellSchur_eq_corner (CornerGluing.IsSkew.interior hcon.1)] at hcorner
    rw [compositionMap_X] at hcj
    unfold modifiedGen at hcj
    rw [Derivation.leibniz, pderiv_pv_low (Subalgebra.pow_mem _ hAs _), hcorner] at hcj
    simp only [smul_eq_mul, mul_zero, add_zero] at hcj
    rw [← hcj]
    exact (hAprim.pow _).mul ((isPrimitiveIntegral_neg_one_pow _).mul
      (isPrimitiveIntegral_cellSchur (CornerGluing.IsSkew.interior hcon.1)))
  refine ⟨c, d, hc0, hc, hd, hcp, fun j => ?_, hform⟩
  have hmod : IntegralPolynomial (compositionMap η (X j)) := by
    rw [compositionMap_X]
    unfold modifiedGen
    obtain ⟨hcon, -⟩ := rowComposite_connected hη j
    exact integral_polynomial_mul ((hAprim.pow _).1) (integral_polynomial_cell_schur hcon.1)
  have : d j = compositionMap η (X j) - c j * X (pv (periodPNat η hη) η.width j) := by
    rw [hXj]; ring
  rw [this]
  exact integral_polynomial_sub hmod (integral_polynomial_mul (hcp j).1 (integral_polynomial_X _))

/-- **The fine row map preserves primitivity.** -/
theorem compositionMap_isPrimitiveIntegral {η : MarkedInner} (hη : η.IsLegal) {F : Lambda}
    (hF : IsPrimitiveIntegral F) : IsPrimitiveIntegral (compositionMap η F) := by
  obtain ⟨c, d, -, hc, hd, hcp, hdi, hform⟩ := compositionMap_primitive_form hη
  rw [hform]
  exact aeval_isPrimitiveIntegral c d hcp hdi hc hd hF

end SkewRibbonPeriod
