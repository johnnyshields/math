-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveDetCorner.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveDetCorner.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveDetCorner.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Faithful.FreshCoefficient
import SkewRibbonPeriod.Aligned.LiftSection.SectionSeries
import SkewRibbonPeriod.Aligned.LiftSection.ProbeCoframe

/-!
# The proper corner of a row probe depends only on the low labels

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`, `eq:positive-section`, `eq:exact-corner-transport`,
`eq:phi`).

For a legal mark `η` of period `q` and width `u`, the coefficient of the top pivot `h_{jq+u}` in the
row image `Φ_η(h_j) = A^{j-1} s_{Row_j ∘_η E}` is the exact product
`(-1)^{r_j - 1} A^{j-1} Θ C^j B^{j-1}`, a polynomial in the generators below `q`
(`pderiv_compositionMap_X`).  Consequently its value at a series `H` depends only on the
coefficients `[z^m] H`, `0 < m < q` (`evalSeries_eq_of_isBelow`): the positive section leaves these
unchanged, so the proper corner of every row probe is the same at the section as at the raw labels
(`PositiveProperDet`).  This is the independence of the proper determinant of `Row_j ∘ E` from the
free series `Y`, `S`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor MvPolynomial

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- A polynomial in the generators below `q` is evaluated by the coefficients `[z^m] H`,
`0 < m < q`, alone. -/
theorem evalSeries_eq_of_isBelow {q : ℕ} {f : Lambda} (hf : IsBelow q f)
    {H H' : PowerSeries K}
    (h : ∀ m : ℕ, 0 < m → m < q → PowerSeries.coeff m H = PowerSeries.coeff m H') :
    evalSeries H f = evalSeries H' f := by
  have hf' : f ∈ Algebra.adjoin ℚ (MvPolynomial.X '' {k : ℕ+ | (k : ℕ) < q}) := hf
  clear hf
  induction hf' using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨k, hk, rfl⟩ := hx
    simp only [evalSeries, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
    exact h k k.pos hk
  | algebraMap r =>
    simp only [evalSeries, MvPolynomial.algebraMap_eq, MvPolynomial.coe_eval₂Hom,
      MvPolynomial.eval₂_C]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]

/-- **The exact top corner of the row probe.**  The derivative of the row image
`Φ_η(h_j) = A^{j-1} s_{Row_j ∘_η E}` in the top pivot is `(-1)^{r_j - 1} A^{j-1} Θ C^j B^{j-1}`
(`eq:phi`, `eq:exact-corner-transport`), with `r_j` the number of rows of the probe. -/
theorem pderiv_compositionMap_X {η : MarkedInner} (hη : η.IsLegal) (j : ℕ+) :
    pderiv (pv (periodPNat η hη) η.width j) (compositionMap η (MvPolynomial.X j)) =
      (-1 : Lambda) ^ (((rowComposite η j).image Prod.fst).card - 1) *
        (normalizerRow η ^ ((j : ℕ) - 1) *
          (((toCornerMark η).normalTheta (toCornerMark_isLegal hη)) *
            ((toCornerMark η).normalC (toCornerMark_isLegal hη)) ^ (j : ℕ) *
            ((toCornerMark η).normalB (toCornerMark_isLegal hη)) ^ ((j : ℕ) - 1))) := by
  set L := pv (periodPNat η hη) η.width j with hLdef
  have hLn : (L : ℕ) = (j : ℕ) * η.period.toNat + η.width := by
    simp [hLdef, pv_coe, periodPNat_coe]
  obtain ⟨hcon, hspan⟩ := rowComposite_connected hη j
  have hLspan : (L : ℕ) = span (rowComposite η j) := hLn.trans hspan.symm
  have hc := toCornerMark_isLegal hη
  have hcomp : (toCornerMark η).compose (CornerGluing.horizontalRow j) = rowComposite η j := by
    rw [toCornerMark_compose, rowComposite_eq_rowCells]
    congr 1
  have hcorner := CornerGluing.pderiv_cellSchur_corner (D := rowComposite η j) hcon L hLspan
  have hnorm := hc.interiorSchur_compose_row_normalization (m := (j : ℕ)) j.pos
  have hnorm := by simpa only [hcomp] using hnorm
  rw [← cellSchur_eq_corner hcon] at hcorner
  have hdiff := hcorner.trans (by rw [hnorm])
  have hc₀ : pderiv L (cellSchur (rowComposite η j)) = (-1) ^
      (((rowComposite η j).image Prod.fst).card - 1) *
      (((toCornerMark η).normalTheta hc) * ((toCornerMark η).normalC hc) ^ (j : ℕ) *
        ((toCornerMark η).normalB hc) ^ ((j : ℕ) - 1)) := by
    simpa using hdiff
  have hAb : IsBelow η.period.toNat (normalizerRow η) := (normalizers_mem_supported hη).1
  have hAL : normalizerRow η ^ ((j : ℕ) - 1) ∈ supported ℚ {k : ℕ+ | k ≠ L} := by
    refine supported_mono (fun k hk => ?_) (hAb.pow _)
    intro hkL
    subst hkL
    have hj := j.pos
    have hp := hη.period_pos
    simp only [Set.mem_ofPred_eq] at hk
    have : η.period.toNat ≤ (j : ℕ) * η.period.toNat := Nat.le_mul_of_pos_left _ j.pos
    omega
  rw [compositionMap_X]
  unfold modifiedGen
  rw [Derivation.leibniz, pderiv_eq_zero_of_notMem_vars (notMem_vars_of_mem_supported hAL), hc₀]
  simp only [smul_eq_mul, mul_zero, add_zero]
  ring

/-- The top corner of the row image uses only generators below the period. -/
theorem pderiv_compositionMap_X_isBelow {η : MarkedInner} (hη : η.IsLegal) (j : ℕ+) :
    IsBelow η.period.toNat
      (pderiv (pv (periodPNat η hη) η.width j) (compositionMap η (MvPolynomial.X j))) := by
  obtain ⟨c, d, x, hx, heq, -, hcb, hdb⟩ := fresh_pivot_coefficient hη j
  have hxL : x = pv (periodPNat η hη) η.width j := by
    apply PNat.coe_injective
    rw [hx]; simp [pv_coe, periodPNat_coe]
  have hpx : η.period.toNat ≤ (x : ℕ) := by
    rw [hx]
    exact le_trans (Nat.le_mul_of_pos_left _ j.pos) (Nat.le_add_right _ _)
  have hcx : c ∈ supported ℚ {k : ℕ+ | k ≠ x} :=
    supported_mono (fun k hk hkx => by
      subst hkx; simp only [Set.mem_ofPred_eq] at hk; omega) hcb
  have hdx : d ∈ supported ℚ {k : ℕ+ | k ≠ x} := by
    apply mem_supported.mpr
    intro k hk hkx
    have := mem_supported.mp hdb hk
    simp only [Set.mem_ofPred_eq] at this
    subst hkx
    exact lt_irrefl _ this
  rw [← hxL, heq, map_add, Derivation.leibniz,
    pderiv_eq_zero_of_notMem_vars (notMem_vars_of_mem_supported hcx),
    pderiv_eq_zero_of_notMem_vars (notMem_vars_of_mem_supported hdx), pderiv_X_self]
  simpa using hcb

end SkewRibbonPeriod
