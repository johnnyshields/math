-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Faithful/FreshCoefficient.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Faithful/FreshCoefficient.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Faithful/FreshCoefficient.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Faithful.Faithful
import SkewRibbonPeriod.Aligned.Statements
import SkewRibbonPeriod.Aligned.CornerBridge

/-!
# The fresh pivot coefficients of the fine row map

Supports `lem:faithful` and `app:aligned` in `shields-2026-skew-ribbon-period.tex`, through
`eq:exact-corner-transport`.

For a legal mark `η` of period `q` and width `u`, the generator image
`Φ_η(h_j) = A^{j-1} s_{Row_j ∘_η E}` equals `c_j h_{jq+u} + d_j` with `c_j` nonzero and using only
generators below `q`, and `d_j` using only generators below `jq+u`.  The coefficient is
`A^{j-1}` times the signed corner of the row composite, and corner transport
(`CornerGluing.MarkedInner.IsLegal.interiorSchur_compose_row_normalization`) identifies that corner
with `Θ C^j B^{j-1}`, whose factors have span below the period.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor MvPolynomial

/-- A polynomial whose generator span is below `d` uses only generators below `d`. -/
theorem isBelow_of_polynomialSpan_lt {d : ℕ} {f : Lambda}
    (h : SkewCornerDescent.Matrix.polynomialSpan f < d) : IsBelow d f := by
  apply mem_supported.mpr
  intro k hk
  have : (k : ℕ) ≤ SkewCornerDescent.Matrix.polynomialSpan f := Finset.le_sup hk
  exact lt_of_le_of_lt this h

theorem IsBelow.mul {d : ℕ} {f g : Lambda} (hf : IsBelow d f) (hg : IsBelow d g) :
    IsBelow d (f * g) := Subalgebra.mul_mem _ hf hg

theorem IsBelow.pow {d : ℕ} {f : Lambda} (hf : IsBelow d f) (n : ℕ) : IsBelow d (f ^ n) :=
  Subalgebra.pow_mem _ hf n

/-- The signed top corner of the row composite is below the period. -/
theorem rowComposite_top_below {η : MarkedInner} (hη : η.IsLegal) (j : ℕ+) (L : ℕ+)
    (hL : (L : ℕ) = span (rowComposite η j)) {c₀ : Lambda}
    (hder : pderiv L (cellSchur (rowComposite η j)) = c₀) : IsBelow η.period.toNat c₀ := by
  have hc := toCornerMark_isLegal hη
  have hcomp : (toCornerMark η).compose (CornerGluing.horizontalRow j) = rowComposite η j := by
    rw [toCornerMark_compose, rowComposite_eq_rowCells]
    congr 1
  obtain ⟨hcon, -⟩ := rowComposite_connected hη j
  have hcorner := CornerGluing.pderiv_cellSchur_corner (D := rowComposite η j) hcon L hL
  have hnorm := hc.interiorSchur_compose_row_normalization (m := (j : ℕ)) j.pos
  have hnorm := by simpa only [hcomp] using hnorm
  rw [← cellSchur_eq_corner hcon] at hcorner
  rw [hder] at hcorner
  have hdiff := hcorner.trans (by rw [hnorm])
  have hp : (η.period : ℤ) = (η.period.toNat : ℤ) := (Int.toNat_of_nonneg hη.period_pos.le).symm
  have hW : (SkewCornerDescent.Matrix.polynomialSpan ((toCornerMark η).normalA hc) : ℤ) ≤ η.width ∧
      (SkewCornerDescent.Matrix.polynomialSpan ((toCornerMark η).normalB hc) : ℤ) ≤ η.width :=
    hc.normal_mark_spans
  have hC : (SkewCornerDescent.Matrix.polynomialSpan ((toCornerMark η).normalC hc) : ℤ) ≤
      max 0 (η.period - η.width - 2) := hc.normalC_span_le
  have hT : (SkewCornerDescent.Matrix.polynomialSpan ((toCornerMark η).normalTheta hc) : ℤ) ≤
      max 0 ((η.width : ℤ) - 1) := hc.normalTheta_span_le
  have hw := hη.2.2.1.2
  have hq : 0 < η.period := hη.period_pos
  have bT : IsBelow η.period.toNat ((toCornerMark η).normalTheta hc) := by
    apply isBelow_of_polynomialSpan_lt
    have : ((SkewCornerDescent.Matrix.polynomialSpan ((toCornerMark η).normalTheta hc) : ℕ) : ℤ) <
        (η.period.toNat : ℤ) := by
      rw [← hp]; omega
    exact_mod_cast this
  have bB : IsBelow η.period.toNat ((toCornerMark η).normalB hc) := by
    apply isBelow_of_polynomialSpan_lt
    have : ((SkewCornerDescent.Matrix.polynomialSpan ((toCornerMark η).normalB hc) : ℕ) : ℤ) <
        (η.period.toNat : ℤ) := by
      rw [← hp]; omega
    exact_mod_cast this
  have bC : IsBelow η.period.toNat ((toCornerMark η).normalC hc) := by
    apply isBelow_of_polynomialSpan_lt
    have : ((SkewCornerDescent.Matrix.polynomialSpan ((toCornerMark η).normalC hc) : ℕ) : ℤ) <
        (η.period.toNat : ℤ) := by
      rw [← hp]
      have := Int.natCast_nonneg η.width
      omega
    exact_mod_cast this
  have hint : IsBelow η.period.toNat
      (((toCornerMark η).normalTheta hc) * ((toCornerMark η).normalC hc) ^ (j : ℕ) *
        ((toCornerMark η).normalB hc) ^ ((j : ℕ) - 1)) :=
    (bT.mul (bC.pow _)).mul (bB.pow _)
  have hsign : IsBelow η.period.toNat
      ((-1 : Lambda) ^ (((rowComposite η j).image Prod.fst).card - 1)) :=
    IsBelow.pow (Subalgebra.neg_mem _ (Subalgebra.one_mem _)) _
  have : c₀ = (-1) ^ (((rowComposite η j).image Prod.fst).card - 1) *
      (((toCornerMark η).normalTheta hc) * ((toCornerMark η).normalC hc) ^ (j : ℕ) *
        ((toCornerMark η).normalB hc) ^ ((j : ℕ) - 1)) := by
    have := hdiff
    simpa using this
  rw [this]
  exact hsign.mul hint

/-- The strong form of the fresh pivot coefficients: `Φ_η(h_j) = c h_{jq+u} + d` with `c ≠ 0`
below `q` and `d` below `jq + u`. -/
def FreshPivotCoefficientBelow (η : MarkedInner) : Prop :=
  ∀ j : ℕ+, ∃ (c d : Lambda) (x : ℕ+), (x : ℕ) = j * η.period.toNat + η.width ∧
    SkewMarkedFactor.compositionMap η (X j) = c * X x + d ∧ c ≠ 0 ∧
    IsBelow η.period.toNat c ∧ IsBelow x d

/-- **The fresh pivot coefficients.**  For a legal mark, `Φ_η(h_j) = c h_{jq+u} + d` with `c ≠ 0`
below `q` and `d` below `jq + u`. -/
theorem fresh_pivot_coefficient {η : MarkedInner} (hη : η.IsLegal) :
    FreshPivotCoefficientBelow η := by
  intro j
  set L := pv (periodPNat η hη) η.width j with hLdef
  have hLn : (L : ℕ) = (j : ℕ) * η.period.toNat + η.width := by
    simp [hLdef, pv_coe, periodPNat_coe]
  obtain ⟨hcon, hspan⟩ := rowComposite_connected hη j
  have hLspan : (L : ℕ) = span (rowComposite η j) := hLn.trans hspan.symm
  obtain ⟨c₀, r₀, hc₀, hr₀, hc₀0, hdec⟩ := cellSchur_top_decomp hcon L hLspan
  have hder : pderiv L (cellSchur (rowComposite η j)) = c₀ := by
    rw [hdec, map_add, Derivation.leibniz,
      pderiv_eq_zero_of_notMem_vars (notMem_vars_of_mem_supported hc₀),
      pderiv_eq_zero_of_notMem_vars (notMem_vars_of_mem_supported hr₀), pderiv_X_self]
    simp
  have hb₀ := rowComposite_top_below hη j L hLspan hder
  have hA0 : normalizerRow η ≠ 0 := SkewGluing.Plan.MarkFacts.cellSchur_ne_zero hη.isSkew_W
  have hAb : IsBelow η.period.toNat (normalizerRow η) :=
    (normalizers_mem_supported hη).1
  have hAL : normalizerRow η ^ ((j : ℕ) - 1) ∈ supported ℚ {k : ℕ+ | k ≠ L} := by
    refine supported_mono (fun k hk => ?_) (hAb.pow _)
    intro hkL
    subst hkL
    have hj := j.pos
    have hp := hη.period_pos
    simp only [Set.mem_ofPred_eq] at hk
    have : η.period.toNat ≤ (j : ℕ) * η.period.toNat := Nat.le_mul_of_pos_left _ j.pos
    omega
  have heq : compositionMap η (X j) = (normalizerRow η ^ ((j : ℕ) - 1) * c₀) * X L +
      normalizerRow η ^ ((j : ℕ) - 1) * r₀ := by
    rw [compositionMap_X]
    unfold modifiedGen
    rw [hdec]; ring
  have hpL : η.period.toNat ≤ (L : ℕ) := by
    rw [hLn]; exact le_trans (Nat.le_mul_of_pos_left _ j.pos) (Nat.le_add_right _ _)
  have hAle : normalizerRow η ^ ((j : ℕ) - 1) ∈ supported ℚ {k : ℕ+ | (k : ℕ) ≤ L} :=
    supported_mono (fun k hk => le_trans (le_of_lt hk) hpL) (hAb.pow _)
  have hmg : compositionMap η (X j) ∈ supported ℚ {k : ℕ+ | (k : ℕ) ≤ L} := by
    rw [compositionMap_X]
    unfold modifiedGen
    refine Subalgebra.mul_mem _ hAle ?_
    have := cellSchur_mem_smallGens hcon.1
    rw [← hLspan] at this
    exact this
  have hXL : (X L : Lambda) ∈ supported ℚ {k : ℕ+ | (k : ℕ) ≤ L} :=
    (X_mem_supported (R := ℚ)).2 (by simp)
  have hcle : normalizerRow η ^ ((j : ℕ) - 1) * c₀ ∈ supported ℚ {k : ℕ+ | (k : ℕ) ≤ L} :=
    Subalgebra.mul_mem _ hAle (supported_mono (fun k hk => le_trans (le_of_lt hk) hpL) hb₀)
  refine ⟨normalizerRow η ^ ((j : ℕ) - 1) * c₀, normalizerRow η ^ ((j : ℕ) - 1) * r₀, L,
    hLn, heq, mul_ne_zero (pow_ne_zero _ hA0) hc₀0, (hAb.pow _).mul hb₀, ?_⟩
  have hfree : normalizerRow η ^ ((j : ℕ) - 1) * r₀ ∈ supported ℚ {k : ℕ+ | k ≠ L} :=
    Subalgebra.mul_mem _ hAL hr₀
  have hle : normalizerRow η ^ ((j : ℕ) - 1) * r₀ ∈ supported ℚ {k : ℕ+ | (k : ℕ) ≤ L} := by
    have : normalizerRow η ^ ((j : ℕ) - 1) * r₀ =
        compositionMap η (X j) - (normalizerRow η ^ ((j : ℕ) - 1) * c₀) * X L := by
      rw [heq]; ring
    rw [this]
    exact Subalgebra.sub_mem _ hmg (Subalgebra.mul_mem _ hcle hXL)
  apply mem_supported.mpr
  intro k hk
  have h1 := mem_supported.mp hfree hk
  have h2 := mem_supported.mp hle hk
  simp only [Set.mem_ofPred_eq] at h1 h2 ⊢
  exact lt_of_le_of_ne h2 (fun e => h1 (PNat.eq e))

end SkewRibbonPeriod
