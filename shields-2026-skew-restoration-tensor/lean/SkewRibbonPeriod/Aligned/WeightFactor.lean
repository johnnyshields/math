-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/WeightFactor.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/WeightFactor.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/WeightFactor.lean (dependency closure of the cell admission)
import SkewCofactorIndependence.Base.WeightedPolynomials
import SkewGluing.CellSchur

/-!
# Factors of a weighted-homogeneous polynomial are weighted homogeneous

Supports `prop:full-image` in `shields-2026-skew-ribbon-period.tex` (`app:aligned`), the step
"reduce `T_1/T_0 = P/G` with `P`, `G` coprime and weighted homogeneous".

Over a domain, the least weight of a product is the sum of the least weights of its factors, and
the same holds for the largest weight (the least weight for the negated weight).  If `φ ψ` is
weighted homogeneous, its least and largest weights agree, so each factor's least and largest
weights agree as well.

Sorry-free.
-/

namespace SkewRibbonPeriod

open MvPolynomial SkewCofactorIndependence.Base

section Real

variable {σ R : Type*} [CommRing R]

theorem leastWeight_of_isWeightedHomogeneous {w : σ → ℝ} {p : MvPolynomial σ R} {n : ℝ}
    (hp0 : p ≠ 0) (hp : IsWeightedHomogeneous w p n) : leastWeight w p = n := by
  obtain ⟨d, hd, hw⟩ := exists_leastWeight_monomial (w := w) hp0
  rw [← hw, hp hd]

theorem weight_neg (w : σ → ℝ) (d : σ →₀ ℕ) :
    Finsupp.weight (-w) d = -Finsupp.weight w d := by
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_neg_distrib]

theorem isWeightedHomogeneous_neg_iff {w : σ → ℝ} {p : MvPolynomial σ R} {n : ℝ} :
    IsWeightedHomogeneous (-w) p (-n) ↔ IsWeightedHomogeneous w p n := by
  constructor
  · intro h d hd
    have := h hd
    rw [weight_neg] at this
    linarith
  · intro h d hd
    rw [weight_neg, h hd]

/-- **Factors of a weighted-homogeneous product, real weights.** -/
theorem isWeightedHomogeneous_left_of_mul [IsDomain R] {w : σ → ℝ} {φ ψ : MvPolynomial σ R} {n : ℝ}
    (hφ : φ ≠ 0) (hψ : ψ ≠ 0) (h : IsWeightedHomogeneous w (φ * ψ) n) :
    IsWeightedHomogeneous w φ (leastWeight w φ) := by
  have h0 : φ * ψ ≠ 0 := mul_ne_zero hφ hψ
  have hlo := leastWeight_mul (w := w) hφ hψ
  have hhi := leastWeight_mul (w := -w) hφ hψ
  rw [leastWeight_of_isWeightedHomogeneous h0 h] at hlo
  rw [leastWeight_of_isWeightedHomogeneous h0 (isWeightedHomogeneous_neg_iff.2 h)] at hhi
  -- each factor's monomials lie between its least and largest weight
  have hb : ∀ {χ : MvPolynomial σ R} (d : σ →₀ ℕ), χ.coeff d ≠ 0 →
      leastWeight w χ ≤ Finsupp.weight w d ∧ Finsupp.weight w d ≤ -leastWeight (-w) χ := by
    intro χ d hd
    refine ⟨leastWeight_lowerBound w χ d hd, ?_⟩
    have := leastWeight_lowerBound (-w) χ d hd
    rw [weight_neg] at this
    linarith
  obtain ⟨dφ, hdφ, -⟩ := exists_leastWeight_monomial (w := w) hφ
  obtain ⟨dψ, hdψ, -⟩ := exists_leastWeight_monomial (w := w) hψ
  have h1 := hb dφ hdφ
  have h2 := hb dψ hdψ
  intro d hd
  have h3 := hb d hd
  linarith

end Real

/-- The degree weight read as a real weight. -/
noncomputable def degWeightR : ℕ+ → ℝ := fun k => ((k : ℕ) : ℝ)

theorem weight_degWeightR (d : ℕ+ →₀ ℕ) :
    Finsupp.weight degWeightR d = ((Finsupp.weight SkewGluing.degWeight d : ℕ) : ℝ) := by
  simp [Finsupp.weight_apply, Finsupp.sum, degWeightR, SkewGluing.degWeight, Nat.cast_sum]

theorem isWeightedHomogeneous_degWeightR {f : MvPolynomial ℕ+ ℚ} {n : ℕ} :
    IsWeightedHomogeneous degWeightR f (n : ℝ) ↔
      IsWeightedHomogeneous SkewGluing.degWeight f n := by
  constructor
  · intro h d hd
    have := h hd
    rw [weight_degWeightR] at this
    exact_mod_cast this
  · intro h d hd
    rw [weight_degWeightR, h hd]

/-- **Factors of a weighted-homogeneous product are weighted homogeneous.** -/
theorem exists_isWeightedHomogeneous_of_mul {φ ψ : MvPolynomial ℕ+ ℚ} {n : ℕ} (hφ : φ ≠ 0)
    (hψ : ψ ≠ 0) (h : IsWeightedHomogeneous SkewGluing.degWeight (φ * ψ) n) :
    ∃ m : ℕ, IsWeightedHomogeneous SkewGluing.degWeight φ m := by
  have hR := isWeightedHomogeneous_left_of_mul hφ hψ (isWeightedHomogeneous_degWeightR.2 h)
  obtain ⟨d, hd⟩ := exists_coeff_ne_zero hφ
  refine ⟨Finsupp.weight SkewGluing.degWeight d, isWeightedHomogeneous_degWeightR.1 ?_⟩
  have := hR hd
  rw [weight_degWeightR] at this
  rw [this]
  exact hR

end SkewRibbonPeriod
