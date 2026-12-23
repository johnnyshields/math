-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/CellOnlyClosing.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/CellOnlyClosing.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/CellOnlyClosing.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.AlignedClosing
import SkewRibbonPeriod.CellCut.ConsumerForm

/-!
# The cell-only branch from the cut theorem's conclusion

Supports the cell-only branch of `prop:aligned-reconstruction` in
`shields-2026-skew-ribbon-period.tex`, section "Integral cuts with a cell-only proper interior",
"Application to the original aligned comparison" (`app:cell-cut`).

The ray of the aligned comparison is `Q_0 = h_1^{c-a} P`.  The gates of `eq:cell-top-gates` on
`Q_0` follow from the full image: `Q_0` is integral, uses no generator above `R`, has
`∂_{h_R} Q_0 = h_1^c` when `∂_{h_R} P = h_1^a`, and has exact `h_1`-valuation `c - a`, since `P` is
irreducible of span `R ≥ 2` and so not associated to `h_1`.  Once `thm:cell-cut` returns
`Q_0 = h_1^{c-a} Q_J`, cancellation gives `P = Q_J`, the canonically phased function of the actual
connected diagram of the profile `J`.

* `not_X_one_dvd`: `h_1 ∤ P`;
* `ray_gates`: the integrality, span, derivative and valuation gates of `h_1^{c-a} P`;
* `canonical_of_cellCut`: `CellCutConclusion (h_1^r P) R c r` gives `CanonicalRealization P`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing MvPolynomial

/-- An irreducible polynomial of generator span at least two is not divisible by `h_1`. -/
theorem not_X_one_dvd {P : Lambda} (hP : Irreducible P) (hspan : 2 ≤ genSpan P) :
    ¬ (X 1 : Lambda) ∣ P := by
  rintro ⟨u, hu⟩
  rcases hP.isUnit_or_isUnit hu with h | h
  · obtain ⟨r, hr⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.1 h
    have := congrArg (totalDegree) hr.2
    rw [totalDegree_X, totalDegree_C] at this
    exact one_ne_zero this
  · obtain ⟨r, hr⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.1 h
    have hv : P.vars ⊆ {1} := by
      rw [hu, hr.2]
      exact (vars_mul _ _).trans (by
        rw [vars_X, vars_C, Finset.union_empty])
    have : genSpan P ≤ 1 := Finset.sup_le fun k hk => by
      have := hv hk
      rw [Finset.mem_singleton] at this
      rw [this]; rfl
    omega

/-- **The gates of the ray** `Q_0 = h_1^{c-a} P`. -/
theorem ray_gates {P : Lambda} {R : ℕ+} (hR : 2 ≤ (R : ℕ)) (hP : IsPrimitiveIntegral P)
    (hirr : Irreducible P) (hspan : genSpan P = R) {a c : ℕ} (hac : a ≤ c)
    (hder : pderiv R P = (X 1 : Lambda) ^ a) :
    SkewRibbonPeriod.IsInt ((X 1 : Lambda) ^ (c - a) * P) ∧
      (∀ k : ℕ+, (R : ℕ) < (k : ℕ) → degreeOf k ((X 1 : Lambda) ^ (c - a) * P) = 0) ∧
      pderiv R ((X 1 : Lambda) ^ (c - a) * P) = (X 1 : Lambda) ^ c ∧
      (X 1 : Lambda) ^ (c - a) ∣ (X 1 : Lambda) ^ (c - a) * P ∧
      ¬ (X 1 : Lambda) ^ (c - a + 1) ∣ (X 1 : Lambda) ^ (c - a) * P := by
  refine ⟨?_, ?_, ?_, dvd_mul_right _ _, ?_⟩
  · -- integrality
    refine ⟨(X 1) ^ (c - a) * P.support.sum fun m => monomial m (Classical.choose (hP.1 m)), ?_⟩
    rw [map_mul, map_pow, map_X]
    congr 1
    rw [map_sum]
    conv_rhs => rw [P.as_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_monomial, eq_intCast, ← Classical.choose_spec (hP.1 m)]
  · intro k hk
    have hk1 : k ≠ 1 := by intro h; rw [h] at hk; simp at hk
    have h1 : degreeOf k ((X 1 : Lambda) ^ (c - a)) = 0 := by
      refine Nat.eq_zero_of_le_zero ((degreeOf_pow_le _ _ _).trans ?_)
      rw [degreeOf_X, if_neg hk1, mul_zero]
    have h2 : degreeOf k P = 0 := by
      by_contra h
      have hmem : k ∈ P.vars := by
        rw [mem_vars_iff_degreeOf_ne_zero] at *; exact h
      have : (k : ℕ) ≤ genSpan P := Finset.le_sup (f := fun k : ℕ+ => (k : ℕ)) hmem
      omega
    have := degreeOf_mul_le k ((X 1 : Lambda) ^ (c - a)) P
    omega
  · have hR1 : R ≠ 1 := by intro h; rw [h] at hR; simp at hR
    rw [Derivation.leibniz, hder, pderiv_X_pow_of_ne hR1, smul_zero, add_zero, smul_eq_mul,
      ← pow_add, Nat.sub_add_cancel hac]
  · rw [pow_succ, mul_comm _ (X 1)]
    intro h
    have hX0 : ((X 1 : Lambda) ^ (c - a)) ≠ 0 := pow_ne_zero _ (X_ne_zero _)
    obtain ⟨w, hw⟩ := h
    have : P = X 1 * w := mul_left_cancel₀ hX0 (by rw [hw]; ring)
    exact not_X_one_dvd hirr (by rw [hspan]; exact hR) ⟨w, this⟩
  where
    pderiv_X_pow_of_ne {i j : ℕ+} (h : i ≠ j) (n : ℕ) : pderiv i ((X j : Lambda) ^ n) = 0 := by
      rw [Derivation.leibniz_pow, pderiv_X_of_ne (Ne.symm h), smul_zero, smul_zero]

/-- **The closing step of the cell-only branch**: `Q_0 = h_1^r Q_J` with `Q_0 = h_1^r P` gives
`P = Q_J`, the canonically phased function of an actual connected diagram. -/
theorem canonical_of_cellCut {P : Lambda} {R : ℕ+} {c r : ℕ}
    (h : CellCutConclusion ((X 1 : Lambda) ^ r * P) R c r) : CanonicalRealization P := by
  obtain ⟨n, J, hQ, -, -, -⟩ := h
  have hX0 : ((X 1 : Lambda) ^ r) ≠ 0 := pow_ne_zero _ (X_ne_zero _)
  have hPJ : P = (-1) ^ n * J.schur := mul_left_cancel₀ hX0 hQ
  refine ⟨J.cells, J.isConnectedSkew_cells, ?_⟩
  rw [cellSchur_cells, hPJ]
  rcases neg_one_pow_eq_or Lambda n with h1 | h1
  · left; rw [h1, one_mul]
  · right; rw [h1, neg_one_mul]

end SkewRibbonPeriod
