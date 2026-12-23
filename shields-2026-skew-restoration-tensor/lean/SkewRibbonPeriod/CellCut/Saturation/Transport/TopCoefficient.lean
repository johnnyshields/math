-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/CellCut/Saturation/Transport/TopCoefficient.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/CellCut/Saturation/Transport/TopCoefficient.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/CellCut/Saturation/Transport/TopCoefficient.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.CellCut.Saturation.Transport.Gate
import SkewRibbonPeriod.CellCut.Saturation.Contraction.Contract

/-!
# The top coefficient of the minimum layer of `Q_0`

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Integral cuts with a cell-only proper
interior" (`app:cell-cut`, `thm:cell-cut`), `eq:cell-top-gates` and `eq:vertex-count`.

If `∂_{h_R} Q_0 = h_1^c` then `∂_{H_{R-1}} ψ_{c+1} Q_0 = 1`, so the coefficient of `H_{R-1}` in
`ψ_{c+1} Q_0` is one.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewJacobiNegative MvPolynomial

theorem coeff_pderiv_zero (i : ℕ+) (f : CompleteRing) :
    (pderiv i f).coeff 0 = f.coeff (Finsupp.single i 1) := by
  conv_lhs => rw [f.as_sum]
  rw [map_sum, MvPolynomial.coeff_sum]
  simp only [pderiv_monomial, MvPolynomial.coeff_monomial]
  by_cases hmem : Finsupp.single i 1 ∈ f.support
  · rw [Finset.sum_eq_single (Finsupp.single i 1)]
    · simp
    · intro t _ ht
      split_ifs with h1
      · have h2 := DFunLike.congr_fun h1 i
        simp [Finsupp.tsub_apply] at h2
        have : t i = 0 ∨ t i = 1 := by omega
        rcases this with h | h
        · simp [h]
        · exfalso; apply ht
          ext j
          have h3 := DFunLike.congr_fun h1 j
          by_cases hj : i = j
          · subst hj; simp [h]
          · simp [Finsupp.tsub_apply, hj] at h3 ⊢
            exact h3
      · rfl
    · intro h; exact absurd hmem h
  · have h0 : f.coeff (Finsupp.single i 1) = 0 := by
      by_contra h; exact hmem (MvPolynomial.mem_support_iff.mpr h)
    rw [h0]
    apply Finset.sum_eq_zero
    intro t ht
    split_ifs with h1
    · have h2 := DFunLike.congr_fun h1 i
      simp [Finsupp.tsub_apply] at h2
      have : t i = 0 ∨ t i = 1 := by omega
      rcases this with h | h
      · simp [h]
      · exfalso
        apply hmem
        convert ht using 1
        ext j
        have h3 := DFunLike.congr_fun h1 j
        by_cases hj : i = j
        · subst hj; simp [h]
        · simp [Finsupp.tsub_apply, hj] at h3 ⊢
          exact h3.symm
    · rfl

/-- `∂_{H_{R-1}} ψ_{c+1} Q_0 = 1` when `∂_{h_R} Q_0 = h_1^c`. -/
theorem pderiv_psi_top {R : ℕ} (hR : 2 ≤ R) (c : ℕ) (Q₀ : CompleteRing)
    (hder : pderiv (Nat.toPNat R (by omega)) Q₀ = (X 1 : CompleteRing) ^ c) :
    pderiv (Nat.toPNat (R - 1) (by omega)) (psi (c + 1) Q₀) = 1 := by
  have h1 : MvPolynomial.pderiv (Nat.toPNat (R - 1) (by omega)) ((contr Q₀).coeff (c + 1)) =
      (contr (MvPolynomial.pderiv (Nat.toPNat R (by omega)) Q₀)).coeff c := by
    rw [← liftDer_coeff, liftDer_pderiv_contr hR, Polynomial.coeff_X_mul]
  unfold psi
  rw [h1, hder, map_pow, contr_X]
  simp [complete_zero]

end SkewRibbonPeriod
