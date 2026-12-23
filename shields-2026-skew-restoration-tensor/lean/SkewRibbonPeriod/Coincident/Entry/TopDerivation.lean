-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/Entry/TopDerivation.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Entry/TopDerivation.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/Entry/TopDerivation.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Coincident.Chart.TopDegree
import SkewRibbonPeriod.Response.ShiftedGradient
import SkewRibbonPeriod.Response.ClockCommutators
import SkewRibbonPeriod.CellCut.DetDerivation
import SkewRibbonPeriod.Coincident.Entry.Grading

/-!
# Derivations of the top component

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:coincident-reader`): the action of the clock `𝔇_{Bg}(λ)` and of the Hall
operator on the `g`-graded top component `Top_g s_S`, which is the determinant of the matrix
`topMat g ρ κ` with the residue-inversion entries zeroed.

A derivation of the top determinant is the sum over the nonzero entries of the derivative of the
entry times its cofactor (`derivation_topMat`).  For the clock `𝔇_{Bg}(λ) = V_{Bg} - λ δ_{Bg}`
the derivative of the entry `h_{ρ_i - κ_j}` is `(ρ_i - κ_j - Bg - λ) h_{ρ_i - κ_j - Bg}`
(`clockDer_complete`), and for `δ_{Bg}` it is `h_{ρ_i - κ_j - Bg}` (`hallDer_complete_sub`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open MvPolynomial SkewJacobiNegative Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem clockDer_complete {q : ℕ} (hq : 0 < q) (lam : ℚ) (k : ℤ) :
    Response.clockDer q lam (complete k) = ((k : ℚ) - q - lam) • complete (k - q) := by
  rw [← hh_eq_complete, ← hh_eq_complete]
  exact Response.clockDer_hh hq lam k

theorem hallDer_complete_sub {q : ℕ} (hq : 0 < q) (k : ℤ) :
    Response.hallDer q (complete k) = complete (k - q) := by
  rw [← hh_eq_complete, ← hh_eq_complete]
  exact Response.hallDer_hh hq k

/-- **A derivation of the top determinant.**  The derivative of `det (topMat g ρ κ)` is the sum, over
the entries that are not residue inversions, of the derivative of `h_{ρ_i - κ_j}` times the
cofactor of the top matrix. -/
theorem derivation_topMat (D : Derivation ℚ CompleteRing CompleteRing) (g : ℕ) (ρ κ : ι → ℕ) :
    D (topMat g ρ κ).det = ∑ i, ∑ j,
      (if ρ i % g < κ j % g then 0 else D (complete ((ρ i : ℤ) - κ j))) *
        cof (topMat g ρ κ) i j := by
  rw [derivation_det]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  by_cases h : ρ i % g < κ j % g
  · simp [topMat, h]
  · simp [topMat, h]

/-- The clock on the top determinant: each surviving entry `h_{ρ_i - κ_j}` is replaced by
`(ρ_i - κ_j - Bg - λ) h_{ρ_i - κ_j - Bg}`. -/
theorem clockDer_topMat {g B : ℕ} (hgB : 0 < B * g) (lam : ℚ) (ρ κ : ι → ℕ) :
    Response.clockDer (B * g) lam (topMat g ρ κ).det = ∑ i, ∑ j,
      (if ρ i % g < κ j % g then 0 else
        (((ρ i : ℤ) - κ j : ℤ) - ((B * g : ℕ) : ℚ) - lam) •
          complete ((ρ i : ℤ) - κ j - ((B * g : ℕ) : ℤ))) * cof (topMat g ρ κ) i j := by
  rw [derivation_topMat]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  split_ifs
  · rfl
  · rw [clockDer_complete hgB]

/-- The Hall operator on the top determinant. -/
theorem hallDer_topMat {g B : ℕ} (hgB : 0 < B * g) (ρ κ : ι → ℕ) :
    Response.hallDer (B * g) (topMat g ρ κ).det = ∑ i, ∑ j,
      (if ρ i % g < κ j % g then 0 else complete ((ρ i : ℤ) - κ j - ((B * g : ℕ) : ℤ))) *
        cof (topMat g ρ κ) i j := by
  rw [derivation_topMat]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  split_ifs
  · rfl
  · rw [hallDer_complete_sub hgB]

end SkewRibbonPeriod
