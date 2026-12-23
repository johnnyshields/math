-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/CellCut/Factorization.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/CellCut/Factorization.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/CellCut/Factorization.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.CellCut.TopComponent

/-!
# Factorization of a strip remainder

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Integral cuts with a cell-only proper
interior" (`app:cell-cut`, `thm:cell-cut`), the final paragraph of "Two actual strips and the
connected predecessor".

A board determinant of strictly decreasing beta lists with `ζ_i ≤ ξ_i` and span `R ≥ 2`, whose
`h_R`-derivative is `ε h_1^c` and whose exact `h_1`-valuation is `r`, equals `h_1^r` times the
Schur function of one connected profile `J` of span `R` with `∂_{h_R} s_J = ε h_1^{c-r}`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewJacobiNegative SkewGluing MvPolynomial

/-- **Strip remainder factorization.**  The board has strictly decreasing beta lists with
`ζ_i ≤ ξ_i`; no variable beyond `h_R` occurs in its determinant (`R ≥ 2`); the `h_R`-derivative is
`ε h_1^c` and the exact `h_1`-valuation is `r`. -/
theorem boardDet_factorization {m : ℕ} (ξ ζ : Fin (m + 1) → ℤ) (hξ : StrictAnti ξ)
    (hζ : StrictAnti ζ) (hnn : ∀ i, ζ i ≤ ξ i) (R : ℕ+) (hR2 : 2 ≤ (R : ℕ))
    (hvars : ∀ k : ℕ+, (R : ℕ) < (k : ℕ) → degreeOf k (boardDet ξ ζ) = 0)
    (c r : ℕ) (ε : ℚ) (hε : ε ≠ 0)
    (hder : pderiv R (boardDet ξ ζ) = C ε * X 1 ^ c)
    (hval1 : (X 1 : Lam) ^ r ∣ boardDet ξ ζ)
    (hval2 : ¬ (X 1 : Lam) ^ (r + 1) ∣ boardDet ξ ζ) :
    ∃ (n : ℕ) (J : Profile n), boardDet ξ ζ = X 1 ^ r * J.schur ∧
      pderiv R J.schur = C ε * X 1 ^ (c - r) ∧ r ≤ c ∧
      J.xi 0 - J.zeta (Fin.last n) = (R : ℕ) := by
  have hB : ∀ i j, ξ i - ζ j ≤ ξ 0 - ζ (Fin.last m) := by
    intro i j
    have h1 : ξ i ≤ ξ 0 := hξ.antitone (Fin.zero_le i)
    have h2 : ζ (Fin.last m) ≤ ζ j := hζ.antitone (Fin.le_last j)
    omega
  obtain ⟨l, hl, -⟩ := boardDet_components _ (m + 1) ξ ζ hξ hζ hnn hB
  rw [hl] at hvars hder hval1 hval2 ⊢
  exact top_component_of_vars R hR2 c r ε hε l hvars hder hval1 hval2

end SkewRibbonPeriod
