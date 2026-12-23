-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/CellCut/ConsumerForm.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/CellCut/ConsumerForm.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/CellCut/ConsumerForm.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.CellCut.Saturation.Core.CellCutFinal

/-!
# The conclusion of the full-unit integral cut theorem in consumer form

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Integral cuts with a cell-only proper
interior" (`app:cell-cut`, `thm:cell-cut`), and its application to the aligned comparison.

`CellCutConclusion Q₀ R c r` says `Q₀ = h_1^r Q_J` for the signed Schur function `Q_J` of a
connected profile `J` of span `R`, with `∂_{h_R} Q_J = h_1^{c-r}`, and `r ≤ c`.  This is the form in
which the aligned comparison consumes `thm:cell-cut`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewJacobiNegative

/-- `Q₀ = h_1^r Q_J` for an actual connected `J` of span `R` with `∂_{h_R} Q_J = h_1^{c-r}`. -/
def CellCutConclusion (Q₀ : CompleteRing) (R : ℕ+) (c r : ℕ) : Prop :=
  ∃ (n : ℕ) (J : SkewGluing.Profile n),
    Q₀ = (MvPolynomial.X 1 : Lam) ^ r * ((-1) ^ n * J.schur) ∧
    MvPolynomial.pderiv R ((-1) ^ n * J.schur) = (MvPolynomial.X 1 : Lam) ^ (c - r) ∧ r ≤ c ∧
    J.xi 0 - J.zeta (Fin.last n) = (R : ℕ)

/-- **`thm:cell-cut` in consumer form**: the board-level theorem with the whole-current,
top-derivative, valuation and span hypotheses of the aligned comparison, concluding
`CellCutConclusion Q₀ (d + 1) c r`. -/
theorem cell_cut_consumer {m' : ℕ} {X Y : Fin (m' + 1) → ℤ} (hX : StrictAnti X)
    (hY : StrictAnti Y) (hr : ∀ i, Y i < X i)
    (hH : ∀ i j : Fin (m' + 1), j.val + 1 < i.val → X i < Y j)
    (hg : ∀ j k : Fin (m' + 1), k.val = j.val + 1 → X k - Y j = 0 ∨ X k - Y j = 1)
    {L d : ℕ} (hL : 2 ≤ L) (hd : 1 ≤ d)
    (hY0 : Y ⟨m', Nat.lt_succ_self m'⟩ = 0)
    (hspan : X ⟨0, Nat.succ_pos m'⟩ - Y ⟨(m' + 1) - 1, by omega⟩ = L + d + 1)
    (hlast : m' + 1 = 1 → ∀ i : Fin (m' + 1), Y i + 2 ≤ X i)
    {m : ℕ} (hm : 0 < m) {α : ℤ} {Q₀ : CompleteRing} (hQ₀ : IsInt Q₀)
    (hV : weightDer L (boardQ X Y) = (m : ℚ) • Q₀)
    (hδ : hallDer L (boardQ X Y) = (α : ℚ) • Q₀)
    (hder : MvPolynomial.pderiv (Nat.toPNat (d + 1) (by omega)) Q₀ =
      (MvPolynomial.X 1 : CompleteRing) ^ (gapOne X Y).card)
    (hconst : ∀ t : ℤ, (endF (RetVal X Y (Nat.succ_pos m')) L : ℤ) < t →
      t ≤ (endG (RetVal X Y (Nat.succ_pos m')) d : ℤ) →
      (m' + 1) - (windowRows L X Y t).card =
        (m' + 1) - (windowRows L X Y ((endF (RetVal X Y (Nat.succ_pos m')) L : ℤ) + 1)).card)
    (hvars : ∀ k : ℕ+, (d + 1) < (k : ℕ) → MvPolynomial.degreeOf k Q₀ = 0)
    (r : ℕ) (hval1 : (MvPolynomial.X 1 : Lam) ^ r ∣ Q₀)
    (hval2 : ¬ (MvPolynomial.X 1 : Lam) ^ (r + 1) ∣ Q₀) :
    CellCutConclusion Q₀ (Nat.toPNat (d + 1) (by omega)) (gapOne X Y).card r :=
  thm_cell_cut hX hY hr hH hg hL hd hY0 hspan hlast hm hQ₀ hV hδ hder hconst hvars r hval1
    hval2

end SkewRibbonPeriod
