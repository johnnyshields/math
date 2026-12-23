-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/Chart/SplitChart.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Chart/SplitChart.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/Chart/SplitChart.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Coincident.Chart.ChartBorder
import SkewRibbonPeriod.Coincident.Chart.MarkedFloor

/-!
# The marked/private split of the top-degree matrix of a chart

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, subsection "The whole marked-band determinant"; `eq:marked-floor`).

Index the rows and columns of the top-degree matrix of a periodic chart by one finite type `ι`,
the row `i` carrying the beta `ρ i` and the column `i` the beta `κ i`.  A beta is *marked* when its
residue modulo `g` is at most `u`, and *private* otherwise.  Assume the marked rows and the marked
columns are the same indices, and that a private row and its column lie in the same band
(`⌊ρ i / g⌋ = ⌊κ i / g⌋`: the private diagonal blocks are square), with all private bands
below `L`.  Then the matrix `(topE (ρ i) (κ j))` has a zero marked-to-private block, because
a marked row has a residue below that of every private column, and is band triangular on the
private indices, because a row in an earlier band lies below every column of a later band.
`det_split_topE` is `eq:marked-floor` as an identity of determinants: the marked block times the
product over the private bands of the actual diagonal blocks.

Sorry-free.
-/

namespace SkewRibbonPeriod

open Matrix

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The band of an index: the top band `L` for a marked index, and `L - 1 - ⌊ρ i / g⌋` for a
private one. -/
def splitBand (g u L : ℕ) (ρ : ι → ℕ) (i : ι) : Fin (L + 1) :=
  if ρ i % g ≤ u then Fin.last L else ⟨L - 1 - ρ i / g, Nat.lt_succ_of_le ((Nat.sub_le _ _).trans (Nat.sub_le _ _))⟩

theorem topE_zero_of_residue (g u : ℕ) (lo x : ℕ → K) {β γ : ℕ} (h : β % g < γ % g) :
    topE g u lo x β γ = 0 := by
  simp [topE, h]

theorem topE_zero_of_band (g u : ℕ) (lo x : ℕ → K) {β γ : ℕ} (hg : 0 < g)
    (h : β / g < γ / g) : topE g u lo x β γ = 0 := by
  have h1 : β < g * (β / g + 1) := Nat.lt_mul_div_succ β hg
  have h2 : (β / g + 1) * g ≤ (γ / g) * g := Nat.mul_le_mul_right g h
  have h3 : (γ / g) * g ≤ γ := Nat.div_mul_le_self γ g
  have : β < γ := by nlinarith
  simp [topE, this]

/-- `eq:marked-floor` as a determinant identity on a chart's top-degree matrix. -/
theorem det_split_topE (g u L : ℕ) (hg : 0 < g) (lo x : ℕ → K) (ρ κ : ι → ℕ)
    (hmark : ∀ i, (κ i % g ≤ u ↔ ρ i % g ≤ u))
    (hsq : ∀ i, ¬ ρ i % g ≤ u → ρ i / g = κ i / g)
    (hbd : ∀ i, ¬ ρ i % g ≤ u → ρ i / g < L) :
    (Matrix.of fun i j => topE g u lo x (ρ i) (κ j)).det =
      ((Matrix.of fun i j => topE g u lo x (ρ i) (κ j)).toSquareBlock (splitBand g u L ρ)
          (Fin.last L)).det *
        ∏ k : Fin L, ((Matrix.of fun i j => topE g u lo x (ρ i) (κ j)).toSquareBlock
          (splitBand g u L ρ) k.castSucc).det := by
  refine det_marked_floor _ (splitBand g u L ρ) fun i j hlt => ?_
  simp only [of_apply]
  by_cases hi : ρ i % g ≤ u
  · have hj : ¬ ρ j % g ≤ u := by
      intro hj
      have : splitBand g u L ρ j = Fin.last L := by simp [splitBand, hj]
      rw [this] at hlt
      exact absurd hlt (not_lt.mpr (Fin.le_last _))
    have hk : ¬ κ j % g ≤ u := fun h => hj ((hmark j).mp h)
    exact topE_zero_of_residue g u lo x (by omega)
  · have hj : ¬ ρ j % g ≤ u := by
      intro hj
      have : splitBand g u L ρ j = Fin.last L := by simp [splitBand, hj]
      have h2 : splitBand g u L ρ i = ⟨L - 1 - ρ i / g, Nat.lt_succ_of_le ((Nat.sub_le _ _).trans (Nat.sub_le _ _))⟩ := by simp [splitBand, hi]
      rw [this, h2, Fin.lt_def] at hlt
      change L < L - 1 - ρ i / g at hlt
      exact absurd hlt (not_lt.mpr (le_trans (Nat.sub_le _ _) (Nat.sub_le _ _)))
    have h1 : splitBand g u L ρ j = ⟨L - 1 - ρ j / g, Nat.lt_succ_of_le ((Nat.sub_le _ _).trans (Nat.sub_le _ _))⟩ := by simp [splitBand, hj]
    have h2 : splitBand g u L ρ i = ⟨L - 1 - ρ i / g, Nat.lt_succ_of_le ((Nat.sub_le _ _).trans (Nat.sub_le _ _))⟩ := by simp [splitBand, hi]
    rw [h1, h2, Fin.lt_def] at hlt
    change L - 1 - ρ j / g < L - 1 - ρ i / g at hlt
    have := hbd i hi
    have := hbd j hj
    have := hsq j hj
    exact topE_zero_of_band g u lo x hg (by omega)

end SkewRibbonPeriod
