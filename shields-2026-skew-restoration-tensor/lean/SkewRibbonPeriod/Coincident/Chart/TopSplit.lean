-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/Chart/TopSplit.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Chart/TopSplit.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/Chart/TopSplit.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Coincident.Chart.TopDegree
import SkewRibbonPeriod.Coincident.Chart.SplitGeneral

/-!
# The marked floor of the top component, from band cardinalities

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, subsection "The whole marked-band determinant"; `eq:marked-floor`).

For beta lists `ρ`, `κ` over one index type, the specialized `g`-graded top component of the
board determinant is `±` the marked determinant times the product of the private band
determinants as soon as the marked rows and columns are equinumerous and every private band
has as many rows as columns (`top_component_split_general`).  No pairing of rows with columns
is assumed: the sign absorbs the choice.

Sorry-free.
-/

namespace SkewRibbonPeriod

open MvPolynomial

variable {K : Type*} [Field K] [Algebra ℚ K] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem top_component_split_general {g : ℕ} (hg : 0 < g) (u L : ℕ) (lo x : ℕ → K)
    (ρ κ : ι → ℕ)
    (hbdρ : ∀ i, ¬ ρ i % g ≤ u → ρ i / g < L) (hbdκ : ∀ j, ¬ κ j % g ≤ u → κ j / g < L)
    (hmk : (Finset.univ.filter fun i => ρ i % g ≤ u).card =
      (Finset.univ.filter fun j => κ j % g ≤ u).card)
    (hpr : ∀ a < L, (Finset.univ.filter fun i => ¬ ρ i % g ≤ u ∧ ρ i / g = a).card =
      (Finset.univ.filter fun j => ¬ κ j % g ≤ u ∧ κ j / g = a).card) :
    ∃ (e : ι ≃ ι) (ε : K), (ε = 1 ∨ ε = -1) ∧
      evalHn g u lo x (weightedHomogeneousComponent (gWeight g) (topDegreeL g ρ κ)
          (beltMat ρ κ).det) =
        ε * (((Matrix.of fun i j => topE g u lo x (ρ i) (κ j)).submatrix id e).toSquareBlock
            (splitBand g u L ρ) (Fin.last L)).det *
          ∏ k : Fin L, (((Matrix.of fun i j => topE g u lo x (ρ i) (κ j)).submatrix id e).toSquareBlock
            (splitBand g u L ρ) k.castSucc).det := by
  obtain ⟨e, ε, hε, h⟩ := det_split_general g u L hg lo x ρ κ hbdρ hbdκ hmk hpr (Equiv.refl ι)
  refine ⟨e, ε, hε, ?_⟩
  rw [top_component_belt hg, ← h, ← evalHn_topMat g u lo x ρ κ]
  have := RingHom.map_det (evalHn g u lo x).toRingHom (topMat g ρ κ)
  rw [show (evalHn g u lo x) (topMat g ρ κ).det = _ from this]
  congr 1

end SkewRibbonPeriod
