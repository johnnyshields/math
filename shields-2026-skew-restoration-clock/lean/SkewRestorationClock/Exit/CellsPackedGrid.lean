/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Exit.CellsSeamsOccupied

/-!
# Starts of high children on the grid

A connected normalized block cannot be crossed by a cut: no square cut separates two positions
inside it.  Hence two placed blocks of period-plus-width span cannot start at positions closer
than their span, and no block starts at the last grid.
-/

namespace SkewRestorationClock

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (rowPos colPos)

/-- A connected normalized block is not crossed by a cut strictly inside its interval. -/
theorem cells_no_straddle {m : ℕ} (E : SkewCofactorIndependence.BetaDiagram (m + 1))
    (he : E.Connected) (en : SkewCoframeRigidity.IsNorm E) {c L : ℕ}
    (hL : c < L) (hLS : L ≤ c + SkewCoframeRigidity.Coframe.span E)
    (hcut : ∀ i : Fin (m + 1), c + E.row i < L ↔ c + E.col i < L) : False := by
  have hl : E.col (Fin.last m) = 0 := en
  have hrow0 : E.row 0 = (SkewCoframeRigidity.Coframe.span E : ℤ) :=
    SkewCoframeRigidity.Coframe.row_zero_eq E hl
  have hlast : (c : ℤ) + E.row (Fin.last m) < L := by
    have := (hcut (Fin.last m)).mpr (by omega)
    exact_mod_cast this
  have hnot : ∀ k : ℕ, ∀ hk : k < m + 1, ¬ ((c : ℤ) + E.row ⟨k, hk⟩ < L) := by
    intro k
    induction k with
    | zero =>
      intro hk h
      have : E.row ⟨0, hk⟩ = (SkewCoframeRigidity.Coframe.span E : ℤ) := hrow0
      omega
    | succ k ih =>
      intro hk h
      have h0 := ih (by omega)
      have hc1 : ¬ ((c : ℤ) + E.col ⟨k, by omega⟩ < L) := by
        intro hh
        exact h0 (by exact_mod_cast (hcut ⟨k, by omega⟩).mpr (by exact_mod_cast hh))
      have hconn := he.2 ⟨k, by omega⟩ hk
      simp only at hconn
      omega
  exact hnot m (by omega) hlast

/-- Two placed blocks of the mate cannot start inside one another's interval. -/
theorem cells_placed_disjoint {H : Diagram} {c₁ c₂ S₁ S₂ : ℕ}
    (h₁ : PlacedPositiveComponent (chartBeta H) c₁ (c₁ + S₁))
    (h₂ : PlacedPositiveComponent (chartBeta H) c₂ (c₂ + S₂))
    (hlt : c₁ < c₂) (hov : c₂ ≤ c₁ + S₁) : False := by
  obtain ⟨m, E, he, en, hS, -, -, e, hr, hc⟩ := h₁
  obtain ⟨m₂, E₂, -, -, -, hcut2, -, -⟩ := h₂
  have hSE : SkewCoframeRigidity.Coframe.span E = S₁ := by omega
  subst hSE
  refine cells_no_straddle E he en (c := c₁) (L := c₂) hlt hov fun i => ?_
  have h1 := hr i
  have h2 := hc i
  have k1 : rowPos (chartBeta H) (e i).val < c₂ ↔ (c₁ : ℤ) + E.row i < c₂ := by
    constructor <;> intro h <;> omega
  have k2 : colPos (chartBeta H) (e i).val < c₂ ↔ (c₁ : ℤ) + E.col i < c₂ := by
    constructor <;> intro h <;> omega
  rw [← k1, ← k2]
  exact hcut2 (e i).val

/-- The start indicator of the mate at grid `j`. -/
noncomputable def cellsStartIndicator (H : Diagram) (p S j : ℕ) : ℕ :=
  cellStart (chartBeta H) S (j * p)

/-- No high child starts at the first grid. -/
theorem cellsStart_zero (H : Diagram) (p S : ℕ) : cellsStartIndicator H p S 0 = 0 :=
  cell_start_zero_outside _ (Or.inl (by simp))

/-- No high child starts at the last grid: its window would end at the top of the mate. -/
theorem cellsStart_last {H : Diagram} (hH : IsConnectedSkew H) {p w M : ℕ}
    (hN : span H = M * p + w) (hM : 1 ≤ M) :
    cellsStartIndicator H p (p + w) (M - 1) = 0 := by
  apply cell_start_zero_outside
  right
  have hspB : SkewCoframeRigidity.Coframe.span (chartBeta H) = span H := by
    apply Int.ofNat_injective
    exact (SkewCoframeRigidity.Coframe.row_zero_eq (chartBeta H)
      (cellProfile H).2.zeta_last).symm.trans (SkewRibbonPeriod.span_eq_xi_zero hH).symm
  rw [hspB, hN]
  obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  nlinarith

/-- Starts at consecutive grids are impossible: the two windows overlap. -/
theorem cellsStart_mul_succ {H : Diagram} {p w : ℕ} (hp : 0 < p) (j : ℕ) :
    cellsStartIndicator H p (p + w) j * cellsStartIndicator H p (p + w) (j + 1) = 0 := by
  classical
  unfold cellsStartIndicator cellStart
  by_cases h1 : PlacedPositiveComponent (chartBeta H) (j * p) (j * p + (p + w))
  · by_cases h2 : PlacedPositiveComponent (chartBeta H) ((j + 1) * p) ((j + 1) * p + (p + w))
    · exfalso
      exact cells_placed_disjoint h1 h2 (by nlinarith) (by nlinarith)
    · simp [h2]
  · simp [h1]

end SkewRestorationClock
