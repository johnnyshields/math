/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultiplePivotTerm
import SkewRestorationBash.Exit.MultipleSpectatorPivot

/-!
# The paired edge equation from family spectators, with no pivot hypothesis

`residue_pair_edge_of_pivot` carries the pivot value `π` of each spectator column as data with the
hypothesis that the differentiating derivation fixes it.  Here the spectator is a derivation of the
residue field fixing the row-probe generator of the pivot, with the unit value on its driver below
the pivot, and the differentiating derivation is a chart derivative of index at least the period:
`spectator_pivot_killed` supplies the fixing, so the statement has no such hypothesis.
-/

open scoped Matrix

namespace SkewRestorationBash

open Shields SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate SkewGluing
  SkewRibbonPeriod

section Family

variable {X : CornerGluing.Diagram} {hX : CornerGluing.IsConnectedSkew X}
  (c : SelectedCoordinate X hX)

set_option maxHeartbeats 1600000 in
/-- **The paired edge equation of a run, from the packed identity on family spectator columns.** -/
theorem residue_pair_edge_of_family {ω : MarkedInner} (hω : ω.IsLegal) (hp2 : 2 ≤ ω.period)
    (hhigh : ω.period ≤ (c.top : ℤ)) {M : ℕ} (hM : 2 ≤ M) (jj : ℕ+)
    (hjj : ω.period ≤ (jj : ℤ)) {N a m ell : ℕ} {ha : a + m ≤ N} {hb : a + ell + m ≤ N}
    (D₁ D₂ E₁ E₂ : ReadingData ℤ (OtherField c.top)
      (residueIntDeriv c.top (residueChartDeriv c.top jj)) (residuePhysicalLetters c) N a m ell ha hb)
    (hs0 : ∀ r < ell, residueChartDeriv c.top jj (residuePhysicalLetters c r) = 0)
    (hml : m + 1 ≤ ell) (ha1 : 1 ≤ a) (hell : ell = ω.period.toNat)
    (hAM : ((a + ell - 1 : ℕ) : ℤ) = (M : ℤ) * ω.period + ω.width)
    (hD₁ : HasPhysicalInverseCut D₁.Q (a + m)) (hD₂ : HasPhysicalInverseCut D₂.Q (a + m))
    (hE₁ : HasPhysicalInverseCut E₁.Q (a + m)) (hE₂ : HasPhysicalInverseCut E₂.Q (a + m))
    (hD₁' : HasPhysicalInverseCut D₁.Q (a + m + ell))
    (hD₂' : HasPhysicalInverseCut D₂.Q (a + m + ell))
    (hE₁' : HasPhysicalInverseCut E₁.Q (a + m + ell))
    (hE₂' : HasPhysicalInverseCut E₂.Q (a + m + ell))
    (hcol : ∀ j : Fin m, ∃ (δu : Derivation ℚ (OtherField c.top) (OtherField c.top))
      (v : Fin N → OtherField c.top),
      δu (c.residueMap ((toCornerMark ω).modifiedGenerator (toCornerMark_isLegal hω)
        ⟨M, by omega⟩)) = 0 ∧
      (∀ k : ℕ+, (k : ℕ) < a + ell - 1 →
        δu (c.residueMap (MvPolynomial.X k)) = if (k : ℕ) = a + j.val then 1 else 0) ∧
      (∀ k : Fin N, k.val < a + m + ell → v k =
        if k = strideWindow ha j then 1 else
          if k.val = a + ell - 1 then
            δu (c.residueMap (MvPolynomial.X ⟨a + ell - 1, by omega⟩)) else 0) ∧
      (D₁.Q + D₂.Q) *ᵥ v = (E₁.Q + E₂.Q) *ᵥ v) :
    pathEdge (toeplitzLower (fun r => residueIntDeriv c.top (residueChartDeriv c.top jj)
        (residuePhysicalLetters c (ell + r))) m) D₁.conn
        (D₁.Q.submatrix (strideWindow ha) (strideWindow ha))
        (D₁.Q.submatrix (strideWindow hb) (strideWindow hb)) +
      pathEdge (toeplitzLower (fun r => residueIntDeriv c.top (residueChartDeriv c.top jj)
        (residuePhysicalLetters c (ell + r))) m) D₂.conn
        (D₂.Q.submatrix (strideWindow ha) (strideWindow ha))
        (D₂.Q.submatrix (strideWindow hb) (strideWindow hb)) =
    pathEdge (toeplitzLower (fun r => residueIntDeriv c.top (residueChartDeriv c.top jj)
        (residuePhysicalLetters c (ell + r))) m) E₁.conn
        (E₁.Q.submatrix (strideWindow ha) (strideWindow ha))
        (E₁.Q.submatrix (strideWindow hb) (strideWindow hb)) +
      pathEdge (toeplitzLower (fun r => residueIntDeriv c.top (residueChartDeriv c.top jj)
        (residuePhysicalLetters c (ell + r))) m) E₂.conn
        (E₂.Q.submatrix (strideWindow ha) (strideWindow ha))
        (E₂.Q.submatrix (strideWindow hb) (strideWindow hb)) := by
  have hmell : m + 1 ≤ ell := hml
  refine residue_pair_edge_of_pivot D₁ D₂ E₁ E₂ (fun r hr => hs0 r hr) hml hD₁ hD₂ hE₁ hE₂ hD₁'
    hD₂' hE₁' hE₂' ?_
  intro j
  obtain ⟨δu, v, hfix, hvals, hv, hP⟩ := hcol j
  refine ⟨δu (c.residueMap (MvPolynomial.X ⟨a + ell - 1, by omega⟩)), v, ?_, hv, hP⟩
  have hjm := j.isLt
  have hpz : ((ω.period.toNat : ℕ) : ℤ) = ω.period := Int.toNat_of_nonneg hω.period_pos.le
  exact spectator_pivot_killed c hω hp2 hhigh hM ⟨a + ell - 1, by omega⟩ ⟨a + j.val, by omega⟩
    (by simpa using hAM) (by
      have : ((a + ell - 1 : ℕ) : ℤ) = a + ω.period - 1 := by
        rw [← hpz, ← hell]; omega
      change ((a + ell - 1 : ℕ) : ℤ) - ω.period < ((a + j.val : ℕ) : ℤ)
      rw [this]; push_cast; omega) (by
      change a + j.val < a + ell - 1
      omega) δu hfix (by
      intro k hk
      rw [hvals k hk]
      have : (k = (⟨a + j.val, by omega⟩ : ℕ+)) ↔ (k : ℕ) = a + j.val :=
        ⟨fun h => by rw [h]; rfl, fun h => PNat.eq h⟩
      simp only [this]) jj hjj

end Family

section Node

variable {K : Type*} [CommRing K]

/-- **The paired node block from family spectator columns.**  A spectator column `v` with driver at
the `j`-th position of a window `[a, a + m)`, equal to the unit there, `π` at the pivot column
`a + ell - 1` (not below the window's end cut) and zero elsewhere below `a + m + ell`, is a unit
column below the window's end `a + m`; the packed identity on it gives the equality of the paired
sums on the window, in every row below the cut. -/
theorem pair_node_block_of_family {N a m ell : ℕ} (S S' : Matrix (Fin N) (Fin N) K)
    (ha : a + m ≤ N) (hml : m + 1 ≤ ell) (π : Fin m → K)
    (hS : HasPhysicalInverseCut S (a + m)) (hS' : HasPhysicalInverseCut S' (a + m))
    (hcol : ∀ j : Fin m, ∃ v : Fin N → K, S *ᵥ v = S' *ᵥ v ∧
      ∀ k : Fin N, k.val < a + m + ell → v k =
        if k = strideWindow ha j then 1 else if k.val = a + ell - 1 then π j else 0) :
    ∀ (i : Fin N) (j : Fin m), i.val < a + m →
      S i (strideWindow ha j) = S' i (strideWindow ha j) := by
  refine pair_window_block S S' ha hS hS' fun j => ?_
  obtain ⟨v, hv, hvk⟩ := hcol j
  refine ⟨v, hv, fun k hk => ?_⟩
  rw [hvk k (by omega)]
  by_cases h : k = strideWindow ha j
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, if_neg (by omega)]

end Node

end SkewRestorationBash
