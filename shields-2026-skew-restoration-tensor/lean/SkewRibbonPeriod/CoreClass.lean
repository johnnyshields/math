-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/CoreClass.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/CoreClass.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/CoreClass.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.OrdinaryDegree
import SkewClassInflation.CellProfiles
import SkewGluing.OlsonHarris.Plan.MarkFacts.Positivity
import SkewJacobiNegative.RestorationComponents

/-!
# Equal Schur functions have equal zero-free cores

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Marked charts, boundary words, and
Jacobi-Trudi data" (`sec:charts`, `lem:core-class`).

For connected full beta lists `D`, `E` with equal Schur functions, the zero-free cores
(`BetaDiagram.residualCore`) have equal Schur functions, and the numbers of common betas agree.
The least ordinary degree of `s_D` is the size of its core, where its component is the core
function up to the deletion sign; two skew Schur functions never cancel, which fixes the sign.

**Differs from the paper's route.**  The paper selects all unit entries in the determinant.  Here
the lowest component is read off the path expansion of the restoration of the core
(`restoration_first_coefficients`), and the sign is fixed by the positivity of skew Schur
functions at the all-ones alphabet.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewJacobiNegative

/-- The lowest ordinary component of a restoration, with a sign, and the vanishing below it. -/
theorem restoration_lowest {k : ℕ} (C : BetaDiagram (k + 1)) (hZero : C.ZeroFree)
    (Z : Finset ℤ) (hr : Disjoint C.rowSet Z) (hc : Disjoint C.colSet Z) {N : ℕ}
    (hN : N = k + 1 + Z.card) (D : BetaDiagram N)
    (er : D.rowSet = C.rowSet ∪ Z) (ec : D.colSet = C.colSet ∪ Z) :
    (∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ordinaryComponent D.schur (k + 1) = (ε : CompleteRing) * C.schur) ∧
      ∀ d, d < k + 1 → ordinaryComponent D.schur d = 0 := by
  subst hN
  refine ⟨⟨(C.deletionSign Z hr hc D er ec : ℤ), ?_, ?_⟩, fun d hd => ?_⟩
  · rcases Int.units_eq_one_or (C.deletionSign Z hr hc D er ec) with h | h <;> simp [h]
  · exact (C.restoration_first_coefficients hZero Z hr hc D er ec).1
  · exact C.restoration_coeff_below hZero Z hr hc D er ec d hd

/-- Two Schur functions of connected full beta lists never cancel. -/
theorem schur_add_ne_zero {k l : ℕ} (C : BetaDiagram (k + 1)) (C' : BetaDiagram (l + 1))
    (hC : C.Connected) (hC' : C'.Connected) : C.schur + C'.schur ≠ 0 := by
  have e : ∀ {j : ℕ} (B : BetaDiagram (j + 1)) (hB : B.Connected),
      B.schur = SkewGluing.cellSchur (SkewClassInflation.profileCells (B.toProfile hB)) := by
    intro j B hB
    rw [← B.toProfile_schur hB]
    rw [SkewClassInflation.profileCells, SkewGluing.cellSchur_cells,
      SkewClassInflation.gluingProfile_schur, Gluing.Profile.toBetaDiagram_schur]
  rw [e C hC, e C' hC']
  exact SkewGluing.Plan.MarkFacts.cellSchur_add_cellSchur_ne_zero
    (SkewClassInflation.profileCells_connected _).1 (SkewClassInflation.profileCells_connected _).1

/-- The size of the zero-free core, minus one. -/
theorem lowest_data {n : ℕ} (D : BetaDiagram (n + 1)) (hD : D.Connected) :
    (∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ordinaryComponent D.schur (D.residualOrder - 1 + 1) =
        (ε : CompleteRing) * (D.residualCore hD).schur) ∧
      ∀ d, d < D.residualOrder - 1 + 1 → ordinaryComponent D.schur d = 0 := by
  classical
  have hpos := D.residualOrder_pos hD
  have hN : n + 1 = D.residualOrder - 1 + 1 + D.commonPositions.card := by
    have := D.residualOrder_add_common
    omega
  refine restoration_lowest (D.residualCore hD) (D.residualCore_zeroFree hD) D.commonPositions ?_ ?_
    hN D ?_ ?_
  · rw [D.residualCore_rowSet hD]
    refine Finset.disjoint_left.2 fun z hz hz' => ?_
    exact (Finset.mem_sdiff.1 hz).2 (Finset.mem_inter.1 hz').2
  · rw [D.residualCore_colSet hD]
    refine Finset.disjoint_left.2 fun z hz hz' => ?_
    exact (Finset.mem_sdiff.1 hz).2 (Finset.mem_inter.1 hz').1
  · rw [D.residualCore_rowSet hD]
    ext z
    simp only [BetaDiagram.commonPositions, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  · rw [D.residualCore_colSet hD]
    ext z
    simp only [BetaDiagram.commonPositions, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto

/-- **`lem:core-class`.**  Connected full beta lists with equal Schur functions have equal row
counts, equal numbers of common betas, and zero-free cores with equal Schur functions. -/
theorem core_class {n m : ℕ} (D : BetaDiagram (n + 1)) (E : BetaDiagram (m + 1))
    (hD : D.Connected) (hE : E.Connected) (h : D.schur = E.schur) :
    n = m ∧ D.commonPositions.card = E.commonPositions.card ∧
      (D.residualCore hD).schur = (E.residualCore hE).schur := by
  have hnm : n = m :=
    (Gluing.Profile.rows_eq_of_schur_eq
      (by rw [D.toProfile_schur hD, E.toProfile_schur hE]; exact h)).1
  obtain ⟨⟨εD, hεD, hD1⟩, hD0⟩ := lowest_data D hD
  obtain ⟨⟨εE, hεE, hE1⟩, hE0⟩ := lowest_data E hE
  have hCD : (D.residualCore hD).schur ≠ 0 := (D.residualCore hD).schur_ne_zero
  have hCE : (E.residualCore hE).schur ≠ 0 := (E.residualCore hE).schur_ne_zero
  have hne : ∀ (ε : ℤ), (ε = 1 ∨ ε = -1) → ∀ {f : CompleteRing}, f ≠ 0 →
      (ε : CompleteRing) * f ≠ 0 := by
    intro ε hε f hf
    rcases hε with rfl | rfl <;> simpa using hf
  have hab : D.residualOrder - 1 + 1 = E.residualOrder - 1 + 1 := by
    by_contra hab
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · have := hE0 _ hlt
      rw [← h, hD1] at this
      exact hne εD hεD hCD this
    · have := hD0 _ hlt
      rw [h, hE1] at this
      exact hne εE hεE hCE this
  have hcomp : (εD : CompleteRing) * (D.residualCore hD).schur =
      (εE : CompleteRing) * (E.residualCore hE).schur := by
    rw [← hD1, h, hab, hE1]
  have hcard : D.commonPositions.card = E.commonPositions.card := by
    have h1 := D.residualOrder_add_common
    have h2 := E.residualOrder_add_common
    have p1 := D.residualOrder_pos hD
    have p2 := E.residualOrder_pos hE
    omega
  refine ⟨hnm, hcard, ?_⟩
  have hnc := schur_add_ne_zero (D.residualCore hD) (E.residualCore hE)
    (D.residualCore_connected hD) (E.residualCore_connected hE)
  rcases hεD with rfl | rfl <;> rcases hεE with rfl | rfl <;> push_cast at hcomp
  · linear_combination hcomp
  · exfalso; apply hnc; linear_combination hcomp
  · exfalso; apply hnc; linear_combination (-1 : CompleteRing) * hcomp
  · linear_combination (-1 : CompleteRing) * hcomp

end SkewRibbonPeriod
