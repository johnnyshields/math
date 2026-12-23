/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewCoframeRigidity.Periods.Erasure
import SkewCoframeRigidity.Periods.CutWindow
import SkewCoframeRigidity.Periods.GcdDescent
import SkewCoframeRigidity.Periods.ResidueErasure
import SkewCoframeRigidity.Exchange.Witness

/-!
# Witnesses for the periodic refinements

Formalizes `shields-2026-skew-coframe-rigidity.tex`, «Periodic refinements of coframe exchange»
(`sec:periodic-exchange`): the hypotheses of `thm:periodic-gcd`, `sc:first-rejecting-row`,
`sc:componentwise-erasure` and `sc:coequal-cut-window` are satisfiable.

The equal hooks `(2,1)` and `(2,2)/(1)` of `Exchange.hooksSetting` have span `3`, `Σ ∋ 1, 3`
(so the terminal coefficient `[β]_M` is nonzero), `g = 1` and `q = 1`.  With `d = 2 ∤ g` the first
rejecting index is `t_* = 1`.  Taking `O` to be all starts, the erasure removes the common flag
of each hook, and the erased comparison is a setting.

These declarations are non-vacuity witnesses and have no consumers.  Sorry-free.
-/

namespace SkewCoframeRigidity.Periods

open SkewCofactorIndependence SkewCoframeRigidity.Coframe SkewCoframeRigidity.Exchange

theorem hooks_sigma_nonempty : pH.sigma.Nonempty := ⟨1, hooks_one_mem_sigma⟩

/-- `g = gcd Σ = 1` for the equal hooks. -/
theorem hooks_gcd_eq_one : pH.sigma.gcd id = 1 := by
  have h1 : pH.sigma.gcd id ∣ 1 := Finset.gcd_dvd (f := id) hooks_one_mem_sigma
  exact Nat.dvd_one.1 h1

theorem hooks_not_dvd_two : ¬ 2 ∣ pH.sigma.gcd id := by
  rw [hooks_gcd_eq_one]; omega

/-- The first nonzero row polynomial of the equal hooks (`thm:periodic-gcd`, witness). -/
theorem hooks_first_nonzero_rowPoly :
    (∀ t < pH.q, rowPoly hooksSetting.M hooksSetting.A hooksSetting.B t = 0) ∧
      rowPoly hooksSetting.M hooksSetting.A hooksSetting.B pH.q ≠ 0 :=
  let h := first_nonzero_rowPoly pH
  ⟨h.1, h.2.1 hooks_sigma_nonempty⟩

/-- The two minors of the equal hooks do not agree in the complete 2-periodic alphabet:
`2 ∤ g = 1` (`thm:periodic-gcd`, witness). -/
theorem hooks_periodic_two_ne :
    minorOf (periodicL 2 hooksSetting.M) hooksSetting.A ≠
      minorOf (periodicL 2 hooksSetting.M) hooksSetting.B := fun h =>
  hooks_not_dvd_two ((periodicMinor_eq_iff pH (by norm_num)).1 h)

/-- For `d = 2` the first rejecting row of the equal hooks has a nonzero remainder
(`sc:first-rejecting-row`, witness). -/
theorem hooks_first_rejecting_row :
    ∃ c : OrdRing hooksSetting.M, c ≠ 0 ∧
      rowPoly hooksSetting.M hooksSetting.A hooksSetting.B (tStar pH 2) %ₘ
          (Polynomial.X ^ 2 - 1 : Polynomial (OrdRing hooksSetting.M)) =
        Polynomial.C c * (Polynomial.X ^ (tStar pH 2 % 2) - 1) := by
  obtain ⟨-, -, -, -, -, -, c, hc, -, h⟩ := first_rejecting_row pH (by norm_num : 0 < 2)
    hooks_not_dvd_two
  exact ⟨c, hc, h⟩

/-- All starts form a union of components, so the erasure applies to the equal hooks with `O` the
set of all starts (`sc:componentwise-erasure`, witness). -/
theorem hooks_isGapZeroUnion :
    IsGapZeroUnion pH.sigma hooksSetting.M (Finset.range (hooksSetting.M + 1)) :=
  ⟨le_rfl, fun y y' hy hy' _ => by
    simp only [Finset.mem_range]; omega⟩

/-- The erased comparison of the equal hooks is a setting. -/
theorem hooks_erased_setting :
    ∃ (m : ℕ) (S' : Setting m), IsErasedOf hooksSetting.A (Finset.range (hooksSetting.M + 1)) S'.A ∧
      IsErasedOf hooksSetting.B (Finset.range (hooksSetting.M + 1)) S'.B :=
  exists_erased_setting pH hooks_isGapZeroUnion

/-- On the equal hooks `q = 1`, so the refinement started at `q` stops at once: `refineStep` fixes
`q = g = 1` (`rem:period-gcd-refinement`, witness). -/
theorem hooks_refine_from_q : refineStep pH pH.q = pH.sigma.gcd id := by
  rw [hooks_q, hooks_gcd_eq_one]
  exact (refineStep_eq_self_iff pH (by norm_num) (by rw [hooks_gcd_eq_one])).2
    (by rw [hooks_gcd_eq_one])

/-- Started from `d₀ = 2` the refinement rejects at `t_* = 1` and returns `gcd(2, 1) = 1 = g`:
one step, within the bound `d₀ - g = 1` (`rem:period-gcd-refinement`, witness). -/
theorem hooks_refine_from_two : refineStep pH 2 = pH.sigma.gcd id := by
  have hdg := hooks_not_dvd_two
  have hv : ¬ RemaindersVanish hooksSetting 2 := fun h =>
    hdg ((remaindersVanish_iff pH (by norm_num)).1 h)
  rw [refineStep_of_not_vanish pH hv, hooks_gcd_eq_one]
  have h1 : tStar pH 2 ≤ 1 := tStar_le pH hdg hooks_one_mem_sigma (by norm_num)
  have h2 : tStar pH 2 ∈ pH.sigma := tStar_mem pH hdg
  have h3 : 1 ≤ tStar pH 2 := by
    simp only [Point.sigma, Finset.mem_filter, Finset.mem_Icc] at h2
    exact h2.1.1
  have : tStar pH 2 = 1 := le_antisymm h1 h3
  rw [this]; rfl

/-- The one-row board with row `3` and column `0`: Schur function `h₃`. -/
def hooksCell3 : BetaDiagram 1 where
  row _ := 3
  col _ := 0
  row_strictAnti := fun i j h => by exact absurd h (by simp [Subsingleton.elim i j])
  col_strictAnti := fun i j h => by exact absurd h (by simp [Subsingleton.elim i j])
  row_nonempty _ := by norm_num

/-- The residue class of `0` modulo `1` is all starts `{0, 1, 2, 3}`. -/
theorem hooks_residueClass : residueClass hooksSetting.M 1 0 = Finset.range 4 := by
  rw [hooksSetting_M]; unfold residueClass
  ext x; simp [Nat.mod_one]

/-- Erasing the whole residue class modulo `d = 1 ∣ g` from both equal hooks leaves the board of
`h₃` (`rem:residue-erasure`, witness): each hook loses its own common flag. -/
theorem hooks_residue_erasure :
    IsErasedOf hookA (residueClass hooksSetting.M 1 0) hooksCell3 ∧
      IsErasedOf hookB (residueClass hooksSetting.M 1 0) hooksCell3 := by
  rw [hooks_residueClass]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
  · ext x
    simp only [rowFlags, colFlags, commonFlags, flagX, flagY, hookA, hookB, hooksCell3,
      Fin.exists_fin_two, Finset.mem_sdiff]
    simp
    first
    | (constructor
       · rintro rfl; exact ⟨by omega, fun y h1 h2 h3 h => by omega⟩
       · rintro ⟨h | h, hn⟩
         · omega
         · exact absurd (by push_cast; exact h) (hn 1 (by omega) (by omega) (by omega)))
    | (constructor
       · rintro rfl; exact ⟨by omega, fun y h1 h2 h3 h => by omega⟩
       · rintro ⟨h | h, hn⟩
         · exact absurd (by push_cast; exact h) (hn 1 (by omega) (by omega) (by omega))
         · omega)
    | (constructor
       · rintro rfl; exact ⟨by omega, fun y h1 h2 h3 h => by omega⟩
       · rintro ⟨h | h, hn⟩
         · omega
         · exact absurd (by push_cast; exact h) (hn 2 (by omega) (by omega) (by omega)))
    | (constructor
       · rintro rfl; exact ⟨by omega, fun y h1 h2 h3 h => by omega⟩
       · rintro ⟨h | h, hn⟩
         · exact absurd (by push_cast; exact h) (hn 2 (by omega) (by omega) (by omega))
         · omega)

/-- The erased common function `h₃` differs from the old common function `h₁ h₂ - h₃`
(`rem:residue-erasure`, witness; physical letters, `CompleteRing`). -/
theorem hooks_residue_erasure_schur_ne :
    hooksCell3.schur = MvPolynomial.X 3 ∧ hookA.schur = MvPolynomial.X 1 * MvPolynomial.X 2 -
      MvPolynomial.X 3 ∧ hooksCell3.schur ≠ hookA.schur := by
  have hC : hooksCell3.schur = MvPolynomial.X 3 := by
    simp only [BetaDiagram.schur, BetaDiagram.matrix, Matrix.det_unique, Matrix.of_apply,
      hooksCell3]
    exact complete_of_pos (by norm_num)
  have hA : hookA.schur = MvPolynomial.X 1 * MvPolynomial.X 2 - MvPolynomial.X 3 := by
    simp only [BetaDiagram.schur, BetaDiagram.matrix, Matrix.det_fin_two, Matrix.of_apply, hookA]
    simp [complete_of_pos, complete_zero]
    ring
  refine ⟨hC, hA, fun h => ?_⟩
  rw [hC, hA] at h
  have := congrArg (MvPolynomial.eval (fun _ : ℕ+ => (1 : ℚ))) h
  simp at this

/-- Each board erases its OWN common flags: `{1}` for `A`, `{2}` for `B`, and no position is common
to all four flag lists, so erasing only four-fold common positions would erase nothing and leave
`A ≠ B` (`rem:residue-erasure`, witness). -/
theorem hooks_own_common_flags :
    commonFlags hookA (Finset.range 4) = {1} ∧ commonFlags hookB (Finset.range 4) = {2} ∧
      flagX hookA ∩ flagY hookA ∩ (flagX hookB ∩ flagY hookB) = ∅ ∧ hookA ≠ hookB := by
  have hXA : flagX hookA = {3, 1} := by
    ext x; simp [flagX, hookA, Fin.exists_fin_two]; omega
  have hYA : flagY hookA = {1, 0} := by
    ext x; simp [flagY, hookA, Fin.exists_fin_two]; omega
  have hXB : flagX hookB = {3, 2} := by
    ext x; simp [flagX, hookB, Fin.exists_fin_two]; omega
  have hYB : flagY hookB = {2, 0} := by
    ext x; simp [flagY, hookB, Fin.exists_fin_two]; omega
  refine ⟨?_, ?_, ?_, hooks_ne⟩
  · ext x; simp [commonFlags, hXA, hYA]
  · ext x; simp [commonFlags, hXB, hYB]
  · ext x; simp [hXA, hYA, hXB, hYB]

end SkewCoframeRigidity.Periods
