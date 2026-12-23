/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED from SkewRestorationBash/OrdinaryNoTailsWeakRegular.lean (private `no_tail_weak_flags_cut`)
import SkewRestorationBash.Exit.StraightHeadWindows
import SkewRestorationBash.OrdinaryNoTailsWeakRegular

/-!
# The proper determinant of the mate over the period and head windows

From the grid cuts of `OrdinaryRibbonGridCuts` the proper physical square of `H` is cut at the
beginning and end of every period head, so its determinant is the product of the determinants of
the `2M + 1` head and central windows (`a27geometry:combined-det`, the block decomposition).
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField rowPos colPos rowPos_cast colPos_cast letterOf)

/-- A physical square cut of a diagram is a square cut of its whole proper row and column lists. -/
theorem properFlags_cut {D : Diagram} {N a : ℕ} (hT : (cellProfile D).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (h : HasPhysicalSquareCutBefore D a) :
    HasSquareCutBefore (fun i => (wholeProperRows (cellProfile D).2 hT i).val)
      (fun i => (wholeProperCols (cellProfile D).2 hT i).val) a := by
  let P := (cellProfile D).2
  let E := profileBetaDiagram P
  intro i
  have hr := rowPos_cast E i
  have hc := colPos_cast E i
  change (rowPos E i : ℤ) = wholeProperRowFlags P i - P.zeta (Fin.last _) at hr
  change (colPos E i : ℤ) = wholeProperColFlags P i - P.zeta (Fin.last _) at hc
  rw [P.zeta_last, sub_zero] at hr hc
  have hR : (wholeProperRows P hT i).val = rowPos E i :=
    Int.ofNat_inj.mp ((whole_proper_row_int P hT i).trans hr.symm)
  have hC : (wholeProperCols P hT i).val = colPos E i :=
    Int.ofNat_inj.mp ((whole_proper_col_int P hT i).trans hc.symm)
  change (wholeProperRows P hT i).val < a ↔ (wholeProperCols P hT i).val < a
  rw [hR, hC]
  exact h i

/-- The cut positions at the start and end of every head: `0, w+1, p, p+w+1, …`. -/
def headCutSeq (p w : ℕ) (t : ℕ) : ℕ := (t / 2) * p + (t % 2) * (w + 1)

theorem headCutSeq_even (p w k : ℕ) : headCutSeq p w (2 * k) = k * p := by
  unfold headCutSeq
  have h1 : 2 * k / 2 = k := by omega
  have h2 : 2 * k % 2 = 0 := by omega
  rw [h1, h2]; ring

theorem headCutSeq_odd (p w k : ℕ) : headCutSeq p w (2 * k + 1) = k * p + w + 1 := by
  unfold headCutSeq
  have h1 : (2 * k + 1) / 2 = k := by omega
  have h2 : (2 * k + 1) % 2 = 1 := by omega
  rw [h1, h2]; ring

theorem headCutSeq_monotone (p w : ℕ) (hw : w < p) : Monotone (headCutSeq p w) := by
  apply monotone_nat_of_le_succ
  intro t
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' t
  · rw [headCutSeq_even, show 2 * k + 1 = 2 * k + 1 from rfl, headCutSeq_odd]
    omega
  · rw [headCutSeq_odd, show 2 * k + 1 + 1 = 2 * (k + 1) by ring, headCutSeq_even]
    have : (k + 1) * p = k * p + p := by ring
    omega

/-- Every head boundary of the grid is a square cut of the whole proper row and column lists. -/
theorem properFlags_headCut {H : Diagram} {n M p w₀ : ℕ}
    (hT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (hN : n + 1 = M * p + w₀) (hw : w₀ < p)
    (cH : OrdinaryRibbonGridCuts H M p w₀) (t : ℕ) (i : Fin (cellProfile H).1) :
    (wholeProperRows (cellProfile H).2 hT i).val < headCutSeq p w₀ t ↔
      (wholeProperCols (cellProfile H).2 hT i).val < headCutSeq p w₀ t := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' t
  · rw [headCutSeq_even]
    by_cases hk0 : k = 0
    · subst hk0
      simp
    · by_cases hkM : k ≤ M
      · exact properFlags_cut hT (cH.1 k (by omega) hkM) i
      · have h1 := (wholeProperRows (cellProfile H).2 hT i).isLt
        have h2 := (wholeProperCols (cellProfile H).2 hT i).isLt
        have h3 : (M + 1) * p ≤ k * p := Nat.mul_le_mul_right p (by omega)
        have h4 : (M + 1) * p = M * p + p := by ring
        constructor <;> intro _ <;> omega
  · rw [headCutSeq_odd]
    by_cases hkM : k < M
    · simpa [Nat.add_assoc] using properFlags_cut hT (cH.2 k hkM) i
    · have h1 := (wholeProperRows (cellProfile H).2 hT i).isLt
      have h2 := (wholeProperCols (cellProfile H).2 hT i).isLt
      have : M * p ≤ k * p := Nat.mul_le_mul_right p (by omega)
      constructor <;> intro _ <;> omega

/-- The proper physical square of the mate is the product of the determinants of its `2M + 1`
head and central windows. -/
theorem det_proper_windows_of_gridCuts {H : Diagram} {n M p w₀ : ℕ}
    (hT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (hN : n + 1 = M * p + w₀) (hw : w₀ < p)
    (cH : OrdinaryRibbonGridCuts H M p w₀) :
    ((physicalRawMatrix (n + 1)).submatrix (wholeProperRows (cellProfile H).2 hT)
        (wholeProperCols (cellProfile H).2 hT)).det =
      ∏ t ∈ Finset.range (2 * M + 1),
        blockDet (Matrix.of fun i j : Fin (cellProfile H).1 =>
          letterOf physicalLetters
            (((wholeProperRows (cellProfile H).2 hT i).val : ℤ) -
              ((wholeProperCols (cellProfile H).2 hT j).val : ℤ)))
        (fun i => headCutSeq p w₀ t ≤ (wholeProperRows (cellProfile H).2 hT i).val ∧
          (wholeProperRows (cellProfile H).2 hT i).val < headCutSeq p w₀ (t + 1)) := by
  refine det_physical_square_windows _ _ (headCutSeq p w₀) (headCutSeq_monotone p w₀ hw)
    ?_ (2 * M + 1) ?_ ?_
  · exact fun t i => properFlags_headCut hT hN hw cH t i
  · simp [headCutSeq]
  · intro i
    have h1 := (wholeProperRows (cellProfile H).2 hT i).isLt
    rw [headCutSeq_odd]
    omega

end SkewRestorationBash

