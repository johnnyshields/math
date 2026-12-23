/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED from SkewRestorationBash/CentralOriginalR2Data.lean (private `actual_vacant_grid_cut`)
import SkewRestorationBash.Exit.StraightHeadCutSet
import SkewRestorationBash.Exit.CellsPackedGrid
import SkewRestorationBash.PureCellGridCuts

/-!
# The proper determinant over the grid windows with high cells

An occupied slot `j` (a placed positive component on `[jp, jp + p + w]`) has genuine cuts at both
ends and none inside; an unoccupied slot has cuts at `jp + w + 1` and `(j + 1) p`.  Skipping the
inner boundaries of occupied slots, the proper determinant is still a product of window
determinants.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField letterOf)

theorem actual_vacant_grid_cut' {D : Diagram} {c S l : ℕ}
    (h : GridBoundaryReturn D c S l) (hv : ¬ PlacedPositiveComponent (chartBeta D) c (c + S)) :
    HasPhysicalSquareCutBefore D (c + l) := by
  classical
  change (if decide (PlacedPositiveComponent (chartBeta D) c (c + S)) then
    CellSlotPrivateCut (chartBeta D) c S l else HasPhysicalSquareCutBefore D (c + l)) at h
  simpa [hv] using h

/-- The next surviving grid boundary: an occupied slot skips its two inner boundaries. -/
def slotNext (occ : ℕ → Prop) [DecidablePred occ] (s : ℕ) : ℕ :=
  if s % 2 = 0 ∧ occ (s / 2) then s + 3 else s + 1

def slotIdx (occ : ℕ → Prop) [DecidablePred occ] : ℕ → ℕ
  | 0 => 0
  | u + 1 => slotNext occ (slotIdx occ u)

theorem slotNext_gt (occ : ℕ → Prop) [DecidablePred occ] (s : ℕ) : s < slotNext occ s := by
  unfold slotNext; split_ifs <;> omega

theorem slotIdx_ge (occ : ℕ → Prop) [DecidablePred occ] (u : ℕ) : u ≤ slotIdx occ u := by
  induction u with
  | zero => simp [slotIdx]
  | succ u ih => have := slotNext_gt occ (slotIdx occ u); simp only [slotIdx]; omega

theorem slotIdx_monotone (occ : ℕ → Prop) [DecidablePred occ] : Monotone (slotIdx occ) :=
  monotone_nat_of_le_succ fun u => (slotNext_gt occ (slotIdx occ u)).le

/-- The proper determinant of `H`, over the windows between surviving grid boundaries. -/
theorem det_proper_windows_slots {H : Diagram} {n M p w₀ : ℕ}
    (hT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (hN : n + 1 = M * p + w₀) (hw : w₀ < p)
    (hG : ∀ j, j < M → GridBoundaryReturn H (j * p) (p + w₀) (w₀ + 1) ∧
      GridBoundaryReturn H (j * p) (p + w₀) p) :
    open scoped Classical in
    ((physicalRawMatrix (n + 1)).submatrix (wholeProperRows (cellProfile H).2 hT)
        (wholeProperCols (cellProfile H).2 hT)).det =
      ∏ u ∈ Finset.range (2 * M + 1),
        properWindowDet (cellProfile H).2 hT
          (headCutSeq p w₀ (slotIdx (fun j => PlacedPositiveComponent (chartBeta H) (j * p)
            (j * p + (p + w₀))) u))
          (headCutSeq p w₀ (slotIdx (fun j => PlacedPositiveComponent (chartBeta H) (j * p)
            (j * p + (p + w₀))) (u + 1))) := by
  classical
  set occ : ℕ → Prop := fun j => PlacedPositiveComponent (chartBeta H) (j * p) (j * p + (p + w₀))
    with hocc
  have hp0 : 0 < p := by omega
  have hrow := fun i => (wholeProperRows (cellProfile H).2 hT i).isLt
  have hcol := fun i => (wholeProperCols (cellProfile H).2 hT i).isLt
  -- trivial cut beyond the span
  have hbeyond : ∀ L, n + 1 ≤ L → ∀ i,
      (wholeProperRows (cellProfile H).2 hT i).val < L ↔
        (wholeProperCols (cellProfile H).2 hT i).val < L := by
    intro L hL i
    have := hrow i
    have := hcol i
    constructor <;> intro _ <;> omega
  have hdisj : ∀ j, occ j → ¬ occ (j + 1) := by
    intro j h1 h2
    refine cells_placed_disjoint h1 h2 ?_ ?_
    · have : (j + 1) * p = j * p + p := by ring
      omega
    · have : (j + 1) * p = j * p + p := by ring
      omega
  -- the invariant on reachable indices
  have inv : ∀ u, (∀ i, (wholeProperRows (cellProfile H).2 hT i).val <
        headCutSeq p w₀ (slotIdx occ u) ↔
      (wholeProperCols (cellProfile H).2 hT i).val < headCutSeq p w₀ (slotIdx occ u)) ∧
      (slotIdx occ u % 2 = 1 → ¬ occ (slotIdx occ u / 2)) := by
    intro u
    induction u with
    | zero =>
      refine ⟨fun i => ?_, by simp [slotIdx]⟩
      simp [slotIdx, headCutSeq]
    | succ u ih =>
      obtain ⟨ihc, iho⟩ := ih
      set s := slotIdx occ u with hs
      have hsucc : slotIdx occ (u + 1) = slotNext occ s := rfl
      rw [hsucc]
      obtain ⟨j, hj | hj⟩ := Nat.even_or_odd' s
      · -- s = 2 j
        by_cases ho : occ j
        · have hn : slotNext occ s = 2 * (j + 1) + 1 := by
            unfold slotNext; rw [if_pos ⟨by omega, by rw [hj]; simpa using ho⟩]; omega
          rw [hn]
          refine ⟨fun i => ?_, fun _ => ?_⟩
          · rw [headCutSeq_odd]
            by_cases hjM : j < M
            · obtain ⟨m, E, he, en, hS, -, hcut, -⟩ := ho
              have h2 : (j + 1) * p + w₀ + 1 = j * p + (p + w₀) + 1 := by ring
              rw [h2]
              exact properFlags_cut hT (a := j * p + (p + w₀) + 1) hcut i
            · exact hbeyond _ (by
                have : M * p ≤ (j + 1) * p := Nat.mul_le_mul_right p (by omega)
                have : (j + 1) * p = j * p + p := by ring
                nlinarith) i
          · have : (2 * (j + 1) + 1) / 2 = j + 1 := by omega
            rw [this]; exact hdisj j ho
        · have hn : slotNext occ s = 2 * j + 1 := by
            unfold slotNext; rw [if_neg (by rintro ⟨-, h⟩; rw [hj] at h; apply ho; simpa using h)]; omega
          rw [hn]
          refine ⟨fun i => ?_, fun _ => ?_⟩
          · rw [headCutSeq_odd]
            by_cases hjM : j < M
            · exact properFlags_cut hT (by
                have := actual_vacant_grid_cut' (hG j hjM).1 ho
                simpa [Nat.add_assoc] using this) i
            · exact hbeyond _ (by
                have : M * p ≤ j * p := Nat.mul_le_mul_right p (by omega)
                omega) i
          · have : (2 * j + 1) / 2 = j := by omega
            rw [this]; exact ho
      · -- s = 2 j + 1
        have hnot : ¬ occ j := by
          have := iho (by omega)
          have h2 : s / 2 = j := by omega
          rwa [h2] at this
        have hn : slotNext occ s = 2 * (j + 1) := by
          unfold slotNext; rw [if_neg (by omega)]; omega
        rw [hn]
        refine ⟨fun i => ?_, fun h => by omega⟩
        rw [headCutSeq_even]
        by_cases hjM : j < M
        · exact properFlags_cut hT (by
            have := actual_vacant_grid_cut' (hG j hjM).2 hnot
            simpa [Nat.add_mul] using this) i
        · exact hbeyond _ (by
            have : M * p ≤ j * p := Nat.mul_le_mul_right p (by omega)
            have : (j + 1) * p = j * p + p := by ring
            omega) i
  refine det_physical_square_windows _ _ (fun u => headCutSeq p w₀ (slotIdx occ u)) ?_
    (fun u i => (inv u).1 i) (2 * M + 1) (by simp [slotIdx, headCutSeq]) ?_
  · intro u v huv
    exact headCutSeq_monotone p w₀ hw (slotIdx_monotone occ huv)
  · intro i
    have h1 : 2 * M + 1 ≤ slotIdx occ (2 * M + 1) := slotIdx_ge occ _
    have h2 := headCutSeq_monotone p w₀ hw h1
    rw [headCutSeq_odd] at h2
    have := hrow i
    omega

end SkewRestorationBash
