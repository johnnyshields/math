/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.PackedStep
import SkewRestorationBash.Exit.GapRunStep

/-!
# The square cuts of the packed parent

A numerator board gives a residue window at a band only where the flags of its profile have a
square cut before the band and after it (`exists_gap_window`).  The flags of `packedH` have square
cuts exactly before the contents `0`–`3`, `11`, `12` and `17`–`20`.  Of the interior bands `I_j` at
`3j + 2`, `1 ≤ j ≤ 4`, the band `I₃` at `11` is the only one with both cuts.  The bands `I₂` and
`I₄` at `8` and `14` have no square cut at the start or at the end (`8`, `9`, `14` and `15` are not
cuts), and the two exterior bands have both.  A run of consecutive bands with a seed on each side of
the unknown band, `0 < node < L`, therefore has no producer of its seed windows on the parent
board; it needs a numerator whose board has the seeds' cuts.
-/

namespace SkewRestorationBash

open SkewGluing

theorem packedH_cut_iff (L : ℕ) : HasPhysicalSquareCutBefore packedH L ↔
    ∀ i : Fin 8, ((![17, 16, 14, 11, 10, 8, 5, 2] i : ℤ) < (L : ℤ) ↔
      (![17, 14, 12, 11, 8, 5, 3, 2] i : ℤ) < (L : ℤ)) := by
  unfold HasPhysicalSquareCutBefore
  rw [packedH_profile]
  change HasSquareCutBefore (SkewCoframeRigidity.Coframe.rowPos
    (SkewAreaInduction.profileBetaDiagram packedHProfile))
    (SkewCoframeRigidity.Coframe.colPos (SkewAreaInduction.profileBetaDiagram packedHProfile)) L ↔ _
  have key : ∀ i : Fin 8,
      ((SkewCoframeRigidity.Coframe.rowPos
          (SkewAreaInduction.profileBetaDiagram packedHProfile) i : ℕ) < L ↔
        (SkewCoframeRigidity.Coframe.colPos
          (SkewAreaInduction.profileBetaDiagram packedHProfile) i : ℕ) < L) ↔
      ((![17, 16, 14, 11, 10, 8, 5, 2] i : ℤ) < (L : ℤ) ↔
        (![17, 14, 12, 11, 8, 5, 3, 2] i : ℤ) < (L : ℤ)) := by
    intro i
    have h1 := SkewCoframeRigidity.Coframe.rowPos_cast
      (SkewAreaInduction.profileBetaDiagram packedHProfile) i
    have h2 := SkewCoframeRigidity.Coframe.colPos_cast
      (SkewAreaInduction.profileBetaDiagram packedHProfile) i
    have e1 : (SkewAreaInduction.profileBetaDiagram packedHProfile).row = packedHProfile.xi := rfl
    have e2 : (SkewAreaInduction.profileBetaDiagram packedHProfile).col =
        packedHProfile.zeta := rfl
    rw [e1, e2] at h1
    rw [e2] at h2
    have z : packedHProfile.zeta (Fin.last 8) = 0 := packedHProfile.zeta_last
    rw [z, sub_zero] at h1 h2
    have hx := packedH_xi i.succ
    have hz := packedH_zeta i.castSucc
    rw [hx] at h1
    rw [hz] at h2
    have hxs : (![19, 17, 16, 14, 11, 10, 8, 5, 2] i.succ : ℤ) =
        ![17, 16, 14, 11, 10, 8, 5, 2] i := by
      fin_cases i <;> rfl
    have hzs : (![17, 14, 12, 11, 8, 5, 3, 2, 0] i.castSucc : ℤ) =
        ![17, 14, 12, 11, 8, 5, 3, 2] i := by
      fin_cases i <;> rfl
    rw [hxs] at h1
    rw [hzs] at h2
    rw [← h1, ← h2]
    exact ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩
  exact forall_congr' key

theorem packedH_no_cut_8 : ¬ HasPhysicalSquareCutBefore packedH 8 := by
  rw [packedH_cut_iff]; decide

theorem packedH_no_cut_9 : ¬ HasPhysicalSquareCutBefore packedH 9 := by
  rw [packedH_cut_iff]; decide

theorem packedH_no_cut_14 : ¬ HasPhysicalSquareCutBefore packedH 14 := by
  rw [packedH_cut_iff]; decide

theorem packedH_no_cut_15 : ¬ HasPhysicalSquareCutBefore packedH 15 := by
  rw [packedH_cut_iff]; decide

/-- Among the interior bands `3j + 2`, `j = 1 … 4`, only `j = 3` has both its cuts.  The two
exterior bands, at `2` and `17`, have both cuts: they are the cap windows at the two ends. -/
theorem packedH_band_cuts (a : ℕ) (ha : a = 5 ∨ a = 8 ∨ a = 11 ∨ a = 14) :
    (HasPhysicalSquareCutBefore packedH a ∧ HasPhysicalSquareCutBefore packedH (a + 1)) ↔
      a = 11 := by
  rw [packedH_cut_iff, packedH_cut_iff]
  rcases ha with rfl | rfl | rfl | rfl <;> decide

end SkewRestorationBash
