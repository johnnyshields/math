/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.LiveFlagsBeta
import SkewRestorationBash.Exit.RibbonOrdinaryAsymBetaRealize

/-!
# The words of the realization of a beta board are its row and column positions

For a connected beta board `U` and `0 ≤ x ≤ span U`: `Xw (betaRealize U) x = 1` exactly when `x` is a
row position of `U` (the interior ones together with the top), and `Yw` exactly when `x` is a
column position (the interior ones together with `0`).
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod
open SkewCofactorIndependence (BetaDiagram)
open SkewCoframeRigidity.Coframe (rowSet colSet rowPos colPos rowPos_cast colPos_cast)

theorem Xpos_mem_iff {m : ℕ} (U : BetaDiagram (m + 1)) (x : ℕ) :
    (x : ℤ) ∈ Xpos U ↔ x ∈ insert (SkewCoframeRigidity.Coframe.span U) (rowSet U) := by
  have hlab : U.largestLabel = U.row 0 - U.col (Fin.last m) := rfl
  have hnn : 0 ≤ U.row 0 - U.col (Fin.last m) := by
    have := U.row_nonempty 0
    have := SkewCoframeRigidity.Coframe.col_last_le U 0
    omega
  constructor
  · intro h
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h
    induction i using Fin.cases with
    | zero =>
      refine Finset.mem_insert.mpr (Or.inl ?_)
      unfold SkewCoframeRigidity.Coframe.span
      rw [hlab]; omega
    | succ j =>
      refine Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, ?_⟩))
      have := rowPos_cast U j
      omega
  · intro h
    rcases Finset.mem_insert.mp h with h | h
    · refine Finset.mem_image.mpr ⟨0, Finset.mem_univ _, ?_⟩
      unfold SkewCoframeRigidity.Coframe.span at h
      rw [hlab] at h
      omega
    · obtain ⟨j, -, hj⟩ := Finset.mem_image.mp h
      refine Finset.mem_image.mpr ⟨j.succ, Finset.mem_univ _, ?_⟩
      have := rowPos_cast U j
      omega

theorem Ypos_mem_iff {m : ℕ} (U : BetaDiagram (m + 1)) (x : ℕ) :
    (x : ℤ) ∈ Ypos U ↔ x = 0 ∨ x ∈ colSet U := by
  constructor
  · intro h
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h
    induction i using Fin.lastCases with
    | last => left; simp at hi; omega
    | cast j =>
      right
      refine Finset.mem_image.mpr ⟨j, Finset.mem_univ _, ?_⟩
      have := colPos_cast U j
      omega
  · intro h
    rcases h with h | h
    · refine Finset.mem_image.mpr ⟨Fin.last m, Finset.mem_univ _, ?_⟩
      subst h; simp
    · obtain ⟨j, -, hj⟩ := Finset.mem_image.mp h
      refine Finset.mem_image.mpr ⟨j.castSucc, Finset.mem_univ _, ?_⟩
      have := colPos_cast U j
      omega

/-- The row word of the realization of a connected board. -/
theorem betaRealize_Xw_iff {m : ℕ} (U : BetaDiagram (m + 1)) (hU : U.Connected) {x : ℕ}
    (hx : x ≤ SkewCoframeRigidity.Coframe.span U) :
    Xw (betaRealize U hU) (x : ℤ) = 1 ↔ x ∈ insert (SkewCoframeRigidity.Coframe.span U) (rowSet U) := by
  rw [← Xpos_mem_iff]
  have hs := betaRealize_span U hU
  have h := (native_beta_words (betaRealize_connected U hU) (k := (x : ℤ)) (by positivity)
    (by rw [hs]; exact_mod_cast hx)).1
  rw [← h, betaRealize_mem_betaX]
  unfold Xpos
  simp only [Finset.mem_image, Finset.mem_univ, true_and]

/-- The column word of the realization of a connected board. -/
theorem betaRealize_Yw_iff {m : ℕ} (U : BetaDiagram (m + 1)) (hU : U.Connected) {x : ℕ}
    (hx : x ≤ SkewCoframeRigidity.Coframe.span U) :
    Yw (betaRealize U hU) (x : ℤ) = 1 ↔ x = 0 ∨ x ∈ colSet U := by
  rw [← Ypos_mem_iff]
  have hs := betaRealize_span U hU
  have h := (native_beta_words (betaRealize_connected U hU) (k := (x : ℤ)) (by positivity)
    (by rw [hs]; exact_mod_cast hx)).2
  rw [← h, betaRealize_mem_betaY]
  unfold Ypos
  simp only [Finset.mem_image, Finset.mem_univ, true_and]

end SkewRestorationBash
