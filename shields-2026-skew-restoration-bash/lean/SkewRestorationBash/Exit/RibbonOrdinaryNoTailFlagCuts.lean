/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryNoTailVacancy

/-!
# Flags and cuts at a seam

In the paired physical flag lists of a connected diagram, a row flag at a coordinate with a cut
before it is the second member of a unit pair, and the cut persists past the coordinate.
Conversely, a column flag with no row flag there forbids the cut after the coordinate.  Applied
to a live seam of the source, this excludes a row flag at that seam in both readings of a mate.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (rowPos colPos rowSet colSet)

/-- A row flag at a coordinate with a cut before it forces the matching column flag at the same
coordinate, and the cut after the coordinate. -/
theorem col_flag_and_cut_after_of_row_flag (D : Diagram) (x : ℕ)
    (hc : HasPhysicalSquareCutBefore D x)
    (hr : x ∈ rowSet (profileBetaDiagram (cellProfile D).2)) :
    x ∈ colSet (profileBetaDiagram (cellProfile D).2) ∧ HasPhysicalSquareCutBefore D (x + 1) := by
  let B := profileBetaDiagram (cellProfile D).2
  have hB : B.Connected := SkewAreaInduction.profileBetaDiagram_connected _
  have hp (i : Fin (cellProfile D).1) : colPos B i ≤ rowPos B i := by
    have he := hB.2 i.castSucc (by simp)
    change B.col i.castSucc ≤ B.row i.succ at he
    have hr := SkewCoframeRigidity.Coframe.rowPos_sub_colPos B i i
    omega
  have hcut : ∀ i, rowPos B i < x ↔ colPos B i < x := hc
  obtain ⟨i, _, hi0⟩ := Finset.mem_image.mp hr
  have hi : rowPos B i = x := hi0
  have hci : colPos B i = x := by
    have h1 := hp i
    have h2 : ¬ colPos B i < x := fun h => by have := (hcut i).mpr h; omega
    omega
  refine ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hci⟩, ?_⟩
  intro k
  show rowPos B k < x + 1 ↔ colPos B k < x + 1
  by_cases hk : k = i
  · subst hk; omega
  · have h1 : rowPos B k ≠ x := fun h => hk (SkewCoframeRigidity.Coframe.rowPos_injective B (h.trans hi.symm))
    have h2 : colPos B k ≠ x := fun h => hk (SkewCoframeRigidity.Coframe.colPos_injective B (h.trans hci.symm))
    have := hcut k
    omega

/-- A column flag with no row flag at a coordinate forbids the cut after it. -/
theorem not_cut_after_of_col_flag_no_row_flag (D : Diagram) (x : ℕ)
    (hc : x ∈ colSet (profileBetaDiagram (cellProfile D).2))
    (hr : x ∉ rowSet (profileBetaDiagram (cellProfile D).2)) :
    ¬ HasPhysicalSquareCutBefore D (x + 1) := by
  let B := profileBetaDiagram (cellProfile D).2
  have hB : B.Connected := SkewAreaInduction.profileBetaDiagram_connected _
  have hp (i : Fin (cellProfile D).1) : colPos B i ≤ rowPos B i := by
    have he := hB.2 i.castSucc (by simp)
    change B.col i.castSucc ≤ B.row i.succ at he
    have hr := SkewCoframeRigidity.Coframe.rowPos_sub_colPos B i i
    omega
  intro hcut
  obtain ⟨i, _, hi0⟩ := Finset.mem_image.mp hc
  have hi : colPos B i = x := hi0
  have h1 : rowPos B i < x + 1 ↔ colPos B i < x + 1 := hcut i
  have h4 : colPos B i < x + 1 := by omega
  have h2 : rowPos B i ≤ x := by have := h1.mpr h4; omega
  have h3 := hp i
  exact hr (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by show rowPos B i = x; omega⟩)

/-- A live source seam is not in both readings of a mate with a row flag: if a connected
Schur-equal mate had a row flag at \(x\) in both readings, with a cut before \(x\) in each, the
cut after \(x\) would transport to the source, which has a column flag and no row flag
at \(x\). -/
theorem not_both_row_flags_at_live_seam {F H : Diagram}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hs : cellSchur F = cellSchur H)
    {x : ℕ} (hx : x + 1 ≤ span H)
    (cH : HasPhysicalSquareCutBefore H x) (cHr : HasPhysicalSquareCutBefore (rotate H) x)
    (hlive : x ∈ colSet (profileBetaDiagram (cellProfile F).2) ∧
      x ∉ rowSet (profileBetaDiagram (cellProfile F).2)) :
    ¬ (x ∈ rowSet (profileBetaDiagram (cellProfile H).2) ∧
      x ∈ rowSet (profileBetaDiagram (cellProfile (rotate H)).2)) := by
  rintro ⟨h1, h2⟩
  have a1 := (col_flag_and_cut_after_of_row_flag H x cH h1).2
  have a2 := (col_flag_and_cut_after_of_row_flag (rotate H) x cHr h2).2
  obtain ⟨c1, _⟩ := paired_physical_square_cut_of_whole hH hF hs.symm hx a1 a2
  exact not_cut_after_of_col_flag_no_row_flag F x hlive.1 hlive.2 c1

/-- The residual case of the live-seam vacancy: a mate that has a row flag at the seam in exactly
one reading.  By `col_flag_and_cut_after_of_row_flag` that reading is a unit pair with the cut
after the seam, so its diagonal entry is \(-1\); the statement asks that the paired diagonal sum
rule this out.  Both source readings are live at the seam. -/
def LiveSeamSingleReadingExclusion : Prop :=
  ∀ (F H : Diagram) (x : ℕ), IsConnectedSkew F → IsConnectedSkew H → cellSchur F = cellSchur H →
    x + 1 ≤ span H →
    HasPhysicalSquareCutBefore F x → HasPhysicalSquareCutBefore (rotate F) x →
    HasPhysicalSquareCutBefore H x → HasPhysicalSquareCutBefore (rotate H) x →
    (x ∈ colSet (profileBetaDiagram (cellProfile F).2) ∧
      x ∉ rowSet (profileBetaDiagram (cellProfile F).2)) →
    (x ∈ colSet (profileBetaDiagram (cellProfile (rotate F)).2) ∧
      x ∉ rowSet (profileBetaDiagram (cellProfile (rotate F)).2)) →
    x ∈ rowSet (profileBetaDiagram (cellProfile H).2) →
    x ∉ rowSet (profileBetaDiagram (cellProfile (rotate H)).2) → False

/-- At a live seam, with the single-reading exclusion, a connected Schur-equal mate has no row
flag in either reading. -/
theorem no_row_flags_at_live_seam (hex : LiveSeamSingleReadingExclusion) {F H : Diagram}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hs : cellSchur F = cellSchur H)
    {x : ℕ} (hx : x + 1 ≤ span H)
    (cF : HasPhysicalSquareCutBefore F x) (cFr : HasPhysicalSquareCutBefore (rotate F) x)
    (cH : HasPhysicalSquareCutBefore H x) (cHr : HasPhysicalSquareCutBefore (rotate H) x)
    (l1 : x ∈ colSet (profileBetaDiagram (cellProfile F).2) ∧
      x ∉ rowSet (profileBetaDiagram (cellProfile F).2))
    (l2 : x ∈ colSet (profileBetaDiagram (cellProfile (rotate F)).2) ∧
      x ∉ rowSet (profileBetaDiagram (cellProfile (rotate F)).2)) :
    x ∉ rowSet (profileBetaDiagram (cellProfile H).2) ∧
      x ∉ rowSet (profileBetaDiagram (cellProfile (rotate H)).2) := by
  have hnb := not_both_row_flags_at_live_seam hF hH hs hx cH cHr l1
  constructor
  · intro h1
    by_cases h2 : x ∈ rowSet (profileBetaDiagram (cellProfile (rotate H)).2)
    · exact hnb ⟨h1, h2⟩
    · exact hex F H x hF hH hs hx cF cFr cH cHr l1 l2 h1 h2
  · intro h2
    by_cases h1 : x ∈ rowSet (profileBetaDiagram (cellProfile H).2)
    · exact hnb ⟨h1, h2⟩
    · have := hex (rotate F) (rotate H) x (isConnectedSkew_rotate hF) (isConnectedSkew_rotate hH)
        (by rw [cellSchur_rotate, cellSchur_rotate]; exact hs) (by rw [span_rotate]; exact hx)
        cFr (by rw [rotate_rotate]; exact cF) cHr (by rw [rotate_rotate]; exact cH) l2
        (by rw [rotate_rotate]; exact l1) h2 (by rw [rotate_rotate]; exact h1)
      exact this

end SkewRestorationBash
