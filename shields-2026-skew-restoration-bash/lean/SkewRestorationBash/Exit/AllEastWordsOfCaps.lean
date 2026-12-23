/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.AllEastLegality
import SkewRestorationBash.Exit.AllEastExtendedBoard
import SkewRestorationBash.Exit.MixedCapCuts
import SkewRestorationBash.Exit.RowSetWords

/-!
# Words of the first window against the flag lists of the true cap

The positive words of the first window of a connected diagram with a true cap at the cut after
`w` are the flag lists of the cap.  The positions of a half-turned board are the reflected
positions of the other list.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCofactorIndependence (BetaDiagram)
open SkewCoframeRigidity.Coframe (rowSet colSet)

section Reflect

variable {n : ℕ}

/-- A column position of the half-turn is the reflection of a row position. -/
theorem Ypos_rotation_iff (U : BetaDiagram (n + 1)) {w : ℕ}
    (hw : (w : ℤ) = U.row 0 - U.col (Fin.last n)) (x : ℤ) :
    x ∈ Ypos U.rotation ↔ (w : ℤ) - x ∈ Xpos U := by
  have e : U.largestLabel = U.row 0 - U.col (Fin.last n) := rfl
  unfold Ypos Xpos
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i.rev, ?_⟩
    simp only [BetaDiagram.rotation_col, Fin.rev_last] at hi
    omega
  · rintro ⟨i, hi⟩
    refine ⟨i.rev, ?_⟩
    simp only [BetaDiagram.rotation_col, Fin.rev_last, Fin.rev_rev]
    omega

/-- A row position of the half-turn is the reflection of a column position. -/
theorem Xpos_rotation_iff (U : BetaDiagram (n + 1)) {w : ℕ}
    (hw : (w : ℤ) = U.row 0 - U.col (Fin.last n)) (x : ℤ) :
    x ∈ Xpos U.rotation ↔ (w : ℤ) - x ∈ Ypos U := by
  have e : U.largestLabel = U.row 0 - U.col (Fin.last n) := rfl
  unfold Ypos Xpos
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i.rev, ?_⟩
    simp only [BetaDiagram.rotation_row, BetaDiagram.rotation_col, Fin.rev_last] at hi
    omega
  · rintro ⟨i, hi⟩
    refine ⟨i.rev, ?_⟩
    simp only [BetaDiagram.rotation_row, BetaDiagram.rotation_col, Fin.rev_last, Fin.rev_rev]
    omega

end Reflect

/-- **The words of the first window against the flag lists of the true cap.** -/
theorem cap_words_iff {D : Diagram} (hD : IsConnectedSkew D) {N w : ℕ}
    (hT : (cellProfile D).2.xi 0 = ((N + 1 : ℕ) : ℤ)) (hw : w < N + 1)
    (hcut : HasPhysicalSquareCutBefore D (w + 1)) :
    ∀ k : ℕ, k ≤ w →
      (Xw D (k : ℤ) = 1 ↔ k ∈ (OneTailActualCap.ofCut D w hcut).rows.map Fin.valEmbedding) ∧
      (Yw D (k : ℤ) = 1 ↔ k = 0 ∨ k ∈ (OneTailActualCap.ofCut D w hcut).cols.map
        Fin.valEmbedding) := by
  intro k hk
  have hfl := cap_flags_of_words hD hT hw hcut
  have hmem : ∀ (S : Finset (Fin (w + 1))), k ∈ S.map Fin.valEmbedding ↔
      ∃ h : k < w + 1, (⟨k, h⟩ : Fin (w + 1)) ∈ S := by
    intro S
    constructor
    · intro h
      obtain ⟨i, hi, e⟩ := Finset.mem_map.mp h
      rw [Fin.valEmbedding_apply] at e
      subst e
      exact ⟨i.isLt, hi⟩
    · rintro ⟨h, hi⟩
      exact Finset.mem_map.mpr ⟨⟨k, h⟩, hi, rfl⟩
  have hk1 : k < w + 1 := by omega
  by_cases h0 : k = 0
  · subst h0
    refine ⟨?_, ?_⟩
    · rw [Nat.cast_zero, Xw_zero]
      constructor
      · intro h; omega
      · intro h
        obtain ⟨hh, hi⟩ := (hmem _).mp h
        have := ((hfl ⟨0, hh⟩).1.mp hi).1
        exact absurd this (by simp)
    · rw [Nat.cast_zero, Yw_zero]
      exact ⟨fun _ => Or.inl rfl, fun _ => rfl⟩
  · refine ⟨?_, ?_⟩
    · rw [hmem]
      constructor
      · intro h
        refine ⟨hk1, (hfl ⟨k, hk1⟩).1.mpr ⟨by change 1 ≤ k; omega, h⟩⟩
      · rintro ⟨hh, hi⟩
        exact ((hfl ⟨k, hh⟩).1.mp hi).2
    · rw [hmem]
      constructor
      · intro h
        exact Or.inr ⟨hk1, (hfl ⟨k, hk1⟩).2.mpr ⟨by change 1 ≤ k; omega, h⟩⟩
      · rintro (h | ⟨hh, hi⟩)
        · exact absurd h h0
        · exact ((hfl ⟨k, hh⟩).2.mp hi).2

end SkewRestorationBash
