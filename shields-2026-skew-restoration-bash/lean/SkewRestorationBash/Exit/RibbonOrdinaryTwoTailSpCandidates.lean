/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsNativeBoard
import SkewRestorationBash.Exit.LiveFlagsBeta
import SkewRestorationBash.Exit.RibbonOrdinaryAsymTurn
import SkewRestorationBash.Exit.RibbonOrdinaryAsymOpposite
import SkewRestorationBash.OrdinaryPinch

/-!
# The candidate boards of the legal overlap

The legal candidate overlap \(U\) of a connected full span \(w\) has a live board (flags
\((X_U, Y_U)\)), a zero board with one row \(s\) and one column \(t\) deleted, and the two
half-turns of these.  All four are literal weak boards over `physicalRawMatrix (w + 1)`, with the
flags of \(U\) read through the closed words, and the half-turn of the physical inverse of one is
the physical inverse of the other.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewRibbonPeriod (betaX betaY)
open SkewCoframeRigidity.Coframe (CohField)

/-- The live board of a connected diagram of span `w` exists over the raw matrix. -/
theorem tts_live_board_exists {U : Diagram} (hU : IsConnectedSkew U) {w : ℕ} (hw : span U = w) :
    ∃ V : OrdinaryGapBoard (rawBeforePole w), ∀ i : Fin (w + 1),
      (i ∈ V.rows ↔ (i.val : ℤ) ∈ betaX U) ∧ (i ∈ V.cols ↔ (i.val : ℤ) ∈ betaY U) := by
  have hsq : (betaX U).card = (betaY U).card := by
    rw [SkewRibbonPeriod.betaX, SkewRibbonPeriod.betaY,
      Finset.card_image_of_injective _ (cellProfile U).2.xi_strictAnti.injective,
      Finset.card_image_of_injective _ (cellProfile U).2.zeta_strictAnti.injective]
  have hX (i : ℤ) (hi : i ∈ betaX U) : 0 ≤ i ∧ i ≤ w := by
    have h := mem_betaX_le U hU hi
    rw [hw] at h
    exact h
  have hY (i : ℤ) (hi : i ∈ betaY U) : 0 ≤ i ∧ i ≤ w := by
    have h := mem_betaY_le U hU hi
    rw [hw] at h
    exact ⟨h.1, h.2.le⟩
  have hhgt (k : ℤ) : 0 ≤ SkewRibbonPeriod.height (betaX U) (betaY U) k := by
    by_cases h₀ : k < 0
    · unfold SkewRibbonPeriod.height
      rw [Finset.filter_false_of_mem (fun i hi hik => by have := (hY i hi).1; omega),
        Finset.filter_false_of_mem (fun i hi hik => by have := (hX i hi).1; omega)]
      simp
    · by_cases h₁ : k < w
      · have hh := ordinary_flag_height_pos hU (by omega : 0 ≤ k) (by omega : k < span U)
        rw [asym_betaX_eq_fullRows hU, asym_betaY_eq_fullCols hU]
        omega
      · unfold SkewRibbonPeriod.height
        rw [Finset.filter_true_of_mem (fun i hi => (hY i hi).2.trans (by omega)),
          Finset.filter_true_of_mem (fun i hi => (hX i hi).2.trans (by omega)), hsq, sub_self]
  exact exists_ordinary_board_of_prefix (betaX U) (betaY U) hsq hX hY hhgt

/-- Transport of a board along `positiveRawEmbedding` carries the physical inverse along. -/
theorem tts_toPhysical_physicalInverse {w : ℕ} (B : OrdinaryGapBoard (rawBeforePole w)) :
    B.toPhysical.physicalInverse = B.physicalInverse.map positiveRawEmbedding := by
  unfold OrdinaryGapBoard.physicalInverse
  rw [live_cap_embedded_map]
  rfl

theorem tts_turn_map {w : ℕ} (M : Matrix (Fin (w + 1)) (Fin (w + 1)) SkewAreaInduction.PhysicalCoframeField) :
    ordinaryCapTurn (M.map positiveRawEmbedding) = (ordinaryCapTurn M).map positiveRawEmbedding := by
  ext i j
  simp [ordinaryCapTurn, Matrix.transpose_apply, Matrix.submatrix_apply]

/-- **The candidate boards.** -/
theorem tts_candidate_boards {U : Diagram} (hU : IsConnectedSkew U) {w : ℕ} (hw : span U = w)
    {s t : Fin (w + 1)} (hs : (s.val : ℤ) ∈ betaX U) (ht : (t.val : ℤ) ∈ betaY U) :
    ∃ V Z Vo Zo : OrdinaryGapBoard (physicalRawMatrix (w + 1)),
      (∀ i : Fin (w + 1),
        (i ∈ V.rows ↔ (i.val : ℤ) ∈ betaX U) ∧ (i ∈ V.cols ↔ (i.val : ℤ) ∈ betaY U)) ∧
      Z.rows = V.rows.erase s ∧ Z.cols = V.cols.erase t ∧
      (∀ i : Fin (w + 1), (i ∈ Vo.rows ↔ i.rev ∈ V.cols) ∧ (i ∈ Vo.cols ↔ i.rev ∈ V.rows)) ∧
      (∀ i : Fin (w + 1), (i ∈ Zo.rows ↔ i.rev ∈ Z.cols) ∧ (i ∈ Zo.cols ↔ i.rev ∈ Z.rows)) ∧
      ordinaryCapTurn Vo.physicalInverse = V.physicalInverse ∧
      ordinaryCapTurn V.physicalInverse = Vo.physicalInverse ∧
      ordinaryCapTurn Zo.physicalInverse = Z.physicalInverse ∧
      ordinaryCapTurn Z.physicalInverse = Zo.physicalInverse := by
  obtain ⟨Vk, hVk⟩ := tts_live_board_exists hU hw
  obtain ⟨Zk, hZr, hZc⟩ := exists_ordinary_zero_candidate hU hw hs ht Vk hVk
  obtain ⟨Vt, hVt, hVtf⟩ := ordinary_one_tail_turn_board Vk
  obtain ⟨Zt, hZt, hZtf⟩ := ordinary_one_tail_turn_board Zk
  have hV : ∀ B : OrdinaryGapBoard (rawBeforePole w),
      (ordinaryCapTurn B.toPhysical.physicalInverse) =
        (ordinaryCapTurn B.physicalInverse).map positiveRawEmbedding := fun B => by
    rw [tts_toPhysical_physicalInverse, tts_turn_map]
  refine ⟨Vk.toPhysical, Zk.toPhysical, Vt.toPhysical, Zt.toPhysical, hVk, hZr, hZc,
    fun i => hVtf i, fun i => hZtf i, ?_, ?_, ?_, ?_⟩
  · rw [tts_toPhysical_physicalInverse, tts_toPhysical_physicalInverse, tts_turn_map, hVt,
      ordinaryCapTurn_involutive]
  · rw [hV, ← hVt, tts_toPhysical_physicalInverse]
  · rw [tts_toPhysical_physicalInverse, tts_toPhysical_physicalInverse, tts_turn_map, hZt,
      ordinaryCapTurn_involutive]
  · rw [hV, ← hZt, tts_toPhysical_physicalInverse]

end SkewRestorationBash
