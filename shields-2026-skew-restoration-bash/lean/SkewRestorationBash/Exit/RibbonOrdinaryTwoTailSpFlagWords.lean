/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpCandidates

/-!
# Flags of a window board from its words

A board whose flags are the closed words of a window has the flags of the live candidate board of
any connected diagram with the same words, and the turned candidate board has the flags of the
half-turn.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewRibbonPeriod (betaX betaY mem_betaX_iff_Xw mem_betaY_iff_Yw mem_betaX_rotate
  mem_betaY_rotate)

/-- The flags of the live candidate board of `U` are its closed words. -/
theorem tts_cand_flags_words {U : Diagram} (hU : IsConnectedSkew U) {w : ℕ} (hUw : span U = w)
    (V : OrdinaryGapBoard (physicalRawMatrix (w + 1)))
    (hV : ∀ i : Fin (w + 1),
      (i ∈ V.rows ↔ (i.val : ℤ) ∈ betaX U) ∧ (i ∈ V.cols ↔ (i.val : ℤ) ∈ betaY U))
    (i : Fin (w + 1)) :
    (i ∈ V.rows ↔ Xw U i.val = 1) ∧ (i ∈ V.cols ↔ Yw U i.val = 1) := by
  have hUwZ : (span U : ℤ) = w := by exact_mod_cast hUw
  have hil := i.isLt
  constructor
  · rw [(hV i).1, mem_betaX_iff_Xw hU, hUwZ]
    by_cases h0 : i.val = 0
    · simp [h0, Xw_zero]
    · constructor
      · rintro ⟨-, -, h⟩; exact h
      · intro h; exact ⟨by omega, by omega, h⟩
  · rw [(hV i).2, mem_betaY_iff_Yw hU, hUwZ]
    by_cases hw : i.val = w
    · have : Yw U (i.val : ℤ) = 0 := by
        rw [hw]
        have := Yw_span (span_pos hU)
        rw [hUw] at this
        exact this
      constructor
      · rintro ⟨-, h, -⟩; omega
      · intro h; omega
    · constructor
      · rintro ⟨-, -, h⟩; exact h
      · intro h; exact ⟨by omega, by omega, h⟩

/-- **A window board with the words of `U` has the flags of its live candidate board.** -/
theorem tts_board_flags_of_words {D U : Diagram} (hU : IsConnectedSkew U) {w : ℕ}
    (hUw : span U = w) (B V : OrdinaryGapBoard (physicalRawMatrix (w + 1))) (q : ℕ)
    (hV : ∀ i : Fin (w + 1),
      (i ∈ V.rows ↔ (i.val : ℤ) ∈ betaX U) ∧ (i ∈ V.cols ↔ (i.val : ℤ) ∈ betaY U))
    (hB : ∀ x : Fin (w + 1), (x ∈ B.rows ↔ Xw D ((q + x.val : ℕ) : ℤ) = 1) ∧
      (x ∈ B.cols ↔ Yw D ((q + x.val : ℕ) : ℤ) = 1))
    (hwords : ∀ c : ℕ, c ≤ w → Xw D ((q + c : ℕ) : ℤ) = Xw U c ∧
      Yw D ((q + c : ℕ) : ℤ) = Yw U c) :
    B.rows = V.rows ∧ B.cols = V.cols := by
  constructor
  · ext i
    rw [(hB i).1, (tts_cand_flags_words hU hUw V hV i).1, (hwords i.val (by omega)).1]
  · ext i
    rw [(hB i).2, (tts_cand_flags_words hU hUw V hV i).2, (hwords i.val (by omega)).2]

/-- The turned candidate board has the flags of the half-turn of the overlap. -/
theorem tts_turned_cand_flags {U : Diagram} (hU : IsConnectedSkew U) {w : ℕ} (hUw : span U = w)
    (V Vo : OrdinaryGapBoard (physicalRawMatrix (w + 1)))
    (hV : ∀ i : Fin (w + 1),
      (i ∈ V.rows ↔ (i.val : ℤ) ∈ betaX U) ∧ (i ∈ V.cols ↔ (i.val : ℤ) ∈ betaY U))
    (hVo : ∀ i : Fin (w + 1), (i ∈ Vo.rows ↔ i.rev ∈ V.cols) ∧ (i ∈ Vo.cols ↔ i.rev ∈ V.rows)) :
    ∀ i : Fin (w + 1),
      (i ∈ Vo.rows ↔ (i.val : ℤ) ∈ betaX (rotate U)) ∧
        (i ∈ Vo.cols ↔ (i.val : ℤ) ∈ betaY (rotate U)) := by
  intro i
  have hrev : ((i.rev).val : ℤ) = (span U : ℤ) - i.val := by
    rw [hUw]; simp [Fin.val_rev]; have := i.isLt; omega
  constructor
  · rw [(hVo i).1, (hV i.rev).2, hrev, mem_betaX_rotate hU]
  · rw [(hVo i).2, (hV i.rev).1, hrev, mem_betaY_rotate hU]

end SkewRestorationBash
