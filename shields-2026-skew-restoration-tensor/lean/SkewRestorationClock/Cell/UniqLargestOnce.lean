/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/UniqLargestOnce.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.FreeStopLargest

/-!
# The greatest signature at a window with the same head blocks

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`): "Before the stop, on the source both heads are the nonspanning neutral choice.  The
first-row signature calculation of `sec:heads` therefore gives the same greatest beginning span `d < w`
and top multiplicities at each preceding mate pair."

`readSig_transfer`: two windows `[a, a + w]`, `[a', a' + w]` of a board, cut at both ends, with the same
head block, have the same initial signature of span `d ≤ w`.  `largestOnceAt_transfer`: the same holds for
`LargestOnceAt`, for a pair of readings whose head blocks at the two windows agree.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon Matrix

theorem isCut_transfer {m : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {a a' w d : ℕ}
    (hd : d ≤ w) (hw : a + (w + 1) ≤ m + 1) (hw' : a' + (w + 1) ≤ m + 1)
    (ca' : IsCut L a') (caw' : IsCut L (a' + (w + 1)))
    (hblk : Operators.blk L a a (w + 1) = Operators.blk L a' a' (w + 1))
    (h : IsCut L (a + (d + 1))) : IsCut L (a' + (d + 1)) := by
  intro k l hk hl
  by_cases hk1 : k < a'
  · exact ca' k l hk1 (by omega)
  · by_cases hl1 : a' + (w + 1) ≤ l
    · exact caw' k l (by omega) hl1
    · have hent := congrFun (congrFun hblk ⟨k - a', by omega⟩) ⟨l - a', by omega⟩
      simp only [Operators.blk, Matrix.of_apply] at hent
      have e1 : a' + (k - a') = k := by omega
      have e2 : a' + (l - a') = l := by omega
      rw [e1, e2] at hent
      rw [← hent]
      exact h (a + (k - a')) (a + (l - a')) (by omega) (by omega)

theorem readSig_transfer {m : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {a a' w d : ℕ}
    (hd : d ≤ w) (hw : a + (w + 1) ≤ m + 1) (hw' : a' + (w + 1) ≤ m + 1)
    (ca : IsCut L a) (caw : IsCut L (a + (w + 1))) (ca' : IsCut L a') (caw' : IsCut L (a' + (w + 1)))
    (hblk : Operators.blk L a a (w + 1) = Operators.blk L a' a' (w + 1)) :
    ReadSig L a d ↔ ReadSig L a' d := by
  have hentry : Operators.blk L a a (d + 1) 0 (Fin.last d) =
      Operators.blk L a' a' (d + 1) 0 (Fin.last d) := by
    have hent := congrFun (congrFun hblk ⟨0, by omega⟩) ⟨d, by omega⟩
    simp only [Operators.blk, Matrix.of_apply] at hent ⊢
    simpa using hent
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨isCut_transfer hd hw hw' ca' caw' hblk h1, hentry ▸ h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨isCut_transfer hd hw' hw ca caw hblk.symm h1, hentry ▸ h2⟩

/-- **`LargestOnceAt` at a window with the same head blocks as another.** -/
theorem largestOnceAt_transfer {m : ℕ} {Lp Lm : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {a a' w d : ℕ} (hw : a + (w + 1) ≤ m + 1) (hw' : a' + (w + 1) ≤ m + 1)
    (cpa : IsCut Lp a) (cpaw : IsCut Lp (a + (w + 1))) (cpa' : IsCut Lp a')
    (cpaw' : IsCut Lp (a' + (w + 1)))
    (cma : IsCut Lm a) (cmaw : IsCut Lm (a + (w + 1))) (cma' : IsCut Lm a')
    (cmaw' : IsCut Lm (a' + (w + 1)))
    (hp : Operators.blk Lp a a (w + 1) = Operators.blk Lp a' a' (w + 1))
    (hm : Operators.blk Lm a a (w + 1) = Operators.blk Lm a' a' (w + 1))
    (h : LargestOnceAt Lp Lm a' w d) : LargestOnceAt Lp Lm a w d := by
  obtain ⟨hd0, hdw, hex, hmax, hnot⟩ := h
  have rp : ∀ d', d' ≤ w → (ReadSig Lp a d' ↔ ReadSig Lp a' d') := fun d' hd' =>
    readSig_transfer hd' hw hw' cpa cpaw cpa' cpaw' hp
  have rm : ∀ d', d' ≤ w → (ReadSig Lm a d' ↔ ReadSig Lm a' d') := fun d' hd' =>
    readSig_transfer hd' hw hw' cma cmaw cma' cmaw' hm
  refine ⟨hd0, hdw, ?_, ?_, ?_⟩
  · exact hex.imp (fun h => (rp d hdw).mpr h) (fun h => (rm d hdw).mpr h)
  · intro d' h1 h2
    obtain ⟨a1, a2⟩ := hmax d' h1 h2
    exact ⟨fun h => a1 ((rp d' h2).mp h), fun h => a2 ((rm d' h2).mp h)⟩
  · rintro ⟨s1, s2, s3⟩
    apply hnot
    refine ⟨(rp d hdw).mp s1, (rm d hdw).mp s2, ?_⟩
    have e1 : Operators.blk Lp a a (d + 1) 0 (Fin.last d) =
        Operators.blk Lp a' a' (d + 1) 0 (Fin.last d) := by
      have hent := congrFun (congrFun hp ⟨0, by omega⟩) ⟨d, by omega⟩
      simp only [Operators.blk, Matrix.of_apply] at hent ⊢
      simpa using hent
    have e2 : Operators.blk Lm a a (d + 1) 0 (Fin.last d) =
        Operators.blk Lm a' a' (d + 1) 0 (Fin.last d) := by
      have hent := congrFun (congrFun hm ⟨0, by omega⟩) ⟨d, by omega⟩
      simp only [Operators.blk, Matrix.of_apply] at hent ⊢
      simpa using hent
    rw [← e1, ← e2]; exact s3

end SkewRestorationClock.Cell
