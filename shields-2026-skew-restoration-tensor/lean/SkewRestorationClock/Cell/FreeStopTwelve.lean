/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/FreeStopTwelve.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.FreeStopRun

/-!
# The twelve cuts of `lem:enter` at a window from the free heads

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`lem:enter`, `prop:admission`): the cuts of the four boards at the window `j p`.

`twelve_cuts_of_free`: if the heads `0`, `j`, `M - j`, `M` of the mate are free (`FreeHeadCuts`), the mate
board and its turn have the cuts at `w + 1`, `j p` and `j p + w + 1` (the turn through the reflection
`d ↦ m + 1 - d`, which exchanges the head `j` with the head `M - j` and the head `0` with the head `M`),
and the source board and its turn have the same cuts (`cutPair_transfer_back`).  These are the twelve cut
fields of `EnterBoardData` at the window `j p`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  PowerSeries Matrix

variable {m w : ℕ}

/-- **The twelve cuts at the window `j p` from the free heads `0`, `j`, `M - j`, `M`.** -/
theorem twelve_cuts_of_free {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    {p M j : ℕ} {cov : ℕ → Prop} (hm : m = M * p + w) (hfc : FreeHeadCuts LH p w M cov)
    (hjM : j ≤ M) (f0 : ¬ cov 0) (fj : ¬ cov j) (fr : ¬ cov (M - j)) (fM : ¬ cov M) :
    (IsCut LF (j * p) ∧ IsCut LF (j * p + (w + 1)) ∧ IsCut LF (w + 1) ∧
      IsCut (antiT LF) (j * p) ∧ IsCut (antiT LF) (j * p + (w + 1)) ∧ IsCut (antiT LF) (w + 1)) ∧
    (IsCut LH (j * p) ∧ IsCut LH (j * p + (w + 1)) ∧ IsCut LH (w + 1) ∧
      IsCut (antiT LH) (j * p) ∧ IsCut (antiT LH) (j * p + (w + 1)) ∧ IsCut (antiT LH) (w + 1)) := by
  have rev : ∀ i, i ≤ M → m + 1 - (i * p) = (M - i) * p + (w + 1) := by
    intro i hi
    obtain ⟨t, rfl⟩ : ∃ t, M = i + t := ⟨M - i, by omega⟩
    have : (i + t) * p = i * p + t * p := Nat.add_mul _ _ _
    have e : i + t - i = t := by omega
    rw [e]; omega
  have rev' : ∀ i, i ≤ M → m + 1 - (i * p + (w + 1)) = (M - i) * p := by
    intro i hi; have := rev i hi; omega
  obtain ⟨a1, a2⟩ := hfc j hjM fj
  obtain ⟨b1, b2⟩ := hfc 0 (Nat.zero_le _) f0
  obtain ⟨c1, c2⟩ := hfc (M - j) (by omega) fr
  obtain ⟨d1, d2⟩ := hfc M le_rfl fM
  have e3 : m + 1 - (w + 1) = M * p := by omega
  have t1 : IsCut (antiT LH) (j * p) := isCut_antiT_of LH (by rw [rev j hjM]; exact c2)
  have t2 : IsCut (antiT LH) (j * p + (w + 1)) := isCut_antiT_of LH (by rw [rev' j hjM]; exact c1)
  have t3 : IsCut (antiT LH) (w + 1) := isCut_antiT_of LH (by rw [e3]; exact d1)
  have b2' : IsCut LH (w + 1) := by simpa using b2
  have s1 := cutPair_transfer_back hF hH h0F h0H hlastF hlastH hχ a1 t1
  have s2 := cutPair_transfer_back hF hH h0F h0H hlastF hlastH hχ a2 t2
  have s3 := cutPair_transfer_back hF hH h0F h0H hlastF hlastH hχ b2' t3
  exact ⟨⟨s1.1, s2.1, s3.1, s1.2, s2.2, s3.2⟩, ⟨a1, a2, b2', t1, t2, t3⟩⟩

end SkewRestorationClock.Cell
