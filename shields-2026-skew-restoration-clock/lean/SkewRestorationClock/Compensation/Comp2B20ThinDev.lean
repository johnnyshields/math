/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Compensation.Comp2WindowAddHead
import SkewRestorationClock.Compensation.Comp2EnterLowerSingle
import SkewRestorationClock.Compensation.Comp2B20Regular
import SkewRestorationClock.Compensation.Comp2PairNativeChoices
import SkewRestorationClock.Grid.ThinInclInstances

/-!
# The thin heads of the `b20` mate: zero deviation and `EnterDeviationLower`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`lem:enter`, `lem:include`) at the chart `b20ChartP` (outer `b20OuterP`, thin heads `1` and `5`)
and its mate `b20Mate` (`p = 3`, `w = 2`, span `20`).

In the plain reading the windows `[3, 5]` and `[15, 17]` have the flags of the first window with the
column seat `0` restored and the row seat `0` added (`added seat k = 0`); in the turned reading the
windows have the flags of the turned first window with the column seat `0` restored and the row seat
`1` added (`k = 1`).  `headDev_zero_of_added_seat` gives `headDev = 0` at the four heads
(`b20Mate_headDev`), `enterDeviationLower_of_headDev_zero` gives `EnterDeviationLower`
(`b20Mate_enterLower`), and `b20Mate_thinLowerAt` is the instance of the body of
`NonribbonThinLower` at this chart and mate.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewAreaInduction SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Cell SkewRestorationClock.Domino SkewRestorationClock.Ribbon
  SkewRestorationClock.Grid PowerSeries

/-- The flags of the plain windows `[3, 5]`, `[15, 17]` against the first window. -/
theorem b20Mate_plain_flags (hw0 : 0 + (2 + 1) ≤ Prof.span b20Mate + 1)
    (hs1 : 1 * 3 + (2 + 1) ≤ Prof.span b20Mate + 1)
    (hs5 : 5 * 3 + (2 + 1) ≤ Prof.span b20Mate + 1) :
    (winSel (1 * 3) 2 hs1 (Finset.univ.image (Prof.properCol b20Mate)) =
        insert 0 (winSel 0 2 hw0 (Finset.univ.image (Prof.properCol b20Mate))) ∧
      winSel (1 * 3) 2 hs1 (Finset.univ.image (Prof.properRow b20Mate)) =
        insert 0 (winSel 0 2 hw0 (Finset.univ.image (Prof.properRow b20Mate)))) ∧
    (winSel (5 * 3) 2 hs5 (Finset.univ.image (Prof.properCol b20Mate)) =
        insert 0 (winSel 0 2 hw0 (Finset.univ.image (Prof.properCol b20Mate))) ∧
      winSel (5 * 3) 2 hs5 (Finset.univ.image (Prof.properRow b20Mate)) =
        insert 0 (winSel 0 2 hw0 (Finset.univ.image (Prof.properRow b20Mate)))) ∧
    (0 : Fin (2 + 1)) ∉ winSel 0 2 hw0 (Finset.univ.image (Prof.properRow b20Mate)) ∧
    ∀ c ∈ winSel 0 2 hw0 (Finset.univ.image (Prof.properCol b20Mate)), 0 < (c : ℕ) := by
  unfold winSel; decide +kernel +revert

/-- The flags of the turned windows against the turned first window. -/
theorem b20Mate_turned_flags (hw0 : 0 + (2 + 1) ≤ Prof.span b20Mate + 1)
    (hs1 : 1 * 3 + (2 + 1) ≤ Prof.span b20Mate + 1)
    (hs5 : 5 * 3 + (2 + 1) ≤ Prof.span b20Mate + 1) :
    (winSel (1 * 3) 2 hs1
          ((Finset.univ.image (Prof.properRow b20Mate)).map Fin.revPerm.toEmbedding) =
        insert 0 (winSel 0 2 hw0
          ((Finset.univ.image (Prof.properRow b20Mate)).map Fin.revPerm.toEmbedding)) ∧
      winSel (1 * 3) 2 hs1
          ((Finset.univ.image (Prof.properCol b20Mate)).map Fin.revPerm.toEmbedding) =
        insert 1 (winSel 0 2 hw0
          ((Finset.univ.image (Prof.properCol b20Mate)).map Fin.revPerm.toEmbedding))) ∧
    (winSel (5 * 3) 2 hs5
          ((Finset.univ.image (Prof.properRow b20Mate)).map Fin.revPerm.toEmbedding) =
        insert 0 (winSel 0 2 hw0
          ((Finset.univ.image (Prof.properRow b20Mate)).map Fin.revPerm.toEmbedding)) ∧
      winSel (5 * 3) 2 hs5
          ((Finset.univ.image (Prof.properCol b20Mate)).map Fin.revPerm.toEmbedding) =
        insert 1 (winSel 0 2 hw0
          ((Finset.univ.image (Prof.properCol b20Mate)).map Fin.revPerm.toEmbedding))) ∧
    (1 : Fin (2 + 1)) ∉ winSel 0 2 hw0
      ((Finset.univ.image (Prof.properCol b20Mate)).map Fin.revPerm.toEmbedding) ∧
    ∀ c ∈ winSel 0 2 hw0
      ((Finset.univ.image (Prof.properRow b20Mate)).map Fin.revPerm.toEmbedding), 1 < (c : ℕ) := by
  unfold winSel; decide +kernel +revert

/-- **`X_j = 0` at the thin heads `1` and `5` of the `b20` mate, in both readings.** -/
theorem b20Mate_headDev :
    headDev (Prof.properPaddedInverse b20Mate) 3 2 1 = 0 ∧
    headDev (Prof.properPaddedInverse b20Mate) 3 2 5 = 0 ∧
    headDev (antiT (Prof.properPaddedInverse b20Mate)) 3 2 1 = 0 ∧
    headDev (antiT (Prof.properPaddedInverse b20Mate)) 3 2 5 = 0 := by
  have hsp : Prof.span b20Mate = 20 := b20Mate_span
  have hL := Prof.isPaddedInverse_properPaddedInverse b20Mate
  have h0 := Prof.properPadded_zero_notMem b20Mate
  have hlast := Prof.properPadded_last_notMem b20Mate
  obtain ⟨c3, -, c6, c18, t3, -, t6⟩ := b20Mate_cuts
  have c15 : IsCut (Prof.properPaddedInverse b20Mate) 15 := b20Mate_cut15
  have hw0 : 0 + (2 + 1) ≤ Prof.span b20Mate + 1 := by rw [hsp]; norm_num
  have hs1 : 1 * 3 + (2 + 1) ≤ Prof.span b20Mate + 1 := by rw [hsp]; norm_num
  have hs5 : 5 * 3 + (2 + 1) ≤ Prof.span b20Mate + 1 := by rw [hsp]; norm_num
  obtain ⟨⟨p1c, p1i⟩, ⟨p5c, p5i⟩, pk, pkc⟩ := b20Mate_plain_flags hw0 hs1 hs5
  obtain ⟨⟨q1c, q1i⟩, ⟨q5c, q5i⟩, qk, qkc⟩ := b20Mate_turned_flags hw0 hs1 hs5
  have hone : coeff 1 (jtSeries : LambdaField⟦X⟧) ≠ 0 := by
    rw [coeff_jtSeries_eq_letter]; exact letter_one_ne_zero
  have hzero : coeff 0 (jtSeries : LambdaField⟦X⟧) ≠ 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_jtSeries]; exact one_ne_zero
  have hL' := isPaddedInverse_antiT (H := jtSeries) hL
  have h0' : (0 : Fin (Prof.span b20Mate + 1)) ∉
      (Finset.univ.image (Prof.properRow b20Mate)).map Fin.revPerm.toEmbedding := by
    intro h
    obtain ⟨y, hy, hy0⟩ := Finset.mem_map.mp h
    have : y = Fin.last _ := by
      have := congrArg Fin.rev hy0
      simpa using this
    exact hlast (this ▸ hy)
  have e3 : Prof.span b20Mate + 1 - 3 = 18 := by rw [hsp]
  have e6 : Prof.span b20Mate + 1 - 6 = 15 := by rw [hsp]
  have e15 : Prof.span b20Mate + 1 - 15 = 6 := by rw [hsp]
  have e18 : Prof.span b20Mate + 1 - 18 = 3 := by rw [hsp]
  have t15 : IsCut (antiT (Prof.properPaddedInverse b20Mate)) 15 :=
    SkewRestorationClock.Cell.isCut_antiT_of _ (by rw [e15]; exact c6)
  have t18 : IsCut (antiT (Prof.properPaddedInverse b20Mate)) 18 :=
    SkewRestorationClock.Cell.isCut_antiT_of _ (by rw [e18]; exact c3)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact headDev_zero_of_added_seat hL h0 hs1 hw0 c3 (by simpa using c3)
      (by simpa using c6) 0 p1c p1i pk (fun c hc => by simpa using pkc c hc) (by simpa using hzero)
  · exact headDev_zero_of_added_seat hL h0 hs5 hw0 c3 (by simpa using c15)
      (by simpa using c18) 0 p5c p5i pk (fun c hc => by simpa using pkc c hc) (by simpa using hzero)
  · exact headDev_zero_of_added_seat hL' h0' hs1 hw0 t3 (by simpa using t3)
      (by simpa using t6) 1 q1c q1i qk (fun c hc => by simpa using qkc c hc) (by simpa using hone)
  · exact headDev_zero_of_added_seat hL' h0' hs5 hw0 t3 (by simpa using t15)
      (by simpa using t18) 1 q5c q5i qk (fun c hc => by simpa using qkc c hc) (by simpa using hone)

/-- **`EnterDeviationLower` at the thin heads of the `b20` mate**, both readings, at the windows
`3` and `15`. -/
theorem b20Mate_enterLower :
    (EnterDeviationLower (m := Prof.span b20Mate) (w := 2) (s := 1 * 3)
        (Prof.properPaddedInverse b20Mate) ∧
      EnterDeviationLower (m := Prof.span b20Mate) (w := 2) (s := 5 * 3)
        (Prof.properPaddedInverse b20Mate)) ∧
    (EnterDeviationLower (m := Prof.span b20Mate) (w := 2) (s := 1 * 3)
        (antiT (Prof.properPaddedInverse b20Mate)) ∧
      EnterDeviationLower (m := Prof.span b20Mate) (w := 2) (s := 5 * 3)
        (antiT (Prof.properPaddedInverse b20Mate))) := by
  have hsp : Prof.span b20Mate = 20 := b20Mate_span
  have hL := Prof.isPaddedInverse_properPaddedInverse b20Mate
  have h0 := Prof.properPadded_zero_notMem b20Mate
  have hlast := Prof.properPadded_last_notMem b20Mate
  obtain ⟨c3, -, -, -, t3, -, -⟩ := b20Mate_cuts
  have hw0 : 0 + (2 + 1) ≤ Prof.span b20Mate + 1 := by rw [hsp]; norm_num
  have hL' := isPaddedInverse_antiT (H := jtSeries) hL
  have h0' : (0 : Fin (Prof.span b20Mate + 1)) ∉
      (Finset.univ.image (Prof.properRow b20Mate)).map Fin.revPerm.toEmbedding := by
    intro h
    obtain ⟨y, hy, hy0⟩ := Finset.mem_map.mp h
    have : y = Fin.last _ := by
      have := congrArg Fin.rev hy0
      simpa using this
    exact hlast (this ▸ hy)
  obtain ⟨d1, d5, e1, e5⟩ := b20Mate_headDev
  exact ⟨⟨enterDeviationLower_of_headDev_zero hL h0 hw0 c3 d1,
      enterDeviationLower_of_headDev_zero hL h0 hw0 c3 d5⟩,
    ⟨enterDeviationLower_of_headDev_zero hL' h0' hw0 t3 e1,
      enterDeviationLower_of_headDev_zero hL' h0' hw0 t3 e5⟩⟩

/-- **The body of `NonribbonThinLower` at the chart `b20ChartP` and the mate `b20Mate`.** -/
theorem b20Mate_thinLowerAt :
    ∀ j, 1 ≤ j → j < 5 + 1 → ThinAt b20OuterP j →
      EnterDeviationLower (m := Prof.span b20Mate) (w := b20ChartP.ω.width) (s := j * 3)
          (Prof.properPaddedInverse b20Mate) ∧
        EnterDeviationLower (m := Prof.span b20Mate) (w := b20ChartP.ω.width)
          (s := (5 + 1 - j) * 3) (antiT (Prof.properPaddedInverse b20Mate)) := by
  intro j hj1 hjM hth
  rw [b20ChartP_width]
  obtain ⟨⟨a1, a5⟩, ⟨b1, b5⟩⟩ := b20Mate_enterLower
  rcases b20OuterP_thin_cases hj1 hjM hth with rfl | rfl
  · exact ⟨a1, b5⟩
  · exact ⟨a5, b1⟩

end SkewRestorationClock.Compensation