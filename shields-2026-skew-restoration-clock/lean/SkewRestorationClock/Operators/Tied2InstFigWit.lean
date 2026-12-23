/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Operators.Tied2InstFigRot
import SkewRestorationClock.Operators.Tied2LastColFinal
import SkewRestorationClock.Operators.Tied2CapDerive

/-!
# The inclusions at the half-turn of the figure chart, from produced hypotheses

At the half-turn of the figure chart (`figureChart.rotate`, profile `figureProfile.rotate`, mate equal to
the source, `p = 3`, `w = 2`, `M = 2`, `t = 1`) the largest signature of span `d = 1` is in the turned read.
`figure_witness_rot` proves the conclusion of the branch (`incl_all_of_data_nolast`) from hypotheses that the
instance produces:

* the chart facts (`rot_chart_data`), `hnosp`, `LargestOnce` (`figure_nosp`, `figure_largestOnce`, transported
  by the half-turn casts);
* the color `s`, `ColorSpan s 1` and `hsrc0` (`hsrc0_at`);
* `hFne`: the `(0, 1)` entry of the turned source is `0`, that of the plain source is nonzero;
* `hor`: a start of `s` at `t p` of the plain read would be an initial signature of that read, which has none;
* `hown`: `(R1)`, derived by `uniqueCaps_of_data`, for the selection of the source, which has the flags of
  the mate;
* `hoth`: the windows `[0, 2]` and `[3, 5]` of the board have equal selections, so their starts agree for every
  color (`startsColor_shift_y`);
* `UniqueLastColumn`: derived (`uniqueLastColumn_chart`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock SkewRestorationClock.Ribbon
  SkewRestorationClock.Words

/-- The turned figure board has no initial signature at the head `t = 1`. -/
theorem figure_noReadSig_turned (d' : ℕ) (hd' : 0 < d') :
    ¬ ReadSig (antiT (Prof.properPaddedInverse figureProfile)) (1 * 3) d' := by
  intro h
  apply h.2
  have := figure_turned_row3 (3 + d')
  simpa [blk, Fin.last] using this

theorem figureRot_heights_ok :
    heightB figureProfile.rotate.cells 2 = 1 ∧ heightB figureProfile.rotate.cells 5 = 1 := by
  constructor <;> decide +kernel

/-- **The inclusions at the half-turn of the figure chart, from produced hypotheses.** -/
theorem figure_witness_rot :
    ∃ CH IH : Finset (Fin (Prof.span figureProfile.rotate + 1)),
      IsPaddedInverse (mulMat (Prof.span figureProfile.rotate) jtSeries)
        (Prof.properPaddedInverse figureProfile.rotate) CH IH ∧
      ∀ hws : 1 * 3 + (figureChart.rotate.ω.width + 1) ≤ Prof.span figureProfile.rotate + 1,
        Incl figureChart.rotate.ω.width (1 * 3) (by omega) hws CH IH ∧
          Incl figureChart.rotate.ω.width (1 * 3) (by omega) hws (IH.map Fin.revPerm.toEmbedding)
            (CH.map Fin.revPerm.toEmbedding) := by
  classical
  obtain ⟨-, hnum1, -, hnum2, -⟩ := figure_numbers
  obtain ⟨hχ', hF'', hD', ⟨v', hFeq'⟩, hS', hwid, hspan⟩ := rot_chart_data
    figureChart_isProperLegalOfPitch figureChart_isChartOf figureChart_isRibbon figureProfile
    figureProfile (-3, -3) figureChart_parent rfl
  have hw2 : figureChart.rotate.ω.width = 2 := by rw [hwid, hnum2]
  have hM2 : span figureChart.rotate.D = 2 := by rw [hspan, hnum1]
  have hm' : Prof.span figureProfile.rotate = Prof.span figureProfile.rotate := rfl
  obtain ⟨CF, IF, CH, IH, hF, hH, h0F, h0H, hlF, hlH, -⟩ :=
    span_head_boards figureProfile.rotate figureProfile.rotate hS' hm'
  obtain ⟨eF, heF⟩ := exists_sorted_pairing (padded_card_eq hF)
  have hwF := padded_col_le_row hF eF heF
  obtain ⟨eH, heH⟩ := exists_sorted_pairing (padded_card_eq hH)
  have hwH := padded_col_le_row hH eH heH
  have hnosp : ∀ t, 1 ≤ t → t < span figureChart.rotate.D →
      blk (hm' ▸ Prof.properPaddedInverse figureProfile.rotate) (t * 3) (t * 3)
        (figureChart.rotate.ω.width + 1) 0 (Fin.last figureChart.rotate.ω.width) = 0 ∧
      blk (antiT (hm' ▸ Prof.properPaddedInverse figureProfile.rotate)) (t * 3) (t * 3)
        (figureChart.rotate.ω.width + 1) 0 (Fin.last figureChart.rotate.ω.width) = 0 := by
    intro t h1 h2
    have : t = 1 := by rw [hM2] at h2; omega
    subst this
    have h := figure_nosp figureChart.rotate.ω.width hw2
    simp only [] at h ⊢
    rw [blk_rot, blk_rot_anti]
    exact ⟨h.2, h.1⟩
  have hLO : LargestOnce (Prof.properPaddedInverse figureProfile.rotate)
      (antiT (Prof.properPaddedInverse figureProfile.rotate)) (1 * 3) figureChart.rotate.ω.width := by
    rw [hw2]
    obtain ⟨d0, hd01, hd02, hcar, hmax, hnot⟩ := figure_largestOnce
    refine ⟨d0, hd01, hd02, ?_, ?_, ?_⟩
    · rcases hcar with h | h
      · exact Or.inr ((readSig_rot_anti figureProfile _ _).mpr h)
      · exact Or.inl ((readSig_rot figureProfile _ _).mpr h)
    · intro d' h1 h2
      exact ⟨fun h => (hmax d' h1 h2).2 ((readSig_rot figureProfile _ _).mp h),
        fun h => (hmax d' h1 h2).1 ((readSig_rot_anti figureProfile _ _).mp h)⟩
    · rintro ⟨h1, h2, h3⟩
      apply hnot
      refine ⟨(readSig_rot_anti figureProfile _ _).mp h2, (readSig_rot figureProfile _ _).mp h1, ?_⟩
      rw [blk_rot, blk_rot_anti] at h3
      exact h3.symm
  obtain ⟨d, hd0, hdw, hcar, hmax, hnot⟩ := hLO
  have ht1 : 1 ≤ 1 := le_rfl
  have ht : 1 < span figureChart.rotate.D := by rw [hM2]; omega
  obtain ⟨s, hprime, hCS, hsrc0⟩ := hsrc0_at hχ' hF'' hD' figureProfile.rotate figureProfile.rotate v'
    hFeq' hS' hm' (by rw [hw2]; omega) hnosp hF eF heF hwF ht1 ht hd0 hcar hnot
  -- the four boards have cuts at `3` and `6`
  have c3 := four_cuts_of_heights figureProfile.rotate figureProfile.rotate rfl rfl (q := 3)
    (by omega) (by rw [figureRot_span]; omega) (by decide +kernel)
    (by rw [figureRot_span]; decide +kernel)
  have c6 := four_cuts_of_heights figureProfile.rotate figureProfile.rotate rfl rfl (q := 6)
    (by omega) (by rw [figureRot_span]; omega) (by decide +kernel)
    (by rw [figureRot_span]; decide +kernel)
  have hF2 := (board_antiT hF h0F hlF).1
  have hFne := hFne_of_cases heF hwF (turnPair_mono eF heF) (turnPair_weak eF hwF) hF hF2
    (by simpa using c3.1.1) (by rw [hw2]; simpa using c6.1.1) (by simpa using c3.1.2)
    (by rw [hw2]; simpa using c6.1.2) hd0 hdw hcar hmax hnot
  have hor : 1 * 3 ∉ startsColor eF s := by
    intro h
    obtain ⟨-, hrs⟩ := startsColor_readSig heF hwF hF hprime h hCS
    exact figure_noReadSig_turned d hd0 ((readSig_rot figureProfile _ _).mp hrs)
  obtain ⟨-, hrowS, -⟩ := unique_end_loss_of_data hχ' hF'' hD' figureProfile.rotate figureProfile.rotate
    v' hFeq' hS' hm' (by rw [hw2]; omega) hnosp hF hH eF eH heF hwF heH hwH ht1 ht hprime hd0 hdw hCS
    hmax hsrc0
  obtain ⟨hR1, -, -⟩ := uniqueCaps_of_data hχ' hF'' hD' figureProfile.rotate figureProfile.rotate v'
    hFeq' hS' hm' (by rw [hw2]; omega) hnosp hF eF heF hwF ht1 ht hprime hd0 hCS hrowS hmax hsrc0 hor
  obtain ⟨e1, e2⟩ := padded_sel_unique hF hH
  subst e1 e2
  have hown : figureChart.rotate.ω.width - d ∈ startsColor eH s := by
    have hP : startsColor eF s = startsColor eH s :=
      startsColor_flags_eq rfl heF hwF heH hwH hprime rfl
    rw [← hP]; exact hR1
  obtain ⟨hcC, hcI⟩ := padded_sel_unique hF (Prof.isPaddedInverse_properPaddedInverse figureProfile.rotate)
  have hnC : natSet CF = {1, 4, 7} := by rw [hcC, natSet_image_properCol, figureRot_natC]
  have hnI : natSet IF = {2, 5, 7} := by rw [hcI, natSet_image_properRow, figureRot_natR]
  have hoth : ∀ t', 1 ≤ t' → t' < span figureChart.rotate.D → ∀ E : PoleExp, (E.b : ℕ) = d →
      ¬ Associated E.s s → ∀ l, l ≤ figureChart.rotate.ω.width →
        startInd (startsColor eH E.s) 3 t' l = startInd (startsColor eH E.s) 3 0 l := by
    intro t' h1 h2 E hE hass l hl
    have : t' = 1 := by rw [hM2] at h2; omega
    subst this
    have hw : 1 * 3 + (figureChart.rotate.ω.width + 1) ≤ Prof.span figureProfile.rotate + 1 := by
      rw [hw2, figureRot_span]; omega
    have hw0 : 0 * 3 + (figureChart.rotate.ω.width + 1) ≤ Prof.span figureProfile.rotate + 1 := by
      rw [hw2, figureRot_span]; omega
    have hsel : ∀ S : Finset (Fin (Prof.span figureProfile.rotate + 1)),
        (∀ x : Fin (figureChart.rotate.ω.width + 1), (1 * 3 + (x : ℕ) ∈ natSet S ↔ 0 * 3 + (x : ℕ) ∈ natSet S)) →
        winSel (1 * 3) figureChart.rotate.ω.width hw S =
          winSel (0 * 3) figureChart.rotate.ω.width hw0 S := by
      intro S hS
      ext x
      rw [mem_winSel_iff, mem_winSel_iff]
      exact hS x
    have hC := hsel CF (fun x => by
      have hx : (x : ℕ) < 3 := by have := x.2; omega
      rw [hnC]
      generalize (x : ℕ) = k at hx ⊢
      interval_cases k <;> decide)
    have hI := hsel IF (fun x => by
      have hx : (x : ℕ) < 3 := by have := x.2; omega
      rw [hnI]
      generalize (x : ℕ) = k at hx ⊢
      interval_cases k <;> decide)
    have := startsColor_shift_y heH hwH hH hw hw0 (by simpa using figureRot_cut3)
      (by rw [hw2]; simpa using figureRot_cut6) (isCut_zero _ |> fun h => by simpa using h)
      (by rw [hw2]; simpa using figureRot_cut3) hC hI E.s hl
    simp only [startInd]
    exact if_congr this rfl rfl
  have key := incl_all_of_data_nolast (χ := figureChart.rotate) (p := 3) hχ' hF'' hD'
    figureProfile.rotate figureProfile.rotate v' hFeq' hS' hm' (by rw [hw2]; omega) hnosp hF hH eF eH
    heF hwF heH hwH ht1 ht hprime hd0 hdw hCS hmax hsrc0 hFne hor hown hoth
  exact ⟨CF, IF, hH, fun hws => key 1 le_rfl ht hws⟩

end SkewRestorationClock.Operators
