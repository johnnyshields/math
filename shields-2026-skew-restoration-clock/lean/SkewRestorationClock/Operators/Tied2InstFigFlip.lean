/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Operators.Tied2InstFigWit

/-!
# The inclusions at the figure chart (signature in the plain read), from produced hypotheses

`figure_witness_flip` proves the conclusion of `ribbonSelIncl_largestOnce_flip` at the figure chart
(`p = 3`, `w = 2`, `M = 2`, `t = 1`, mate equal to the source): the inclusions of the selection of the
window `0` in those of the internal head, in the plain and in the reflected reading.  The hypotheses
`hown`, `hoth`, `hlast` of the flip theorem, stated on the boards of the half-turn, are proved from the
instance: `hown` is `(R1)` of the half-turn (`uniqueCaps_of_data`), `hoth` is the equality of the selections of
the windows `[0, 2]` and `[3, 5]` of the half-turned board, `hlast` is `uniqueLastColumn_chart`.  The color `s`
and its data come from `hsrc0_at` on the figure chart.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock SkewRestorationClock.Ribbon
  SkewRestorationClock.Words

theorem figure_witness_flip :
    (∀ j, 1 ≤ j → j < 1 + 1 →
      ∀ (hwz : 0 + (figureChart.ω.width + 1) ≤ Prof.span figureProfile + 1)
        (hws : j * 3 + (figureChart.ω.width + 1) ≤ Prof.span figureProfile + 1),
        Incl figureChart.ω.width (j * 3) hwz hws (Finset.univ.image (Prof.properCol figureProfile))
          (Finset.univ.image (Prof.properRow figureProfile))) ∧
      (∀ j, 1 ≤ j → j < 1 + 1 →
        ∀ (hwz : 0 + (figureChart.ω.width + 1) ≤ Prof.span figureProfile + 1)
          (hws : (1 + 1 - j) * 3 + (figureChart.ω.width + 1) ≤ Prof.span figureProfile + 1),
        Incl figureChart.ω.width ((1 + 1 - j) * 3) hwz hws
          ((Finset.univ.image (Prof.properRow figureProfile)).map Fin.revPerm.toEmbedding)
          ((Finset.univ.image (Prof.properCol figureProfile)).map Fin.revPerm.toEmbedding)) := by
  classical
  obtain ⟨-, hnum1, -, hnum2, -⟩ := figure_numbers
  have hM' : span figureChart.D = 1 + 1 := by rw [hnum1]
  have ht : 1 < span figureChart.D := by rw [hnum1]; omega
  -- the figure chart: boards, color
  obtain ⟨CF, IF, CH, IH, hF, hH, h0F, h0H, hlF, hlH, -⟩ :=
    span_head_boards figureProfile figureProfile rfl rfl
  obtain ⟨eF, heF⟩ := exists_sorted_pairing (padded_card_eq hF)
  have hwF := padded_col_le_row hF eF heF
  have hF2 := (board_antiT hF h0F hlF).1
  have hm0 : Prof.span figureProfile = Prof.span figureProfile := rfl
  have hnosp : ∀ t, 1 ≤ t → t < span figureChart.D →
      blk (hm0 ▸ Prof.properPaddedInverse figureProfile) (t * 3) (t * 3)
        (figureChart.ω.width + 1) 0 (Fin.last figureChart.ω.width) = 0 ∧
      blk (antiT (hm0 ▸ Prof.properPaddedInverse figureProfile)) (t * 3) (t * 3)
        (figureChart.ω.width + 1) 0 (Fin.last figureChart.ω.width) = 0 := by
    intro t h1 h2
    have : t = 1 := by rw [hnum1] at h2; omega
    subst this
    exact figure_nosp _ hnum2
  have hLO : LargestOnce (Prof.properPaddedInverse figureProfile)
      (antiT (Prof.properPaddedInverse figureProfile)) (1 * 3) figureChart.ω.width := by
    rw [hnum2]; exact figure_largestOnce
  obtain ⟨d, hd0, hdw, hcar, hmax, hnot⟩ := hLO
  obtain ⟨s, hprime, hCS, hsrc0⟩ := hsrc0_at figureChart_isProperLegalOfPitch figureChart_isChartOf
    figureChart_isRibbon figureProfile figureProfile (-3, -3) figureChart_parent rfl rfl
    (by rw [hnum2]; omega) hnosp hF eF heF hwF le_rfl ht hd0 hcar hnot
  have hplain : 1 * 3 ∈ startsColor eF s := by
    have h := hsrc0 1 le_rfl ht
    unfold startInd at h
    simp only [add_zero] at h
    by_contra hn
    rw [if_neg hn] at h
    have h2 : 1 * 3 ∈ startsColor (turnPair eF) s := by
      by_contra h2
      rw [if_neg h2] at h
      norm_num at h
    obtain ⟨-, hrs⟩ := startsColor_readSig (turnPair_mono eF heF) (turnPair_weak eF hwF) hF2 hprime h2 hCS
    exact figure_noReadSig_turned d hd0 hrs
  -- the half-turn
  obtain ⟨hχ', hF'', hD', ⟨v', hFeq'⟩, hS', hwid, hspan⟩ := rot_chart_data
    figureChart_isProperLegalOfPitch figureChart_isChartOf figureChart_isRibbon figureProfile
    figureProfile (-3, -3) figureChart_parent rfl
  have hw2 : figureChart.rotate.ω.width = 2 := by rw [hwid, hnum2]
  have hM2 : span figureChart.rotate.D = 2 := by rw [hspan, hnum1]
  have hm' : Prof.span figureProfile.rotate = Prof.span figureProfile.rotate := rfl
  obtain ⟨CFr, IFr, CHr, IHr, hFr, hHr, h0Fr, h0Hr, hlFr, hlHr, -⟩ :=
    span_head_boards figureProfile.rotate figureProfile.rotate hS' hm'
  obtain ⟨eFr, heFr⟩ := exists_sorted_pairing (padded_card_eq hFr)
  have hwFr := padded_col_le_row hFr eFr heFr
  obtain ⟨eHr, heHr⟩ := exists_sorted_pairing (padded_card_eq hHr)
  have hwHr := padded_col_le_row hHr eHr heHr
  have hP : startsColor eFr s = startsColor (turnPair eF) s :=
    startsColor_flags_eq (SkewRestorationClock.Domino.span_rotate_eq figureProfile) heFr hwFr
      (turnPair_mono eF heF) (turnPair_weak eF hwF) hprime
      (rot_flags figureProfile hF h0F hlF hFr eF eFr)
  have hT : startsColor (turnPair eFr) s = startsColor eF s :=
    startsColor_flags_eq (SkewRestorationClock.Domino.span_rotate_eq figureProfile)
      (turnPair_mono eFr heFr) (turnPair_weak eFr hwFr) heF hwF hprime
      (rot_flags_turn figureProfile hF h0F hlF hFr eF eFr)
  have hsrc0' : ∀ j, 1 ≤ j → j < span figureChart.rotate.D →
      startInd (startsColor eFr s) 3 j 0 + startInd (startsColor (turnPair eFr) s) 3 j 0 = 1 := by
    intro j h1 h2
    rw [hP, hT, add_comm]
    exact hsrc0 j h1 (by rw [hM2] at h2; rw [hnum1]; exact h2)
  have hor' : 1 * 3 ∉ startsColor eFr s := by
    rw [hP]
    intro h
    have := hsrc0 1 le_rfl ht
    unfold startInd at this
    simp only [add_zero, hplain, h, ite_true] at this
    norm_num at this
  have hnosp' : ∀ t, 1 ≤ t → t < span figureChart.rotate.D →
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
  have hdw' : d ≤ figureChart.rotate.ω.width := by rw [hw2, ← hnum2]; exact hdw
  have hmax' : ∀ d', d < d' → d' ≤ figureChart.rotate.ω.width →
      ¬ ReadSig (Prof.properPaddedInverse figureProfile.rotate) (1 * 3) d' ∧
        ¬ ReadSig (antiT (Prof.properPaddedInverse figureProfile.rotate)) (1 * 3) d' := by
    intro d' h1 h2
    rw [hw2, ← hnum2] at h2
    rw [readSig_rot, readSig_rot_anti]
    exact ⟨(hmax d' h1 h2).2, (hmax d' h1 h2).1⟩
  have hcar' : ReadSig (Prof.properPaddedInverse figureProfile.rotate) (1 * 3) d ∨
      ReadSig (antiT (Prof.properPaddedInverse figureProfile.rotate)) (1 * 3) d := by
    rcases hcar with h | h
    · exact Or.inr ((readSig_rot_anti figureProfile _ _).mpr h)
    · exact Or.inl ((readSig_rot figureProfile _ _).mpr h)
  have hnot' : ¬ (ReadSig (Prof.properPaddedInverse figureProfile.rotate) (1 * 3) d ∧
      ReadSig (antiT (Prof.properPaddedInverse figureProfile.rotate)) (1 * 3) d ∧
      blk (Prof.properPaddedInverse figureProfile.rotate) (1 * 3) (1 * 3) (d + 1) 0 (Fin.last d) =
        blk (antiT (Prof.properPaddedInverse figureProfile.rotate)) (1 * 3) (1 * 3) (d + 1) 0
          (Fin.last d)) := by
    rintro ⟨h1, h2, h3⟩
    apply hnot
    refine ⟨(readSig_rot_anti figureProfile _ _).mp h2, (readSig_rot figureProfile _ _).mp h1, ?_⟩
    rw [blk_rot, blk_rot_anti] at h3
    exact h3.symm
  have ht' : 1 < span figureChart.rotate.D := by rw [hM2]; omega
  have hw0' : 0 < figureChart.rotate.ω.width := by rw [hw2]; omega
  have hF2r := (board_antiT hFr h0Fr hlFr).1
  have c3 := four_cuts_of_heights figureProfile.rotate figureProfile.rotate rfl rfl (q := 3)
    (by omega) (by rw [figureRot_span]; omega) (by decide +kernel)
    (by rw [figureRot_span]; decide +kernel)
  have c6 := four_cuts_of_heights figureProfile.rotate figureProfile.rotate rfl rfl (q := 6)
    (by omega) (by rw [figureRot_span]; omega) (by decide +kernel)
    (by rw [figureRot_span]; decide +kernel)
  have hFne' := hFne_of_cases heFr hwFr (turnPair_mono eFr heFr) (turnPair_weak eFr hwFr) hFr hF2r
    (by simpa using c3.1.1) (by rw [hw2]; simpa using c6.1.1) (by simpa using c3.1.2)
    (by rw [hw2]; simpa using c6.1.2) hd0 hdw' hcar' hmax' hnot'
  obtain ⟨-, hrowS', -⟩ := unique_end_loss_of_data hχ' hF'' hD' figureProfile.rotate
    figureProfile.rotate v' hFeq' hS' hm' hw0' hnosp' hFr hHr eFr eHr heFr hwFr heHr hwHr le_rfl ht'
    hprime hd0 hdw' hCS hmax' hsrc0'
  obtain ⟨hR1, -, -⟩ := uniqueCaps_of_data hχ' hF'' hD' figureProfile.rotate figureProfile.rotate v'
    hFeq' hS' hm' hw0' hnosp' hFr eFr heFr hwFr le_rfl ht' hprime hd0 hCS hrowS' hmax' hsrc0' hor'
  have hlast' := uniqueLastColumn_chart hχ' hF'' hD' figureProfile.rotate figureProfile.rotate v'
    hFeq' hS' hm' hw0' hnosp' hFr hHr eFr eHr heFr hwFr heHr hwHr le_rfl ht' hd0 hdw' hrowS' hFne'
  obtain ⟨hcC, hcI⟩ := padded_sel_unique hFr
    (Prof.isPaddedInverse_properPaddedInverse figureProfile.rotate)
  obtain ⟨e1, e2⟩ := padded_sel_unique hFr hHr
  subst e1 e2
  have hown : figureChart.ω.width - d ∈ startsColor eHr s := by
    have hPH : startsColor eFr s = startsColor eHr s :=
      startsColor_flags_eq rfl heFr hwFr heHr hwHr hprime rfl
    rw [← hPH]
    rw [hwid] at hR1
    exact hR1
  have hnC : natSet CFr = {1, 4, 7} := by rw [hcC, natSet_image_properCol, figureRot_natC]
  have hnI : natSet IFr = {2, 5, 7} := by rw [hcI, natSet_image_properRow, figureRot_natR]
  have hoth : ∀ t', 1 ≤ t' → t' < span figureChart.D → ∀ E : PoleExp, (E.b : ℕ) = d →
      ¬ Associated E.s s → ∀ l, l ≤ figureChart.ω.width →
        startInd (startsColor eHr E.s) 3 t' l = startInd (startsColor eHr E.s) 3 0 l := by
    intro t' h1 h2 E hE hass l hl
    have : t' = 1 := by rw [hnum1] at h2; omega
    subst this
    have hl2 : l ≤ figureChart.rotate.ω.width := by rw [hw2, ← hnum2]; exact hl
    have hw : 1 * 3 + (figureChart.rotate.ω.width + 1) ≤ Prof.span figureProfile.rotate + 1 := by
      rw [hw2, figureRot_span]; omega
    have hw0 : 0 * 3 + (figureChart.rotate.ω.width + 1) ≤ Prof.span figureProfile.rotate + 1 := by
      rw [hw2, figureRot_span]; omega
    have hsel : ∀ S : Finset (Fin (Prof.span figureProfile.rotate + 1)),
        (∀ x : Fin (figureChart.rotate.ω.width + 1),
          (1 * 3 + (x : ℕ) ∈ natSet S ↔ 0 * 3 + (x : ℕ) ∈ natSet S)) →
        winSel (1 * 3) figureChart.rotate.ω.width hw S =
          winSel (0 * 3) figureChart.rotate.ω.width hw0 S := by
      intro S hS
      ext x
      rw [mem_winSel_iff, mem_winSel_iff]
      exact hS x
    have hC := hsel CFr (fun x => by
      have hx : (x : ℕ) < 3 := by have := x.2; omega
      rw [hnC]
      generalize (x : ℕ) = k at hx ⊢
      interval_cases k <;> decide)
    have hI := hsel IFr (fun x => by
      have hx : (x : ℕ) < 3 := by have := x.2; omega
      rw [hnI]
      generalize (x : ℕ) = k at hx ⊢
      interval_cases k <;> decide)
    have := startsColor_shift_y heHr hwHr hHr hw hw0 (by simpa using figureRot_cut3)
      (by rw [hw2]; simpa using figureRot_cut6) (isCut_zero _ |> fun h => by simpa using h)
      (by rw [hw2]; simpa using figureRot_cut3) hC hI E.s hl2
    simp only [startInd]
    exact if_congr this rfl rfl
  have hlast : ∀ t', 1 ≤ t' → t' < span figureChart.D →
      UniqueLastColumn ((rotHm figureProfile figureProfile rfl) ▸
        Prof.properPaddedInverse figureProfile.rotate) figureChart.ω.width (t' * 3) d := by
    intro t' h1 h2
    have := hlast' t' h1 (by rw [hM2]; rw [hnum1] at h2; exact h2)
    rw [hwid] at this
    exact this
  have key := ribbonSelIncl_largestOnce_flip (χ := figureChart) (p := 3) figureChart_isProperLegalOfPitch
    figureChart_isChartOf figureChart_isRibbon figureProfile figureProfile (-3, -3) figureChart_parent
    rfl rfl (by rw [hnum2]; omega) hM' (by rw [hnum2, figureProfile_span]; omega) hnosp hF eF heF hwF
    le_rfl ht hprime hd0 hdw hCS hmax hsrc0 hplain hFr hHr eFr eHr heFr hwFr heHr hwHr hown hoth hlast
  exact ⟨fun j h1 h2 hwz hws => key.1 j h1 h2 hws, fun j h1 h2 hwz hws => key.2 j h1 h2 hws⟩

end SkewRestorationClock.Operators
