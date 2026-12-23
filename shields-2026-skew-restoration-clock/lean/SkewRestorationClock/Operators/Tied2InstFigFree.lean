/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Operators.Tied2CasesFree
import SkewRestorationClock.Operators.Tied2InstFigFlip

/-!
# The figure witnesses through the owner-free chain

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`): `figure_witness_rot_free` is `figure_witness_rot` through `incl_all_of_data_free`, and
`figure_witness_flip_free` is `figure_witness_flip` through `ribbonSelIncl_largestOnce_flip_free`.  The
inputs `hown`, `hoth`, `hlast` are not needed; the one-read input is `figure_noReadSig_turned`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock SkewRestorationClock.Ribbon
  SkewRestorationClock.Words

/-- **The inclusions at the half-turn of the figure chart, from produced hypotheses.** -/
theorem figure_witness_rot_free :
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
  have hnot1 : ¬ (ReadSig (Prof.properPaddedInverse figureProfile.rotate) (1 * 3) d ∧
      ReadSig (antiT (Prof.properPaddedInverse figureProfile.rotate)) (1 * 3) d) :=
    fun h => figure_noReadSig_turned d hd0 ((readSig_rot figureProfile _ _).mp h.1)
  have key := incl_all_of_data_free (χ := figureChart.rotate) (p := 3) hχ' hF'' hD'
    figureProfile.rotate figureProfile.rotate v' hFeq' hS' hm' (by rw [hw2]; omega) hnosp hF hH eF eH
    heF hwF heH hwH ht1 ht hprime hd0 hdw hCS hmax hsrc0 hFne hnot1 hor
  exact ⟨CH, IH, hH, fun hws => key 1 le_rfl ht hws⟩

theorem figure_witness_flip_free :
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
  have hnot1 : ¬ (ReadSig (Prof.properPaddedInverse figureProfile) (1 * 3) d ∧
      ReadSig (antiT (Prof.properPaddedInverse figureProfile)) (1 * 3) d) :=
    fun h => figure_noReadSig_turned d hd0 h.2
  have c3 := four_cuts_of_heights figureProfile figureProfile rfl rfl (q := 3)
    (by omega) (by rw [figureProfile_span]; omega) (by decide +kernel)
    (by rw [figureProfile_span]; decide +kernel)
  have c6 := four_cuts_of_heights figureProfile figureProfile rfl rfl (q := 6)
    (by omega) (by rw [figureProfile_span]; omega) (by decide +kernel)
    (by rw [figureProfile_span]; decide +kernel)
  have hFne := hFne_of_cases heF hwF (turnPair_mono eF heF) (turnPair_weak eF hwF) hF hF2
    (by simpa using c3.1.1) (by rw [hnum2]; simpa using c6.1.1) (by simpa using c3.1.2)
    (by rw [hnum2]; simpa using c6.1.2) hd0 hdw hcar hmax hnot
  have key := ribbonSelIncl_largestOnce_flip_free (χ := figureChart) (p := 3) figureChart_isProperLegalOfPitch
    figureChart_isChartOf figureChart_isRibbon figureProfile figureProfile (-3, -3) figureChart_parent
    rfl rfl (by rw [hnum2]; omega) hM' (by rw [hnum2, figureProfile_span]; omega) hnosp hF eF heF hwF
    le_rfl ht hprime hd0 hdw hCS hmax hsrc0 hnot1 hplain hFne hFr hHr eFr eHr heFr hwFr heHr hwHr
  exact ⟨fun j h1 h2 hwz hws => key.1 j h1 h2 hws, fun j h1 h2 hwz hws => key.2 j h1 h2 hws⟩

end SkewRestorationClock.Operators
