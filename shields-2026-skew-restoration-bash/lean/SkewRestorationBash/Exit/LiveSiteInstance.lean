/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.AllEastInstance
import SkewRestorationBash.Exit.LiveSiteExitUnconditional

/-!
# A concrete live-site chart

The mark is the one of `AllEastInstance` (case (a), period `3`, width `2`, `s = 1`, `t = 0`).  The
outer is a column of three cells, a ribbon of span `3` whose two interior coarse bits are live and
equal in both readings, so the chart is nonasymmetric and has a live site.  The parent has span `11`
and `16` cells.  Its closed words at positions `1`, `2` and `5` contradict each of the three
width-one word patterns, exactly as for the all-east parent, so the chart is source-minimal, and
every binder of the live-site exit instantiates on it with the parent as its own mate.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing MarkedInner

/-- The outer: a column of three cells. -/
def liveD : Diagram := {(0, 0), (-1, 0), (-2, 0)}

theorem liveD_connected : IsConnectedSkew liveD := by decide
theorem liveD_span : span liveD = 3 := by decide +kernel
theorem liveD_card : liveD.card = 3 := by decide +kernel
theorem liveD_interior : SkewRibbonPeriod.interior liveD = ∅ := by
  unfold SkewRibbonPeriod.interior; decide +kernel

/-- The parent. -/
def liveF : Diagram := allEastMark.compose liveD

theorem liveF_eq : liveF = {(-1, 0), (-1, 1), (-1, 2), (0, 0), (0, 1), (-3, 1), (-3, 2), (-3, 3),
    (-2, 1), (-2, 2), (-6, 4), (-5, 2), (-5, 3), (-5, 4), (-4, 2), (-4, 3)} := by
  unfold liveF; decide +kernel

theorem liveF_connected : IsConnectedSkew liveF := by rw [liveF_eq]; decide
theorem liveF_span : span liveF = 11 := by rw [liveF_eq]; decide +kernel

theorem liveF_Xw_one : Xw liveF 1 = 0 := by rw [liveF_eq]; decide +kernel
theorem liveF_Xw_two : Xw liveF 2 = 1 := by rw [liveF_eq]; decide +kernel
theorem liveF_Xw_five : Xw liveF 5 = 1 := by rw [liveF_eq]; decide +kernel
theorem liveF_Yw_two : Yw liveF 2 = 0 := by rw [liveF_eq]; decide +kernel
theorem liveF_Yw_five : Yw liveF 5 = 0 := by rw [liveF_eq]; decide +kernel

def liveChart : Chart := ⟨liveD, allEastMark⟩

theorem liveChart_parent : liveChart.parent = liveF := rfl

theorem liveChart_properLegal : liveChart.IsProperLegal := by
  refine ⟨liveD_connected, ?_, ?_, allEastMark_legal⟩
  · change 2 ≤ liveD.card; rw [liveD_card]; norm_num
  · change 2 ≤ allEastMark.E.card
    unfold allEastMark; decide +kernel

theorem liveChart_isChartOf : liveChart.IsChartOf liveF := ⟨0, by
  rw [SkewGluing.translate_zero]; rfl⟩

/-- **The live-site chart is source-minimal.** -/
theorem liveChart_isSourceMinimal : liveChart.IsSourceMinimal liveF := by
  refine ⟨liveChart_properLegal, liveChart_isChartOf, fun χ' h' hc' => ?_⟩
  have hs1 := liveChart_properLegal.score_eq liveChart_isChartOf
  have hs2 := h'.score_eq hc'
  have hper : liveChart.period.toNat = 3 := by
    have : liveChart.period = 3 := allEastMark_period
    rw [this]; rfl
  rw [hs1, hs2, liveF_span, hper]
  by_contra hlt
  rw [not_le, score_lt_iff] at hlt
  have h2 := h'.two_le_period
  have h9 := h'.two_mul_period_le hc'
  rw [liveF_span] at h9
  have hwid : χ'.ω.width = 11 % χ'.period.toNat := by
    have := hs2
    unfold Chart.score SkewGluing.score at this
    rw [toLex_inj, Prod.mk.injEq] at this
    exact this.1
  have hk := chart_width_one_words h' hc'
  generalize hp : χ'.period.toNat = p at h2 h9 hlt hwid hk
  have h5 : p ≤ 5 := by omega
  interval_cases p
  · have := hk hwid
    simp [liveF_Xw_one, liveF_Xw_two, liveF_Yw_two] at this
  · omega
  · omega
  · have := hk hwid
    simp [liveF_Xw_one, liveF_Xw_five, liveF_Yw_five] at this

theorem liveD_Xw_one : Xw liveD 1 = 1 := by decide +kernel
theorem liveD_Xw_two : Xw liveD 2 = 1 := by decide +kernel
theorem liveD_rot_Xw_one : Xw (rotate liveD) 1 = 1 := by decide +kernel
theorem liveD_rot_Xw_two : Xw (rotate liveD) 2 = 1 := by decide +kernel

/-- Every reflected pair of interior coarse steps agrees. -/
theorem liveChart_not_asymmetric : ¬ OneTailAsymmetric liveChart := by
  rintro ⟨j, hj, hjM, hne⟩
  have h3 : span liveChart.D = 3 := liveD_span
  rw [h3] at hjM
  have : j = 1 ∨ j = 2 := by omega
  rcases this with rfl | rfl
  · apply hne
    unfold ordinarySourceLiveBit
    change decide (Xw liveD ((1 : ℕ) : ℤ) = 1) = decide (Xw (rotate liveD) ((1 : ℕ) : ℤ) = 1)
    rw [Nat.cast_one, liveD_Xw_one, liveD_rot_Xw_one]
  · apply hne
    unfold ordinarySourceLiveBit
    change decide (Xw liveD ((2 : ℕ) : ℤ) = 1) = decide (Xw (rotate liveD) ((2 : ℕ) : ℤ) = 1)
    rw [Nat.cast_ofNat, liveD_Xw_two, liveD_rot_Xw_two]

/-- The first interior step is live. -/
theorem liveChart_liveSite : OneTailLiveSite liveChart := by
  refine ⟨1, Nat.one_pos, by change 1 < span liveD; rw [liveD_span]; omega, ?_⟩
  unfold ordinarySourceLiveBit
  change decide (Xw liveD ((1 : ℕ) : ℤ) = 1) = true
  rw [Nat.cast_one, liveD_Xw_one]; decide

/-- The mark is ordinary with one tail. -/
theorem liveChart_ordinaryOneTail : liveChart.ω.IsOrdinaryOneTail := by
  obtain ⟨s, hph, hshort⟩ := allEastMark_phases
  exact (isOrdinaryOneTail_iff_phases hph).mpr
    ⟨isOrdinary_iff_case.mpr (Or.inl rfl), Or.inl ⟨hshort, rfl⟩⟩

/-- **The live-site exit on the concrete chart**, with the parent as its own mate.  Every binder of
`RibbonOrdinaryOneTailLiveSiteExit` instantiates, so the hypothesis set is satisfiable. -/
theorem liveSite_witness : ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf liveF :=
  ribbonOrdinaryOneTailLiveSiteExit_unconditional liveF liveF liveChart liveChart_isSourceMinimal
    liveF_connected rfl liveD_interior (by unfold liveChart allEastMark; decide +kernel)
    liveChart_ordinaryOneTail liveChart_not_asymmetric liveChart_liveSite

end SkewRestorationBash
