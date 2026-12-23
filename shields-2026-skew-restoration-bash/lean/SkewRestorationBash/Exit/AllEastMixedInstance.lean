/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.AllEastInstance
import SkewRestorationBash.Exit.MixedCapMoveInputs
import SkewRestorationBash.Exit.RibbonOrdinaryAsymFlagWords

/-!
# A concrete all-east case-(c) chart

The mark has period `3`, width `2`, case (c), `s = 2`, `t = 1`; the outer is the one-row ribbon of
`allEastD`.  The parent has span `11`.  The chart is source-minimal by the same word argument as the
case-(a) chart (`chart_width_one_words`), and every binder of `mixed_c_cap_move_inputs` instantiates
on it, including the turned-band stationarity `hstat`, which holds because the turned windows at
the two pins have the same closed words (`oneTailBand_eq_of_words`).

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing MarkedInner

/-- The mark: case (c), period `3`, width `2`, `s = 2`, `t = 1`. -/
def allEastMixedMark : MarkedInner where
  E := {(-1, 2), (-1, 3), (0, 0), (0, 1), (0, 2), (0, 3)}
  W := {(0, 0), (0, 1)}
  v := (-1, 2)
  case := .c

theorem allEastMixedMark_legal : allEastMixedMark.IsLegal := by decide

/-- The parent, with the outer `allEastD` of the all-east chart. -/
def allEastMixedF : Diagram := allEastMixedMark.compose allEastD

theorem allEastMixedF_eq : allEastMixedF = {(0, 0), (0, 1), (0, 2), (0, 3), (-1, 2), (-1, 3),
    (-1, 4), (-1, 5), (-3, 6), (-3, 7), (-2, 4), (-2, 5), (-2, 6), (-2, 7)} := by
  unfold allEastMixedF; decide +kernel

theorem allEastMixedF_connected : IsConnectedSkew allEastMixedF := by
  rw [allEastMixedF_eq]; decide
theorem allEastMixedF_span : span allEastMixedF = 11 := by rw [allEastMixedF_eq]; decide +kernel

theorem allEastMixedF_Xw_one : Xw allEastMixedF 1 = 0 := by rw [allEastMixedF_eq]; decide +kernel
theorem allEastMixedF_Xw_two : Xw allEastMixedF 2 = 0 := by rw [allEastMixedF_eq]; decide +kernel
theorem allEastMixedF_Xw_four : Xw allEastMixedF 4 = 1 := by rw [allEastMixedF_eq]; decide +kernel
theorem allEastMixedF_Xw_five : Xw allEastMixedF 5 = 0 := by rw [allEastMixedF_eq]; decide +kernel
theorem allEastMixedF_Xw_ten : Xw allEastMixedF 10 = 1 := by rw [allEastMixedF_eq]; decide +kernel
theorem allEastMixedF_Yw_two : Yw allEastMixedF 2 = 0 := by rw [allEastMixedF_eq]; decide +kernel
theorem allEastMixedF_Yw_five : Yw allEastMixedF 5 = 0 := by rw [allEastMixedF_eq]; decide +kernel

def allEastMixedChart : Chart := ⟨allEastD, allEastMixedMark⟩

theorem allEastMixedChart_properLegal : allEastMixedChart.IsProperLegal := by
  refine ⟨allEastD_connected, ?_, ?_, allEastMixedMark_legal⟩
  · change 2 ≤ allEastD.card; rw [allEastD_card]; norm_num
  · change 2 ≤ allEastMixedMark.E.card
    unfold allEastMixedMark; decide +kernel

theorem allEastMixedChart_isChartOf : allEastMixedChart.IsChartOf allEastMixedF := ⟨0, by
  rw [SkewGluing.translate_zero]; rfl⟩

theorem allEastMixedMark_period : allEastMixedMark.period = 3 := by decide +kernel
theorem allEastMixedMark_width : allEastMixedMark.width = 2 := by decide +kernel

/-- **The all-east case-(c) chart is source-minimal**, by the same word argument as the case-(a)
chart: the competing periods are 2 and 5, both of width 1, and the words of the parent at
positions `1`, `2`, `4`, `5` and `10` contradict each width-one pattern. -/
theorem allEastMixedChart_isSourceMinimal :
    allEastMixedChart.IsSourceMinimal allEastMixedF := by
  refine ⟨allEastMixedChart_properLegal, allEastMixedChart_isChartOf, fun χ' h' hc' => ?_⟩
  have hs1 := allEastMixedChart_properLegal.score_eq allEastMixedChart_isChartOf
  have hs2 := h'.score_eq hc'
  have hper : allEastMixedChart.period.toNat = 3 := by
    have : allEastMixedChart.period = 3 := allEastMixedMark_period
    rw [this]; rfl
  rw [hs1, hs2, allEastMixedF_span, hper]
  by_contra hlt
  rw [not_le, score_lt_iff] at hlt
  have h2 := h'.two_le_period
  have h9 := h'.two_mul_period_le hc'
  rw [allEastMixedF_span] at h9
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
    simp [allEastMixedF_Xw_one, allEastMixedF_Xw_four, allEastMixedF_Yw_two] at this
  · omega
  · omega
  · have := hk hwid
    simp [allEastMixedF_Xw_one, allEastMixedF_Xw_ten, allEastMixedF_Yw_five] at this

theorem allEastMixedMark_notLower_zero : ¬ (0 < allEastMixedMark.dLo 0 ∨ allEastMixedMark.dHi 0 < 0) := by
  decide +kernel
theorem allEastMixedMark_notLower_one : ¬ (0 < allEastMixedMark.dLo 1 ∨ allEastMixedMark.dHi 1 < 0) := by
  decide +kernel
theorem allEastMixedMark_notUpper_one : ¬ (allEastMixedMark.dLo 1 < 0 ∨ 0 < allEastMixedMark.dHi 1) := by
  decide +kernel
theorem allEastMixedMark_upper_zero : allEastMixedMark.dLo 0 < 0 ∨ 0 < allEastMixedMark.dHi 0 := by
  decide +kernel

/-- The mark has phases `s = 2`, `t = 1`. -/
theorem allEastMixedMark_phases : allEastMixedChart.ω.IsPhases 2 1 := by
  have hωL : allEastMixedMark.IsLegal := allEastMixedMark_legal
  have hW : allEastMixedMark.W.Nonempty := by unfold allEastMixedMark; decide +kernel
  have hωn : allEastMixedMark.IsLegalNonempty := ⟨hωL, hW⟩
  obtain ⟨s, t, hph⟩ := hωn.exists_phases
  have hwz : allEastMixedMark.widthZ = 2 := by
    change ((allEastMixedMark.width : ℕ) : ℤ) = 2; rw [allEastMixedMark_width]; rfl
  obtain ⟨h1, h2, h3, h4, hl, hu⟩ := hph
  have ht : t = 1 := by
    have a0 := hu 0 le_rfl (by omega)
    have a1 := hu 1 (by norm_num) (by omega)
    have hn1 : ¬ allEastMixedMark.TailUpper 1 := allEastMixedMark_notUpper_one
    have hy0 : allEastMixedMark.TailUpper 0 := allEastMixedMark_upper_zero
    have e0 := a0.mp hy0
    have e1 : ¬ (1 < t) := fun h => hn1 (a1.mpr h)
    omega
  have hs : s = 2 := by
    have a0 := hl 0 le_rfl (by omega)
    have a1 := hl 1 (by norm_num) (by omega)
    have hn1 : ¬ allEastMixedMark.TailLower 1 := allEastMixedMark_notLower_one
    have e1 : ¬ (s ≤ 1) := fun h => hn1 (a1.mpr h)
    omega
  subst ht hs
  exact ⟨h1, h2, h3, h4, hl, hu⟩

theorem allEastMixedF_span' : span allEastMixedF = 10 + 1 := by rw [allEastMixedF_span]

theorem allEastMixedChart_period_toNat : allEastMixedChart.ω.period.toNat = 3 := by
  have : allEastMixedChart.ω.period = 3 := allEastMixedMark_period
  rw [this]; rfl

theorem allEastMixedChart_width : allEastMixedChart.ω.width = 2 := allEastMixedMark_width

/-- Every interior coarse step of the outer is east in the forward reading. -/
theorem allEastMixedChart_bits :
    ∀ j : ℕ, 0 < j → j < span allEastMixedChart.D → ordinarySourceLiveBit allEastMixedChart.D j = false := by
  intro j hj hjM
  have h3 : span allEastMixedChart.D = 3 := allEastD_span
  rw [h3] at hjM
  have : j = 1 ∨ j = 2 := by omega
  rcases this with rfl | rfl
  · unfold ordinarySourceLiveBit; change decide (Xw allEastD ((1 : ℕ) : ℤ) = 1) = false
    rw [Nat.cast_one, allEastD_Xw_one]; decide
  · unfold ordinarySourceLiveBit; change decide (Xw allEastD ((2 : ℕ) : ℤ) = 1) = false
    rw [Nat.cast_ofNat, allEastD_Xw_two]; decide

/-- **The inputs of the cap-move recovery on the concrete all-east case-(c) chart**, with the parent
as its own mate and the pins `1`, `2`.  Every binder of `mixed_c_cap_move_inputs` instantiates,
including `hstat`, which holds here because the turned windows at the two pins have the same
closed words.  The conclusion is a statement about the parent as its own mate; the instance shows
the hypothesis set satisfiable, not a new result. -/
theorem allEastMixed_cap_move_inputs_witness :
    ∃ (g₁ g₂ : (PowerSeries SkewCoframeRigidity.Coframe.CohField)ˣ)
      (Z₁ Z₂ C₁ C₂ : OrdinaryGapBoard (physicalRawMatrix (allEastMixedChart.ω.width + 1))),
      oneTailBand (oneTailOriginalRead allEastMixedF allEastMixedF_connected allEastMixedF_span' false)
          allEastMixedChart.ω.period.toNat allEastMixedChart.ω.width 1 =
        normalizedInverse (capSeriesGauge allEastMixedChart.ω.width g₁) Z₁.physicalInverse ∧
      oneTailBand (oneTailOriginalRead allEastMixedF allEastMixedF_connected allEastMixedF_span' true)
          allEastMixedChart.ω.period.toNat allEastMixedChart.ω.width
          (span allEastMixedChart.D - 1) =
        normalizedInverse (capSeriesGauge allEastMixedChart.ω.width g₂) Z₂.physicalInverse := by
  have hNF : span allEastMixedF = 10 + 1 := by rw [allEastMixedF_span]
  have hTop : (cellProfile allEastMixedF).2.xi 0 = ((10 + 1 : ℕ) : ℤ) :=
    (SkewRibbonPeriod.span_eq_xi_zero allEastMixedF_connected).symm.trans (by exact_mod_cast hNF)
  have hW : allEastMixedChart.ω.W.Nonempty := by
    unfold allEastMixedChart allEastMixedMark; decide +kernel
  have hI := allEastD_interior
  have hs : cellSchur (allEastMixedChart.ω.compose allEastMixedChart.D) = cellSchur allEastMixedF := rfl
  obtain ⟨hM, hw, hwp, hFspan, hHspan, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid (F := allEastMixedF) (H := allEastMixedF)
      allEastMixedChart_isSourceMinimal hW hI allEastMixedF_connected rfl
  have hstat : oneTailBand (oneTailOriginalRead allEastMixedF allEastMixedF_connected hNF true)
      allEastMixedChart.ω.period.toNat allEastMixedChart.ω.width 1 =
      oneTailBand (oneTailOriginalRead allEastMixedF allEastMixedF_connected hNF true)
        allEastMixedChart.ω.period.toNat allEastMixedChart.ω.width
        (span allEastMixedChart.D - 1) := by
    have h3 : span allEastMixedChart.D = 3 := allEastD_span
    refine oneTailBand_eq_of_words _ (isConnectedSkew_rotate allEastMixedF_connected) cFr
      (by omega) (by omega) (by omega) (by omega) ?_ ?_ (by omega)
    · intro c hc
      have hc2 : c ≤ 2 := by rw [allEastMixedChart_width] at hc; exact hc
      rw [h3, allEastMixedChart_period_toNat]
      change Xw (rotate allEastMixedF) _ = Xw (rotate allEastMixedF) _ ∧
        Yw (rotate allEastMixedF) _ = Yw (rotate allEastMixedF) _
      rw [allEastMixedF_eq]
      interval_cases c <;> decide +kernel
    · intro j hj
      rw [h3, allEastMixedChart_period_toNat, allEastMixedChart_width] at *
      omega
  have h3 : span allEastMixedChart.D = 3 := allEastD_span
  obtain ⟨g₁, g₂, Z₁, Z₂, C₁, C₂, hb1, hb2, -, -, -⟩ := mixed_c_cap_move_inputs (χ := allEastMixedChart)
    (H := allEastMixedF) (N := 10) allEastMixedChart_isSourceMinimal hW rfl hI
    allEastMixedMark_phases allEastMixedF_connected hNF hTop allEastMixedF_connected rfl hNF
    allEastMixedChart_bits (j := 1) (by norm_num) (by rw [h3]; norm_num) hstat
  exact ⟨g₁, g₂, Z₁, Z₂, C₁, C₂, hb1, hb2⟩

end SkewRestorationBash
