/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.AllEastInstance
import SkewRestorationBash.Exit.AllEastMarkedGradientWitness
import SkewRestorationBash.Exit.AllEastPrivateInputFinal

/-!
# An all-east chart with a four-cell outer row

The mark of `allEastChart` (period `3`, width `2`, case (a), `s = 1`, `t = 0`) with the outer a row
of four cells: the parent `allEastF4` has span `14` and `18` cells.  Every proper legal chart of the
parent has period `p` with `2 p ≤ 14`.  The periods `2` and `7` have width zero, and a width-zero
chart repeats the column word of the parent at the positions `1` and `p + 1`
(`chart_width_zero_words`), which the parent contradicts.  Periods `4`, `5`, `6` do not score below
the chart.  So the chart is source-minimal with `M = 4`, and every binder of the all-east exits
instantiates on it.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing MarkedInner

/-- **The column words of a width-zero chart of `F`.**  A proper legal chart of `F` of width zero
has period `p ≥ 2` and `Y_F(p + 1) = Y_F(1)`. -/
theorem chart_width_zero_words {χ : Chart} {F : Diagram} (h : χ.IsProperLegal) (hc : χ.IsChartOf F)
    (hw : χ.ω.width = 0) :
    Yw F ((χ.period.toNat : ℤ) + 1) = Yw F 1 := by
  have hD : IsConnectedSkew χ.D := h.1
  have hωL : χ.ω.IsLegal := h.2.2.2
  have hpZ : (χ.period.toNat : ℤ) = χ.ω.period := h.period_toNat
  have hf : 2 ≤ χ.ω.period := by
    have := h.two_le_period
    omega
  obtain ⟨t0, ht0⟩ := hc
  have hspan := MarkedInner.span_compose hD hωL
  have hpN : ((χ.ω.period.toNat : ℕ) : ℤ) = χ.ω.period := by omega
  have hM2 : 2 ≤ span χ.D := two_le_span_of_two_le_card hD h.2.1
  have hWe : χ.ω.W = ∅ := by
    by_contra hne
    have hωn : χ.ω.IsLegalNonempty := ⟨hωL, Finset.nonempty_iff_ne_empty.mpr hne⟩
    have := hωn.width_pos
    change 0 < ((χ.ω.width : ℕ) : ℤ) at this
    omega
  have hph : χ.ω.HasPhases 0 0 := Or.inl ⟨hWe, rfl, rfl⟩
  have hcase : χ.ω.case = .a := (show χ.ω.IsLegalEmpty from ⟨hωL, hWe⟩).case_a
  have hA : IsConnectedSkew (χ.ω.compose χ.D) := hωL.isConnectedSkew_compose hD
  have hspanA : span (χ.ω.compose χ.D) = span χ.D * χ.ω.period.toNat := by
    have : span (χ.ω.compose χ.D) = span χ.parent := rfl
    have h2 : (span χ.parent : ℤ) = span χ.D * χ.ω.period + χ.ω.width := hspan
    rw [hw] at h2
    have h3 : ((span χ.D * χ.ω.period.toNat : ℕ) : ℤ) = span χ.D * χ.ω.period := by
      push_cast; rw [hpN]
    omega
  have hspanF : span F = span (χ.ω.compose χ.D) := by
    have e : span F = span χ.parent := by rw [ht0, span_translate]
    rw [e]; rfl
  have hYH : ∀ k : ℤ, 0 ≤ k → k ≤ span F → Yw F k = Yw (χ.ω.compose χ.D) k := fun k h0 h1 => by
    rw [ht0]; exact Yw_translate' hA t0 h0 (by rw [hspanF] at h1; exact h1)
  have hp0 : 0 < χ.ω.period := by omega
  have hMz : (2 : ℤ) ≤ span χ.D := by exact_mod_cast hM2
  have hNz : (span F : ℤ) = span χ.D * χ.ω.period := by
    rw [hspanF, hspanA]; push_cast; rw [hpN]
  have hpF : (χ.ω.period : ℤ) + 1 ≤ span F := by nlinarith
  have h1F : (1 : ℤ) ≤ span F := by nlinarith
  have hhole : ∀ k : ℤ, k % χ.ω.period = 1 → k % χ.ω.period ∉ holesA χ.ω.case 0 0 := by
    intro k hk
    rw [hk, hcase]
    simp [holesA]
  have n1 := (hωL.compose_native hph hf hD 1 (by norm_num) (by rw [hspanF] at h1F; exact h1F)).2
    (hhole 1 (Int.emod_eq_of_lt (by norm_num) (by omega)))
  have n2 := (hωL.compose_native hph hf hD (χ.ω.period + 1) (by omega)
    (by rw [hspanF] at hpF; exact hpF)).2
    (hhole _ (by rw [Int.add_emod_left, Int.emod_eq_of_lt (by norm_num) (by omega)]))
  have hnp1 : natPos χ.ω.period (span χ.D) 1 = 1 := by
    unfold natPos
    simp only [show ¬ ((1 : ℤ) ≤ 0) by norm_num, ite_false]
    have : (1 - 1 : ℤ) / χ.ω.period = 0 := by simp
    rw [this]
    have : min (0 : ℤ) (span χ.D - 1) = 0 := min_eq_left (by omega)
    rw [this]; ring
  have hnp2 : natPos χ.ω.period (span χ.D) (χ.ω.period + 1) = 1 := by
    unfold natPos
    simp only [show ¬ (χ.ω.period + 1 ≤ 0) by omega, ite_false]
    have : (χ.ω.period + 1 - 1 : ℤ) / χ.ω.period = 1 := by
      rw [add_sub_cancel_right]; exact Int.ediv_self (by omega)
    rw [this]
    have : min (1 : ℤ) (span χ.D - 1) = 1 := min_eq_left (by omega)
    rw [this]; ring
  rw [hnp1] at n1
  rw [hnp2] at n2
  rw [hpZ, hYH _ (by omega) hpF, hYH 1 (by norm_num) h1F, n2, n1]

/-! ### The concrete chart -/

/-- The outer: one row of four cells, so a ribbon with every interior bit zero. -/
def allEastD4 : Diagram := {(0, 0), (0, 1), (0, 2), (0, 3)}

theorem allEastD4_connected : IsConnectedSkew allEastD4 := by decide
theorem allEastD4_span : span allEastD4 = 4 := by decide +kernel
theorem allEastD4_card : allEastD4.card = 4 := by decide +kernel
theorem allEastD4_interior : SkewRibbonPeriod.interior allEastD4 = ∅ := by
  unfold SkewRibbonPeriod.interior; decide +kernel

/-- The parent. -/
def allEastF4 : Diagram := allEastMark.compose allEastD4

theorem allEastF4_eq : allEastF4 = {(-1, 0), (-1, 1), (0, 0), (0, 1), (-2, 2), (-2, 3), (-1, 2),
    (-1, 3), (-3, 4), (-3, 5), (-2, 4), (-2, 5), (-5, 8), (-4, 6), (-4, 7), (-4, 8), (-3, 6),
    (-3, 7)} := by
  unfold allEastF4; decide +kernel

theorem allEastF4_connected : IsConnectedSkew allEastF4 := by rw [allEastF4_eq]; decide
theorem allEastF4_span : span allEastF4 = 14 := by rw [allEastF4_eq]; decide +kernel

theorem allEastF4_Yw_one : Yw allEastF4 1 = 1 := by rw [allEastF4_eq]; decide +kernel
theorem allEastF4_Yw_three : Yw allEastF4 3 = 0 := by rw [allEastF4_eq]; decide +kernel
theorem allEastF4_Yw_eight : Yw allEastF4 8 = 0 := by rw [allEastF4_eq]; decide +kernel

def allEastChart4 : Chart := ⟨allEastD4, allEastMark⟩

theorem allEastChart4_properLegal : allEastChart4.IsProperLegal := by
  refine ⟨allEastD4_connected, ?_, ?_, allEastMark_legal⟩
  · change 2 ≤ allEastD4.card; rw [allEastD4_card]; norm_num
  · change 2 ≤ allEastMark.E.card
    unfold allEastMark; decide +kernel

theorem allEastChart4_isChartOf : allEastChart4.IsChartOf allEastF4 := ⟨0, by
  rw [SkewGluing.translate_zero]; rfl⟩

/-- **The four-cell chart is source-minimal.**  Every proper legal chart of the span-14 parent has
period at most 7.  Periods `2` and `7` score below the chart but have width zero, and the column
words of the parent at `1`, `3`, `8` contradict `chart_width_zero_words`; periods `4`, `5`, `6` do
not score below `(2, 5)`. -/
theorem allEastChart4_isSourceMinimal : allEastChart4.IsSourceMinimal allEastF4 := by
  refine ⟨allEastChart4_properLegal, allEastChart4_isChartOf, fun χ' h' hc' => ?_⟩
  have hs1 := allEastChart4_properLegal.score_eq allEastChart4_isChartOf
  have hs2 := h'.score_eq hc'
  have hper : allEastChart4.period.toNat = 3 := by
    have : allEastChart4.period = 3 := allEastMark_period
    rw [this]; rfl
  rw [hs1, hs2, allEastF4_span, hper]
  by_contra hlt
  rw [not_le, score_lt_iff] at hlt
  have h2 := h'.two_le_period
  have h9 := h'.two_mul_period_le hc'
  rw [allEastF4_span] at h9
  have hwid : χ'.ω.width = 14 % χ'.period.toNat := by
    have := hs2
    unfold Chart.score SkewGluing.score at this
    rw [toLex_inj, Prod.mk.injEq] at this
    exact this.1
  have hk := chart_width_zero_words h' hc'
  generalize hp : χ'.period.toNat = p at h2 h9 hlt hwid hk
  have h7 : p ≤ 7 := by omega
  interval_cases p
  · have := hk (by omega)
    simp [allEastF4_Yw_three, allEastF4_Yw_one] at this
  · omega
  · omega
  · omega
  · omega
  · have := hk (by omega)
    simp [allEastF4_Yw_eight, allEastF4_Yw_one] at this

theorem allEastD4_Xw_one : Xw allEastD4 1 = 0 := by decide +kernel
theorem allEastD4_Xw_two : Xw allEastD4 2 = 0 := by decide +kernel
theorem allEastD4_Xw_three : Xw allEastD4 3 = 0 := by decide +kernel
theorem allEastD4_rot_Xw_one : Xw (rotate allEastD4) 1 = 0 := by decide +kernel
theorem allEastD4_rot_Xw_two : Xw (rotate allEastD4) 2 = 0 := by decide +kernel
theorem allEastD4_rot_Xw_three : Xw (rotate allEastD4) 3 = 0 := by decide +kernel

/-- Every interior coarse step of the outer is east, in both readings. -/
theorem allEastChart4_allEast : OneTailAllEast allEastChart4 := by
  intro j hj hjM
  have h4 : span allEastChart4.D = 4 := allEastD4_span
  rw [h4] at hjM
  have : j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases this with rfl | rfl | rfl
  · refine ⟨?_, ?_⟩
    · unfold ordinarySourceLiveBit; change decide (Xw allEastD4 ((1 : ℕ) : ℤ) = 1) = false
      rw [Nat.cast_one, allEastD4_Xw_one]; decide
    · unfold ordinarySourceLiveBit; change decide (Xw (rotate allEastD4) ((1 : ℕ) : ℤ) = 1) = false
      rw [Nat.cast_one, allEastD4_rot_Xw_one]; decide
  · refine ⟨?_, ?_⟩
    · unfold ordinarySourceLiveBit; change decide (Xw allEastD4 ((2 : ℕ) : ℤ) = 1) = false
      rw [Nat.cast_ofNat, allEastD4_Xw_two]; decide
    · unfold ordinarySourceLiveBit; change decide (Xw (rotate allEastD4) ((2 : ℕ) : ℤ) = 1) = false
      rw [Nat.cast_ofNat, allEastD4_rot_Xw_two]; decide
  · refine ⟨?_, ?_⟩
    · unfold ordinarySourceLiveBit; change decide (Xw allEastD4 ((3 : ℕ) : ℤ) = 1) = false
      rw [Nat.cast_ofNat, allEastD4_Xw_three]; decide
    · unfold ordinarySourceLiveBit; change decide (Xw (rotate allEastD4) ((3 : ℕ) : ℤ) = 1) = false
      rw [Nat.cast_ofNat, allEastD4_rot_Xw_three]; decide

/-- The entrance of the all-east exits holds for the four-cell chart, with the parent as its mate. -/
theorem allEast4_entrance : ∃ s₀ : ℤ,
    AllEastEntrance allEastF4 allEastChart4 s₀ 13 := by
  obtain ⟨s, hph, hshort⟩ := allEastMark_phases
  refine ⟨s, allEastChart4_isSourceMinimal, allEastF4_connected, rfl, allEastD4_interior,
    by unfold allEastChart4 allEastMark; decide +kernel, rfl, hph, hshort,
    (show span allEastF4 = 13 + 1 by rw [allEastF4_span]),
    (show span allEastF4 = 13 + 1 by rw [allEastF4_span]), ?_, allEastChart4_allEast⟩
  rintro ⟨j, hj0, hjM, hne⟩
  have hbits := allEastChart4_allEast j hj0 hjM
  apply hne
  rw [hbits.1, hbits.2]

/-- **`all_east_marked_gradient` and `all_east_private_input` on the four-cell chart.** -/
theorem allEast4_witness : True := by
  obtain ⟨s₀, hE⟩ := allEast4_entrance
  have _ := all_east_marked_gradient allEastF4 allEastChart4 s₀ 13 hE allEastF4_connected
    (show span allEastF4 = 13 + 1 by rw [allEastF4_span])
  have _ := all_east_private_input allEastF4 allEastChart4 s₀ 13 hE
  trivial

end SkewRestorationBash
