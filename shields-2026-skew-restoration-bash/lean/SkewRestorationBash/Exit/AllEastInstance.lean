/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.PackedSourceMinimal
import SkewRestorationBash.Exit.AllEastOccupancyExits

/-!
# A concrete all-east chart

The mark has period `3`, width `2`, case (a), `s = 1`, `t = 0`; the outer is one row of three cells,
a ribbon of span `3` with every interior coarse bit zero in both readings.  The parent `allEastF`
has span `11` and `15`-cell shape.  Every proper legal chart of it has period `p` with `2 p ≤ 11`;
only `p = 2` and `p = 5` score below `(2, 5)`, both have width `1`, and the closed words of the
parent at positions `1`, `2` and `5` contradict each of the three width-one word patterns of
`chart_width_one_words`.  So the chart is source-minimal, and every binder of the all-east exits
instantiates on it (`allEast_symmetric_witness`, with the parent as its own mate).

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing MarkedInner

/-- **The words of a width-one chart of `F`, at the first two periodic positions.**  A proper legal
chart of `F` of width one has one of three word patterns: `X_F(p) = X_F(2p) = 0` (cases a, d),
`X_F(1) = 1` (case b), or `Y_F(p) = 1` (case c). -/
theorem chart_width_one_words {χ : Chart} {F : Diagram} (h : χ.IsProperLegal) (hc : χ.IsChartOf F)
    (hw : χ.ω.width = 1) :
    (Xw F (χ.period.toNat : ℤ) = 0 ∧ Xw F (2 * (χ.period.toNat : ℤ)) = 0) ∨ Xw F 1 = 1 ∨
      Yw F (χ.period.toNat : ℤ) = 1 := by
  have hD : IsConnectedSkew χ.D := h.1
  have hωL : χ.ω.IsLegal := h.2.2.2
  have hpZ : (χ.period.toNat : ℤ) = χ.ω.period := h.period_toNat
  have hf : 2 ≤ χ.ω.period := by
    have := h.two_le_period
    omega
  obtain ⟨t0, ht0⟩ := hc
  have hspan := MarkedInner.span_compose hD hωL
  have hM2 : 2 ≤ span χ.D := two_le_span_of_two_le_card hD h.2.1
  have hWne : χ.ω.W.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have : χ.ω.width = 0 := by
      unfold MarkedInner.width; rw [hne]; simp [span, contents]
    omega
  have hωn : χ.ω.IsLegalNonempty := ⟨hωL, hWne⟩
  have hWc : IsConnectedSkew χ.ω.W := hωn.nonemptyMark.2.1
  obtain ⟨s, t, hph⟩ := hωn.exists_phases
  have hwz : χ.ω.widthZ = 1 := by change ((χ.ω.width : ℕ) : ℤ) = 1; exact_mod_cast hw
  have hs1 : s = 1 := by have := hph.1; have := hph.2.1; omega
  have ht1 : t = 0 := by have := hph.2.2.1; have := hph.2.2.2.1; omega
  have hA : IsConnectedSkew (χ.ω.compose χ.D) := hωL.isConnectedSkew_compose hD
  have hspanF : (span F : ℤ) = (span χ.D : ℤ) * χ.ω.period + 1 := by
    have e : span F = span χ.parent := by rw [ht0, span_translate]
    rw [e]
    have : (span χ.parent : ℤ) = span χ.D * χ.ω.period + χ.ω.width := hspan
    rw [this, hw]; push_cast; ring
  have hspanA : (span (χ.ω.compose χ.D) : ℤ) = span F := by
    have e : span F = span χ.parent := by rw [ht0, span_translate]
    rw [e]; rfl
  have hXH : ∀ k : ℤ, 0 ≤ k → k ≤ span F → Xw F k = Xw (χ.ω.compose χ.D) k := fun k h0 h1 => by
    rw [ht0]; exact Xw_translate' hA t0 h0 (by rw [← hspanA] at h1; exact h1)
  have hYH : ∀ k : ℤ, 0 ≤ k → k ≤ span F → Yw F k = Yw (χ.ω.compose χ.D) k := fun k h0 h1 => by
    rw [ht0]; exact Yw_translate' hA t0 h0 (by rw [← hspanA] at h1; exact h1)
  have WX : ∀ j x : ℤ, 0 ≤ j → j ≤ (span χ.D : ℤ) → 0 ≤ x → x ≤ 1 →
      (x ∉ holesB χ.ω.case s t → Xw (χ.ω.compose χ.D) (j * χ.ω.period + x) = Xw χ.ω.W x) ∧
      (x ∉ holesA χ.ω.case s t → Yw (χ.ω.compose χ.D) (j * χ.ω.period + x) = Yw χ.ω.W x) := by
    intro j x hj hjm hx hx1
    exact terminal_native_word_nonport hωn hph hf hD hj hjm hx (by rw [hwz]; exact hx1)
  have hspW : (span χ.ω.W : ℤ) = 1 := by exact_mod_cast hw
  have hW1x : Xw χ.ω.W 1 = 1 := by
    have := Xw_span (P := χ.ω.W) (span_pos hWc)
    rwa [hspW] at this
  have hM2' : (1 : ℤ) ≤ span χ.D := by exact_mod_cast (by omega : 1 ≤ span χ.D)
  have hMge : (2 : ℤ) ≤ span χ.D := by exact_mod_cast hM2
  have hpF : (χ.ω.period : ℤ) ≤ span F := by nlinarith
  have h2pF : 2 * (χ.ω.period : ℤ) ≤ span F := by nlinarith
  have hM2z : (2 : ℤ) ≤ span χ.D := hMge
  have h1F : (1 : ℤ) ≤ span F := by nlinarith
  subst hs1 ht1
  rcases hcase : χ.ω.case
  · left
    have h1 := (WX 1 0 (by norm_num) hM2' le_rfl (by norm_num)).1 (by simp [holesB, hcase])
    have h2 := (WX 2 0 (by norm_num) hM2z le_rfl (by norm_num)).1 (by simp [holesB, hcase])
    rw [Xw_zero, one_mul, add_zero] at h1
    rw [Xw_zero, add_zero] at h2
    refine ⟨?_, ?_⟩
    · rw [hXH _ (by positivity) (by rw [hpZ]; exact hpF), hpZ]; exact h1
    · rw [hXH _ (by positivity) (by rw [hpZ]; exact h2pF), hpZ]; exact h2
  · right; left
    have h1 := (WX 0 1 le_rfl (by omega) (by norm_num) le_rfl).1 (by simp [holesB, hcase])
    rw [hW1x, zero_mul, zero_add] at h1
    rw [hXH 1 (by norm_num) h1F]; exact h1
  · right; right
    have h1 := (WX 1 0 (by norm_num) hM2' le_rfl (by norm_num)).2 (by simp [holesA, hcase])
    rw [Yw_zero, one_mul, add_zero] at h1
    rw [hYH _ (by positivity) (by rw [hpZ]; exact hpF), hpZ]
    exact h1
  · left
    have h1 := (WX 1 0 (by norm_num) hM2' le_rfl (by norm_num)).1 (by simp [holesB, hcase])
    have h2 := (WX 2 0 (by norm_num) hM2z le_rfl (by norm_num)).1 (by simp [holesB, hcase])
    rw [Xw_zero, one_mul, add_zero] at h1
    rw [Xw_zero, add_zero] at h2
    refine ⟨?_, ?_⟩
    · rw [hXH _ (by positivity) (by rw [hpZ]; exact hpF), hpZ]; exact h1
    · rw [hXH _ (by positivity) (by rw [hpZ]; exact h2pF), hpZ]; exact h2

/-! ### The concrete all-east chart -/

open CornerGluing (diagramInterior)

/-- The mark: case (a), period `3`, width `2`, lower tail at diagonal `1` (`s = 1`, `t = 0`). -/
def allEastMark : MarkedInner where
  E := {(-2, 2), (-1, 0), (-1, 1), (-1, 2), (0, 0), (0, 1)}
  W := {(0, 0), (-1, 0)}
  v := (-1, 2)
  case := .a

theorem allEastMark_legal : allEastMark.IsLegal := by decide

/-- The outer: one row of three cells, so a ribbon with every interior bit zero. -/
def allEastD : Diagram := {(0, 0), (0, 1), (0, 2)}

theorem allEastD_connected : IsConnectedSkew allEastD := by decide
theorem allEastD_span : span allEastD = 3 := by decide +kernel
theorem allEastD_card : allEastD.card = 3 := by decide +kernel
theorem allEastD_interior : SkewRibbonPeriod.interior allEastD = ∅ := by
  unfold SkewRibbonPeriod.interior; decide +kernel

/-- The parent. -/
def allEastF : Diagram := allEastMark.compose allEastD

theorem allEastF_eq : allEastF = {(-1, 0), (-1, 1), (0, 0), (0, 1), (-2, 2), (-2, 3), (-1, 2),
    (-1, 3), (-4, 6), (-3, 4), (-3, 5), (-3, 6), (-2, 4), (-2, 5)} := by
  unfold allEastF; decide +kernel

theorem allEastF_connected : IsConnectedSkew allEastF := by rw [allEastF_eq]; decide
theorem allEastF_span : span allEastF = 11 := by rw [allEastF_eq]; decide +kernel

theorem allEastF_Xw_one : Xw allEastF 1 = 0 := by rw [allEastF_eq]; decide +kernel
theorem allEastF_Xw_two : Xw allEastF 2 = 1 := by rw [allEastF_eq]; decide +kernel
theorem allEastF_Xw_five : Xw allEastF 5 = 1 := by rw [allEastF_eq]; decide +kernel
theorem allEastF_Yw_two : Yw allEastF 2 = 0 := by rw [allEastF_eq]; decide +kernel
theorem allEastF_Yw_five : Yw allEastF 5 = 0 := by rw [allEastF_eq]; decide +kernel

def allEastChart : Chart := ⟨allEastD, allEastMark⟩

theorem allEastChart_parent : allEastChart.parent = allEastF := rfl

theorem allEastChart_properLegal : allEastChart.IsProperLegal := by
  refine ⟨allEastD_connected, ?_, ?_, allEastMark_legal⟩
  · change 2 ≤ allEastD.card; rw [allEastD_card]; norm_num
  · change 2 ≤ allEastMark.E.card
    unfold allEastMark; decide +kernel

theorem allEastChart_isChartOf : allEastChart.IsChartOf allEastF := ⟨0, by
  rw [SkewGluing.translate_zero]; rfl⟩

theorem allEastMark_period : allEastMark.period = 3 := by decide +kernel

theorem allEastMark_width : allEastMark.width = 2 := by decide +kernel

/-- **The all-east chart is source-minimal.**  Every proper legal chart of the span-11 parent has
period at most 5, and only periods 2 and 5 score below `(2, 5)`; both have width 1, and the words
of `allEastF` at positions `1`, `2` and `5` contradict each of the three width-one word patterns. -/
theorem allEastChart_isSourceMinimal : allEastChart.IsSourceMinimal allEastF := by
  refine ⟨allEastChart_properLegal, allEastChart_isChartOf, fun χ' h' hc' => ?_⟩
  have hs1 := allEastChart_properLegal.score_eq allEastChart_isChartOf
  have hs2 := h'.score_eq hc'
  have hper : allEastChart.period.toNat = 3 := by
    have : allEastChart.period = 3 := allEastMark_period
    rw [this]; rfl
  rw [hs1, hs2, allEastF_span, hper]
  by_contra hlt
  rw [not_le, score_lt_iff] at hlt
  have h2 := h'.two_le_period
  have h9 := h'.two_mul_period_le hc'
  rw [allEastF_span] at h9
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
    simp [allEastF_Xw_one, allEastF_Xw_two, allEastF_Yw_two] at this
  · omega
  · omega
  · have := hk hwid
    simp [allEastF_Xw_one, allEastF_Xw_five, allEastF_Yw_five] at this

theorem allEastD_Xw_one : Xw allEastD 1 = 0 := by decide +kernel
theorem allEastD_Xw_two : Xw allEastD 2 = 0 := by decide +kernel
theorem allEastD_rot_Xw_one : Xw (rotate allEastD) 1 = 0 := by decide +kernel
theorem allEastD_rot_Xw_two : Xw (rotate allEastD) 2 = 0 := by decide +kernel

/-- Every interior coarse step of the outer is east, in both readings. -/
theorem allEastChart_allEast : OneTailAllEast allEastChart := by
  intro j hj hjM
  have h3 : span allEastChart.D = 3 := allEastD_span
  rw [h3] at hjM
  have : j = 1 ∨ j = 2 := by omega
  rcases this with rfl | rfl
  · refine ⟨?_, ?_⟩
    · unfold ordinarySourceLiveBit; change decide (Xw allEastD ((1 : ℕ) : ℤ) = 1) = false
      rw [Nat.cast_one, allEastD_Xw_one]; decide
    · unfold ordinarySourceLiveBit; change decide (Xw (rotate allEastD) ((1 : ℕ) : ℤ) = 1) = false
      rw [Nat.cast_one, allEastD_rot_Xw_one]; decide
  · refine ⟨?_, ?_⟩
    · unfold ordinarySourceLiveBit; change decide (Xw allEastD ((2 : ℕ) : ℤ) = 1) = false
      rw [Nat.cast_ofNat, allEastD_Xw_two]; decide
    · unfold ordinarySourceLiveBit; change decide (Xw (rotate allEastD) ((2 : ℕ) : ℤ) = 1) = false
      rw [Nat.cast_ofNat, allEastD_rot_Xw_two]; decide

theorem allEastMark_dLo_zero : allEastMark.dLo 0 = 0 := by decide +kernel
theorem allEastMark_dHi_zero : allEastMark.dHi 0 = 0 := by decide +kernel
theorem allEastMark_tailLower_one : 0 < allEastMark.dLo 1 ∨ allEastMark.dHi 1 < 0 := by
  decide +kernel

/-- The mark has phases `s = 1`, `t = 0`, so a lower tail at the last marked diagonal. -/
theorem allEastMark_phases : ∃ s : ℤ, allEastChart.ω.IsPhases s 0 ∧ s < allEastChart.ω.widthZ := by
  have hωL : allEastMark.IsLegal := allEastMark_legal
  have hW : allEastMark.W.Nonempty := by unfold allEastMark; decide +kernel
  have hωn : allEastMark.IsLegalNonempty := ⟨hωL, hW⟩
  obtain ⟨s, t, hph⟩ := hωn.exists_phases
  have hwz : allEastMark.widthZ = 2 := by
    change ((allEastMark.width : ℕ) : ℤ) = 2; rw [allEastMark_width]; rfl
  obtain ⟨h1, h2, h3, h4, hl, hu⟩ := hph
  have ht : t = 0 := by
    have := hu 0 le_rfl (by omega)
    have hn : ¬ allEastMark.TailUpper 0 := by
      unfold MarkedInner.TailUpper
      have a := allEastMark_dLo_zero
      have b := allEastMark_dHi_zero
      omega
    have h0t : ¬ (0 < t) := fun h => hn (this.mpr h)
    omega
  have hs : s ≤ 1 := by
    have := hl 1 (by norm_num) (by omega)
    have hy : allEastMark.TailLower 1 := allEastMark_tailLower_one
    exact this.mp hy
  subst ht
  refine ⟨s, ⟨h1, h2, h3, h4, hl, hu⟩, ?_⟩
  change s < allEastMark.widthZ
  omega

/-- **The all-east symmetric pivot on the concrete chart**, with the parent as its own mate.  The
chart is source-minimal, case (a), with a ribbon outer, all interior coarse bits zero in both
readings, `s = 1 < w = 2`, and `M = 3`.  The conclusion is a statement about the parent as its
own mate, so it is not a new result; the instance shows that the hypothesis set of the all-east
exits is satisfiable. -/
theorem allEast_symmetric_witness :
    ∃ c : Fin (allEastChart.ω.width + 1), 0 < c.val ∧ c.val < allEastChart.ω.width ∧
      (c.val ≤ allEastChart.ω.width - c.val →
        dropFirstRow
          (noTailWindow (oneTailOriginalRead allEastF allEastF_connected
              (show span allEastF = 10 + 1 by rw [allEastF_span]) false)
            allEastChart.ω.period.toNat (allEastChart.ω.width + 1) -
            noTailWindow (oneTailOriginalRead allEastF allEastF_connected
              (show span allEastF = 10 + 1 by rw [allEastF_span]) false) 0
              (allEastChart.ω.width + 1)) = 0) := by
  obtain ⟨s, hph, hshort⟩ := allEastMark_phases
  have hNF : span allEastF = 10 + 1 := by rw [allEastF_span]
  have hTop : (cellProfile allEastF).2.xi 0 = ((10 + 1 : ℕ) : ℤ) :=
    (SkewRibbonPeriod.span_eq_xi_zero allEastF_connected).symm.trans (by exact_mod_cast hNF)
  exact all_east_symmetric_E_zero_unconditional (χ := allEastChart) (H := allEastF) (N := 10)
    allEastChart_isSourceMinimal (by unfold allEastChart allEastMark; decide +kernel) rfl
    allEastD_interior hph hshort allEastF_connected hNF hTop allEastF_connected rfl hNF hTop
    allEastChart_allEast

end SkewRestorationBash
