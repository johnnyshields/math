/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.SingleAnchorForwardComparison
import SkewRestorationBash.SingleAnchorWordHandoff
import SkewRestorationBash.TerminalNativeDictionary

/-!
# The bounded wedge with a literal actual anchor

When the two placed anchors are literal, the actual source itself serves as
forward comparison. The quotient is one. This removes any separate native
module or band allocation assumption at the opposite end of a bounded wedge.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open scoped Polynomial

/-- Return both complete closed words from the original whole, literal positioned
anchors, and one short coframe. The bound includes equality at `C + 1`. -/
theorem single_anchor_literal_words_of_bounded_wedge {F H A Y : Diagram}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hs : cellSchur F = cellSchur H)
    (hA : A ∈ edgeComponents (SkewRibbonPeriod.interior F))
    (hY : Y ∈ edgeComponents (SkewRibbonPeriod.interior H))
    {a b : ℕ} (hposA : minContent A = minContent F + (a : ℤ))
    (hposY : minContent Y = minContent H + (a : ℤ))
    {v : ℤ × ℤ} (hAY : A = translate v Y)
    (hN : span H = a + span Y + b) (hb : b ≤ a + span Y + 1)
    (hShort : ∀ i < a, (cellPhysicalCoframe H).coeff i = (cellPhysicalCoframe F).coeff i) :
    ∀ x : ℤ, 0 ≤ x → x ≤ (span H : ℤ) → Xw H x = Xw F x ∧ Yw H x = Yw F x := by
  let C := a + span Y
  have hSpan := span_eq_of_cellSchur_eq hF hH hs
  have hCH : C + 1 ≤ span H := (single_anchor_actual_upper_cut hH hY hposY rfl).1
  have hCF : C + 1 ≤ span F := by rwa [hSpan]
  have hFront : ∀ i < C + 1, (cellPhysicalCoframe H).coeff i = (cellPhysicalCoframe F).coeff i :=
    single_anchor_forward_prefix_of_literal_comparison hH hF hY hA rfl
      hposY hposA hAY hShort
  have hMin : min b (C + 1) = b := min_eq_left hb
  have hBounds : min b (C + 1) ≤ span F := (min_le_right _ _).trans hCF
  have hInput (i : ℕ) (_hi : i < min b (C + 1)) :
      (cellPhysicalCoframe F).coeff i =
        (cellPhysicalCoframe F * (1 : PhysicalCoframeField[X])).coeff i := by rw [mul_one]
  have hBack : ∀ i < b, (cellPhysicalCoframe (rotate H)).coeff i =
      (cellPhysicalCoframe (rotate F)).coeff i := by
    simpa only [hMin, mul_one] using single_anchor_opposite_module_of_forward_prefix hF hH hs
      hBounds (1 : PhysicalCoframeField[X]) hFront hInput
  intro x hx hxN
  by_cases hxC : x ≤ (C : ℤ)
  · obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hx
    have hi : i < C + 1 := by omega
    exact cell_words_eq_of_coframe_prefix hH hF (hi.trans_le hCH) (hi.trans_le hCF)
      (fun k hk => hFront k (hk.trans_lt hi))
  · have hxf : x ≤ (span F : ℤ) := by rwa [hSpan]
    let d := (span H : ℤ) - x
    obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hxN : 0 ≤ d)
    have hiB : i < b := by
      change span H = C + b at hN
      omega
    have hbH : b ≤ span H := by omega
    have hiH' : i < span (rotate H) := by rw [span_rotate]; exact hiB.trans_le hbH
    have hiF' : i < span (rotate F) := by rw [span_rotate, hSpan]; exact hiB.trans_le hbH
    have hWords := cell_words_eq_of_coframe_prefix (isConnectedSkew_rotate hH)
      (isConnectedSkew_rotate hF) hiH' hiF' (fun k hk => hBack k (hk.trans_lt hiB))
    rw [← hi] at hWords
    have hTH := terminal_closed_words_rotate hH hx hxN
    have hTF := terminal_closed_words_rotate hF hx hxf
    rw [hSpan] at hTF
    exact ⟨hTH.2.symm.trans (hWords.2.trans hTF.2), hTH.1.symm.trans (hWords.1.trans hTF.1)⟩

/-- The original complete caller at the literal-anchor bounded wedge. The
native chart is decoded on `H` and both factors are strict before the key. -/
theorem single_anchor_chart_of_literal_bounded_wedge {n : ℕ} (hJ : JointPackage n)
    {F H A Y D : Diagram} {χ : Chart} (hχ : χ.IsSourceMinimal F)
    (hs : cellSchur F = cellSchur H) (hn : F.card = n + 1) (hH : IsConnectedSkew H)
    {ω : MarkedInner} (hω : ω.IsLegal) (hp : 2 ≤ ω.period) {s t : ℤ} (hph : ω.HasPhases s t)
    (hD : IsConnectedSkew D) (hm : 2 ≤ span D)
    (hFPlot : (⟨D, ω⟩ : Chart).IsChartOf F)
    (hA : A ∈ edgeComponents (SkewRibbonPeriod.interior F))
    (hY : Y ∈ edgeComponents (SkewRibbonPeriod.interior H))
    {a b : ℕ} (hposA : minContent A = minContent F + (a : ℤ))
    (hposY : minContent Y = minContent H + (a : ℤ))
    {v : ℤ × ℤ} (hAY : A = translate v Y)
    (hN : span H = a + span Y + b) (hb : b ≤ a + span Y + 1)
    (hShort : ∀ i < a, (cellPhysicalCoframe H).coeff i = (cellPhysicalCoframe F).coeff i) :
    ∃ ψ : Chart, ψ.ω = ω ∧ span ψ.D = span D ∧ ψ.IsProperLegal ∧ ψ.IsChartOf H ∧
      (2 ≤ ψ.D.card ∧ ψ.D.card ≤ n) ∧ (2 ≤ ψ.ω.E.card ∧ ψ.ω.E.card ≤ n) ∧
      H ∈ fiberClass cellSchur χ.ω (cellSchur χ.D) := by
  have hF := isConnectedSkew_of_isSourceMinimal hχ
  have hSameSpan := span_eq_of_cellSchur_eq hF hH hs
  have hFWord := native_forward_words_of_chart hω hp hph hD hFPlot
  have hHWord (x : ℤ) (hx : 0 ≤ x) (hxN : x ≤ (span H : ℤ)) :
      (x % ω.period ∉ holesB ω.case s t → Xw H x = Xw ω.E (natPos ω.period (span D) x)) ∧
      (x % ω.period ∉ holesA ω.case s t → Yw H x = Yw ω.E (natPos ω.period (span D) x)) := by
    have h := single_anchor_literal_words_of_bounded_wedge hF hH hs hA hY
      hposA hposY hAY hN hb hShort x hx hxN
    have hw := hFWord.2 x hx (by simpa only [hSameSpan] using hxN)
    exact ⟨fun hx => h.1.trans (hw.1 hx), fun hy => h.2.trans (hw.2 hy)⟩
  exact prescribed_fiber_of_native_words hJ hχ hs hn hH hω hp hph hm
    (by rw [← hSameSpan]; exact hFWord.1) hHWord

end SkewRestorationBash
