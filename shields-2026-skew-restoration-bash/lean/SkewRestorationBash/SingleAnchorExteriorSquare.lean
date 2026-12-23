/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.PrefixSquare
import SkewRestorationBash.SingleAnchorPartialModule
import SkewRestorationBash.SingleAnchorWordHandoff
import SkewRestorationBash.TerminalNativeDictionary

/-!
# Literal exterior words from an original square

If the two source exterior coframes coincide up to an actual cut, the original
paired product is a square. The square theorem recovers the two directed actual
mate coframes separately, without assuming their cuts or equating two restricted
whole functions. At equal margins this reads the entire pair of exterior words.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity (IsNorm)
open SkewCoframeRigidity.Coframe (rowPos colPos)
open scoped Polynomial

private theorem original_beta_isNorm (D : Diagram) :
    IsNorm (profileBetaDiagram (cellProfile D).2) := (cellProfile D).2.zeta_last

/-- One original square gives both actual directed prefixes. The only supplied
cut is the source's physical lower cut. -/
theorem single_anchor_directed_prefixes_of_source_square {F H : Diagram}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hs : cellSchur F = cellSchur H)
    {l : ℕ} (hL : l + 1 ≤ span F) (hCut : HasPhysicalSquareCutBefore F (l + 1))
    (hSame : ∀ i < l + 1, (cellPhysicalCoframe (rotate F)).coeff i =
      (cellPhysicalCoframe F).coeff i) :
    ∀ i < l + 1,
      (cellPhysicalCoframe H).coeff i = (cellPhysicalCoframe F).coeff i ∧
      (cellPhysicalCoframe (rotate H)).coeff i = (cellPhysicalCoframe (rotate F)).coeff i := by
  let U := profileBetaDiagram (cellProfile (rotate H)).2
  let V := profileBetaDiagram (cellProfile H).2
  let G := profileBetaDiagram (cellProfile F).2
  have hCut' : HasSquareCutBefore (rowPos G) (colPos G) (l + 1) := hCut
  have hProd (i : ℕ) (hi : i < l + 1) :
      (physicalCoframe U * physicalCoframe V).coeff i =
      (physicalCoframe G * physicalCoframe G).coeff i := by
    change (cellPhysicalCoframe (rotate H) * cellPhysicalCoframe H).coeff i = _
    rw [original_paired_coframe_product_before_cut hF hH hs hL i hi]
    change (cellPhysicalCoframe (rotate F) * cellPhysicalCoframe F).coeff i =
      (cellPhysicalCoframe F * cellPhysicalCoframe F).coeff i
    rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hk
    rw [hSame _ (by omega)]
  have hv := native_prefix_square (profileBetaDiagram_connected (cellProfile (rotate H)).2)
    (profileBetaDiagram_connected (cellProfile H).2)
    (profileBetaDiagram_connected (cellProfile F).2) (original_beta_isNorm (rotate H))
    (original_beta_isNorm H) hCut' hProd
  intro i hi
  obtain ⟨_, _, _, _, hU, hV⟩ := hv.2.2 i hi
  exact ⟨hV, hU.trans (hSame i hi).symm⟩

/-- Both outside words at equal anchor margins, from the actual square. The
upper reading is turned at the whole diagram's span, not at the anchor's span. -/
theorem single_anchor_balanced_words_of_source_square {F H Y B A : Diagram}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hs : cellSchur F = cellSchur H)
    {ω : MarkedInner} (hω : ω.IsLegal) (hp : 2 ≤ ω.period) {s t : ℤ} (hph : ω.HasPhases s t)
    (hA : IsConnectedSkew A) (hFA : ∃ v, F = translate v (ω.compose A))
    (hB : IsConnectedSkew B) (hYB : ∃ v, Y = translate v (ω.compose B))
    {j l : ℕ} (hl : (↑(l + 1) : ℤ) = (j : ℤ) * ω.period)
    (hAspan : span A = j + span B + j)
    (hCut : HasPhysicalSquareCutBefore F (l + 1))
    (hSame : ∀ i < l + 1, (cellPhysicalCoframe (rotate F)).coeff i =
      (cellPhysicalCoframe F).coeff i) :
    SingleAnchorExteriorWords ω H (j + span B + j) s t
      ((j : ℤ) * ω.period) ((j : ℤ) * ω.period + span Y) := by
  let a := (j : ℤ) * ω.period
  have hFword := native_forward_words_of_chart hω hp hph hA hFA
  have hYword := native_forward_words_of_chart hω hp hph hB hYB
  have hN := span_eq_of_cellSchur_eq hF hH hs
  have hFspan : (span F : ℤ) = a + span Y + a := by
    rw [hFword.1, hYword.1, hAspan]
    dsimp only [a]
    push_cast
    ring
  have ha : 0 ≤ a := mul_nonneg (by positivity) hω.period_pos.le
  have hLF : l + 1 ≤ span F := by
    have hh : (↑(l + 1) : ℤ) ≤ (span F : ℤ) := by change (↑(l + 1) : ℤ) = a at hl; omega
    exact_mod_cast hh
  have hLH : l + 1 ≤ span H := hN ▸ hLF
  have hPre := single_anchor_directed_prefixes_of_source_square hF hH hs hLF hCut hSame
  intro x hx₀ hxN hOut
  have hxF : x ≤ (span F : ℤ) := by rwa [hN]
  have hRef := hFword.2 x hx₀ hxF
  rw [hAspan] at hRef
  have hLit : Xw H x = Xw F x ∧ Yw H x = Yw F x := by
    rcases hOut with he | he
    · obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hx₀
      have hi : i < l + 1 := by
        rw [← hl] at he
        exact_mod_cast he
      exact cell_words_eq_of_coframe_prefix hH hF (hi.trans_le hLH) (hi.trans_le hLF)
        (fun k hk => (hPre k (hk.trans_lt hi)).1)
    · let r := (span H : ℤ) - x
      have hr : 0 ≤ r := sub_nonneg.mpr hxN
      obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le hr
      have hir : i < l + 1 := by
        change a + (span Y : ℤ) < x at he
        change (↑(l + 1) : ℤ) = a at hl
        dsimp only [r] at hi
        omega
      have hirH : i < span (rotate H) := by rw [span_rotate]; exact hir.trans_le hLH
      have hirF : i < span (rotate F) := by rw [span_rotate]; exact hir.trans_le hLF
      have hR := cell_words_eq_of_coframe_prefix (isConnectedSkew_rotate hH)
        (isConnectedSkew_rotate hF) hirH hirF (fun k hk => (hPre k (hk.trans_lt hir)).2)
      rw [← hi] at hR
      have hRH := terminal_closed_words_rotate hH hx₀ hxN
      have hRF := terminal_closed_words_rotate hF hx₀ hxF
      rw [hN] at hRF
      exact ⟨hRH.2.symm.trans (hR.2.trans hRF.2),
        hRH.1.symm.trans (hR.1.trans hRF.1)⟩
  exact ⟨fun h => hLit.1.trans (hRef.1 h), fun h => hLit.2.trans (hRef.2 h)⟩

/-- The complete original caller at the balanced square gate. The strict
factor bounds and the prescribed fiber are established on the unchanged mate. -/
theorem single_anchor_balanced_chart_of_source_square {n : ℕ} (hJ : JointPackage n)
    {F H Y A B : Diagram} {χ : Chart} (hχ : χ.IsSourceMinimal F)
    (hs : cellSchur F = cellSchur H) (hn : F.card = n + 1) (hH : IsConnectedSkew H)
    {ω : MarkedInner} (hω : ω.IsLegal) (hp : 2 ≤ ω.period) {s t : ℤ} (hph : ω.HasPhases s t)
    (hA : IsConnectedSkew A) (hFA : ∃ v, F = translate v (ω.compose A))
    (hY : Y ∈ edgeComponents (SkewRibbonPeriod.interior H))
    (hB : IsConnectedSkew B) (hYB : ∃ v, Y = translate v (ω.compose B))
    {j l : ℕ} (hj : 1 ≤ j) (hl : (↑(l + 1) : ℤ) = (j : ℤ) * ω.period)
    (hAspan : span A = j + span B + j)
    (hpos : minContent Y = minContent H + (j : ℤ) * ω.period)
    (hCut : HasPhysicalSquareCutBefore F (l + 1))
    (hSame : ∀ i < l + 1, (cellPhysicalCoframe (rotate F)).coeff i =
      (cellPhysicalCoframe F).coeff i) :
    ∃ ψ : Chart, ψ.ω = ω ∧ span ψ.D = j + span B + j ∧ ψ.IsProperLegal ∧ ψ.IsChartOf H ∧
      (2 ≤ ψ.D.card ∧ ψ.D.card ≤ n) ∧ (2 ≤ ψ.ω.E.card ∧ ψ.ω.E.card ≤ n) ∧
      H ∈ fiberClass cellSchur χ.ω (cellSchur χ.D) := by
  have hF := isConnectedSkew_of_isSourceMinimal hχ
  have hN := span_eq_of_cellSchur_eq hF hH hs
  have hspan : (span H : ℤ) = (↑(j + span B + j) : ℤ) * ω.period + ω.widthZ := by
    rw [← hN, (native_forward_words_of_chart hω hp hph hA hFA).1, hAspan]
  have hOut := single_anchor_balanced_words_of_source_square hF hH hs hω hp hph hA hFA hB hYB
    hl hAspan hCut hSame
  exact single_anchor_chart_of_returned_exteriors hJ hχ hs hn hH hω hp hph hY hB hYB
    hj hj hpos hspan hOut

/-- A whole-self-turn source supplies the balanced square without an
observation about either directed prefix of the specified mate. -/
theorem single_anchor_balanced_chart_of_self_turn_source {n : ℕ} (hJ : JointPackage n)
    {F H Y₀ Y A B : Diagram} {χ : Chart} (hχ : χ.IsSourceMinimal F)
    (hs : cellSchur F = cellSchur H) (hn : F.card = n + 1) (hH : IsConnectedSkew H)
    {ω : MarkedInner} (hω : ω.IsLegal) (hp : 2 ≤ ω.period) {s t : ℤ} (hph : ω.HasPhases s t)
    (hA : IsConnectedSkew A) (hFA : ∃ v, F = translate v (ω.compose A))
    (hY₀ : Y₀ ∈ edgeComponents (SkewRibbonPeriod.interior F))
    (hY : Y ∈ edgeComponents (SkewRibbonPeriod.interior H))
    (hB : IsConnectedSkew B) (hYB : ∃ v, Y = translate v (ω.compose B))
    {j : ℕ} (hj : 1 ≤ j) (hAspan : span A = j + span B + j)
    (hpos₀ : minContent Y₀ = minContent F + (j : ℤ) * ω.period)
    (hpos : minContent Y = minContent H + (j : ℤ) * ω.period)
    (hTurn : ∃ v, rotate F = translate v F) :
    ∃ ψ : Chart, ψ.ω = ω ∧ span ψ.D = j + span B + j ∧ ψ.IsProperLegal ∧ ψ.IsChartOf H ∧
      (2 ≤ ψ.D.card ∧ ψ.D.card ≤ n) ∧ (2 ≤ ψ.ω.E.card ∧ ψ.ω.E.card ≤ n) ∧
      H ∈ fiberClass cellSchur χ.ω (cellSchur χ.D) := by
  let a := j * ω.period.toNat
  let l := a - 1
  have hpCast := Int.toNat_of_nonneg hω.period_pos.le
  have hapos : 0 < a := Nat.mul_pos (by omega) (by omega)
  have hlN : l + 1 = a := Nat.sub_add_cancel (by omega)
  have hl : (↑(l + 1) : ℤ) = (j : ℤ) * ω.period := by
    rw [hlN]
    dsimp only [a]
    rw [Nat.cast_mul, hpCast]
  have hF := isConnectedSkew_of_isSourceMinimal hχ
  have hpos₀' : minContent Y₀ = minContent F + (↑(l + 1) : ℤ) := by rwa [hl]
  obtain ⟨_, _, hCut⟩ := single_anchor_actual_lower_cut hF hY₀ hpos₀'
  obtain ⟨v, hv⟩ := hTurn
  have hSame : cellPhysicalCoframe (rotate F) = cellPhysicalCoframe F := by
    rw [hv]
    exact cellPhysicalCoframe_translate hF v
  exact single_anchor_balanced_chart_of_source_square hJ hχ hs hn hH hω hp hph
    hA hFA hY hB hYB hj hl hAspan hpos hCut
    (fun i _ => congrArg (fun P : PhysicalCoframeField[X] => P.coeff i) hSame)

end SkewRestorationBash
