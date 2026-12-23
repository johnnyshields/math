/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Children.MatchedUpperOfBranch
import SkewRibbonRecognition.Completion.PreprocessingData

/-! The original parents and their common selector in `rt:preprocessing`. -/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.Plan SkewMarkedFactor SkewRibbonRecognition.Comparison

private theorem same_domino_of_schur {A B : Diagram} (hA : IsDomino A) (hB : IsDomino B)
    (hAB : cellSchur A = cellSchur B) : ∃ u, B = translate u A := by
  rcases hA.cellSchur with h | h
  · obtain ⟨s, hs⟩ := domino_of_cellSchur_hPos hA h
    obtain ⟨t, ht⟩ := domino_of_cellSchur_hPos hB (hAB.symm.trans h)
    exact ⟨t - s, by rw [hs, ht, translate_translate, sub_add_cancel]⟩
  · obtain ⟨s, hs⟩ := domino_of_cellSchur_elem hA h
    obtain ⟨t, ht⟩ := domino_of_cellSchur_elem hB (hAB.symm.trans h)
    exact ⟨t - s, by rw [hs, ht, translate_translate, sub_add_cancel]⟩

private theorem domino_antitranspose {A : Diagram} (hA : IsDomino A) :
    IsDomino (antitranspose A) := by
  obtain ⟨s, h | h⟩ := hA
  · rw [h, antitranspose_translate_eq]
    exact ⟨_, Or.inr rfl⟩
  · rw [h, antitranspose_translate_eq, antitranspose_antitranspose]
    exact ⟨_, Or.inl rfl⟩

/-- Both normalized sources have their full common upper data. The original first outer is
literally the outer of both displayed charts, up to the translations in `IsChartOf`.
The Boolean records whether the second whole parent was rotated. -/
structure CommonDominoUpper (F H : Diagram) (χ : Chart) (L : LandingData) : Prop where
  charts : ∃ (b : Bool) (ω ω' : MarkedInner) (u : ℤ × ℤ),
    IsDomino χ.D ∧ ω = χ.ω.translate u ∧ ω.IsLegal ∧ ω'.IsLegal ∧
    ω.E = normalize L.E ∧ ω'.E = normalize L.U ∧ ω.width = L.w ∧ ω'.width = L.w ∧
    ω.W = ω'.W ∧ ω.v = ω'.v ∧ ω.case = ω'.case ∧
    (Chart.mk χ.D ω).IsChartOf F ∧
    (Chart.mk χ.D ω').IsChartOf (if b then SkewGluing.rotate H else H)

private theorem common_domino_upper_aux {n : ℕ} {F H : Diagram} {χ ψ : Chart}
    (h : OriginalCharts n F H χ ψ) (hp : χ.period = ψ.period) (hψrib : IsRibbon ψ.D)
    (hwid : χ.ω.width = ψ.ω.width) (hDχ : IsDomino χ.D)
    {ω' : MarkedInner} (hω' : ω'.IsLegal) (hc : ω'.case = χ.ω.case)
    {u : ℤ × ℤ} (hE : (ψ.ω.translate u).E = ω'.E) (hw : (ψ.ω.translate u).width = ω'.width) :
    (Chart.mk χ.D ω').IsChartOf H := by
  classical
  have hFc := h.properF.2.2.2.isConnectedSkew_compose h.properF.1
  have hHc := h.properH.2.2.2.isConnectedSkew_compose h.properH.1
  obtain ⟨s, hs⟩ := h.minF.2.1
  obtain ⟨t, ht⟩ := h.minH.2.1
  have hSch := h.schur
  rw [hs, ht, cellSchur_translate, cellSchur_translate] at hSch
  have hspan := span_eq_of_cellSchur_eq hFc hHc hSch
  have hspF := span_parent_eq h.properF
  have hspH := span_parent_eq h.properH
  have hp' : χ.ω.period = ψ.ω.period := hp
  rw [hp', hwid, hDχ.span] at hspF
  have hspanZ : (span χ.parent : ℤ) = span ψ.parent := by exact_mod_cast hspan
  have hq := h.properH.2.2.2.period_pos
  have hD2 : span ψ.D = 2 := by
    have e : (span ψ.D : ℤ) * ψ.ω.period = 2 * ψ.ω.period := by
      norm_num at hspF
      rw [hspanZ, hspH] at hspF
      exact add_right_cancel hspF
    have e' := mul_right_cancel₀ hq.ne' e
    exact_mod_cast e'
  have hDψ := ribbon_two_isDomino hψrib (hψrib.2.trans hD2)
  have hη := MarkedInner.isLegal_translate u h.properH.2.2.2
  have hcat := same_category h.properF h.properH h.minF.2.1 h.minH.2.1 h.schur hp
  have finish : ∀ D, IsDomino D → cellSchur χ.D = cellSchur D →
      (ψ.ω.translate u).compose ψ.D = ω'.compose D → (Chart.mk χ.D ω').IsChartOf H := by
    intro D hD hsch hcomp
    obtain ⟨z, hz⟩ := same_domino_of_schur hDχ hD hsch
    have hA : ψ.parent = translate (-u + ω'.outerShift z) (ω'.compose χ.D) := by
      change ψ.ω.compose ψ.D = _
      have he := hcomp
      rw [MarkedInner.compose_translate, hz,
        MarkedInner.compose_translate_outer z hDχ.connected.2.1] at he
      rw [← SkewGluing.translate_translate, ← he, SkewGluing.translate_translate,
        neg_add_cancel, SkewGluing.translate_zero]
    refine ⟨t + (-u + ω'.outerShift z), ?_⟩
    change H = SkewGluing.translate _ (ω'.compose χ.D)
    rw [ht, hA, SkewGluing.translate_translate]
  have hord : ¬ χ.ω.case.IsMixed → adjustedOuter χ = adjustedOuter ψ := fun hχ =>
    (ordinary_normalizer_eq h.properF h.properH hχ (fun hψ => hχ (hcat.mpr hψ)) hp hSch).2.1
  rcases marks_same_inner hω' hη hE hw with he | ⟨-, ⟨ha, hb, hv⟩ | ⟨hb, ha, hv⟩⟩
  · have hec : ψ.ω.case = χ.ω.case := (congrArg MarkedInner.case he).trans hc
    refine finish ψ.D hDψ ?_ (by rw [he])
    by_cases hm : χ.ω.case.IsMixed
    · exact (mixed_readout h.properF h.properH hm (hcat.mp hm) h.ribbon hψrib hp hSch).2
    · have hQ := hord hm
      unfold adjustedOuter at hQ
      rw [hec] at hQ
      split_ifs at hQ
      · exact schurInvolution_involutive.injective hQ
      · exact hQ
  · -- The original second mark is (b), the transferred mark and the first mark are (a).
    have hχa : χ.ω.case = .a := hc.symm.trans ha
    have hψb : ψ.ω.case = .b := hb
    have hQ := hord (by simp [hχa, AttachCase.IsMixed])
    unfold adjustedOuter at hQ
    simp [hχa, hψb] at hQ
    refine finish _ (domino_antitranspose hDψ) ?_ ?_
    · rw [cellSchur_antitranspose]; exact hQ
    · simpa only [antitranspose_antitranspose] using
        (MarkedInner.compose_antitranspose_gauge
          (isConnectedSkew_antitranspose h.properH.1).2.1 hE.symm ha hb hv).symm
  · -- The original second mark is (a), the transferred mark and the first mark are (b).
    have hχb : χ.ω.case = .b := hc.symm.trans hb
    have hψa : ψ.ω.case = .a := ha
    have hQ := hord (by simp [hχb, AttachCase.IsMixed])
    unfold adjustedOuter at hQ
    simp [hχb, hψa] at hQ
    refine finish _ (domino_antitranspose hDψ) ?_ ?_
    · rw [cellSchur_antitranspose, ← hQ, schurInvolution_involutive]
    · exact MarkedInner.compose_antitranspose_gauge h.properH.1.2.1 hE ha hb hv

set_option maxHeartbeats 1600000 in
/-- The matched upper marks and the same actual domino, including a possible transport of the
second whole parent by rotation and the ordinary change of gauge. -/
theorem common_domino_upper_of_branch {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData}
    (hb : BranchCtx n F H χ ψ L) (hoff : ¬ MainFiber H χ) : CommonDominoUpper F H χ L := by
  classical
  obtain ⟨h, hp, hr, -, ⟨b, ⟨t, ht⟩, ⟨t', ht'⟩, hw⟩, -⟩ := hb
  have h2 : χ.D.card = 2 := by
    by_contra hne
    exact hoff (dominoProbeLarge n F H χ ψ h hp (by have := h.properF.2.1; omega))
  have hDχ := ribbon_two_isDomino h.ribbon h2
  let u := -(sw L.E) + t
  let ω := χ.ω.translate u
  let ω' : MarkedInner := ⟨normalize L.U, ω.W, ω.v, ω.case⟩
  have hω : ω.IsLegal := MarkedInner.isLegal_translate _ h.properF.2.2.2
  have hE : ω.E = normalize L.E := by
    change translate (-(sw L.E) + t) χ.ω.E = translate (-(sw L.E)) L.E
    rw [ht, translate_translate]
  have hwω : ω.width = L.w := by
    change (χ.ω.translate u).width = L.w
    rwa [MarkedInner.width_translate]
  have hω' : ω'.IsLegal := by
    apply (L.mark_transfer (u := ω.width) (by rw [hwω]; exact L.w_lt) ω.W ω.v ω.case rfl).mp
    have e : ω = MarkedInner.mk (normalize L.E) ω.W ω.v ω.case := by rw [← hE]
    rw [← e]
    exact hω
  have hF : (Chart.mk χ.D ω).IsChartOf F := by
    obtain ⟨z, hz⟩ := h.minF.2.1
    refine ⟨z - u, ?_⟩
    change F = translate (z - u) ((χ.ω.translate u).compose χ.D)
    rw [MarkedInner.compose_translate, translate_translate, sub_add_cancel]
    exact hz
  refine ⟨b, ω, ω', u, hDχ, rfl, hω, hω', hE, rfl, hwω, hwω, rfl, rfl, rfl, hF, ?_⟩
  have build : ∀ {H' : Diagram} {ψ' : Chart}, OriginalCharts n F H' χ ψ' → χ.period = ψ'.period →
      IsRibbon ψ'.D → ψ'.ω.width = χ.ω.width → L.U = translate t' ψ'.ω.E →
      (Chart.mk χ.D ω').IsChartOf H' := by
    intro H' ψ' hO hp' hR' hw' hU'
    let v := -(sw L.U) + t'
    have hE' : (ψ'.ω.translate v).E = ω'.E := by
      change translate (-(sw L.U) + t') ψ'.ω.E = translate (-(sw L.U)) L.U
      rw [hU', translate_translate]
    have hw'' : (ψ'.ω.translate v).width = ω'.width := by
      change (ψ'.ω.translate v).width = (χ.ω.translate u).width
      rw [MarkedInner.width_translate, MarkedInner.width_translate, hw']
    exact common_domino_upper_aux hO hp' hR' hw'.symm hDχ hω' rfl hE' hw''
  cases b
  · exact build h hp hr.1 hr.2.symm ht'
  · have hp' : χ.period = ψ.rotate.period := by
      change χ.period = ψ.ω.rotate.period
      rw [MarkedInner.period_rotate]; exact hp
    have hO := originalCharts_rotate_second h
    have hR := ribbonInheritance n F (SkewGluing.rotate H) χ ψ.rotate hO hp'
    exact build hO hp' hR.1 hR.2.symm ht'

set_option maxHeartbeats 1600000 in
/-- `rt:preprocessing` at the nonliteral landing, retaining both the normalized scalar comparison
pair and the literal common-selector presentations of the original parents. -/
theorem preprocessing_actual_upper {n : ℕ} {F H : Diagram} {χ ψ : Chart}
    (h : OriginalCharts n F H χ ψ) (hp : χ.period = ψ.period) :
    MainFiber H χ ∨ ∃ L : LandingData,
      BranchCtx n F H χ ψ L ∧ MatchedUpper L.normalizeV ∧ CommonDominoUpper F H χ L := by
  classical
  by_cases hf : MainFiber H χ
  · exact Or.inl hf
  rcases preprocessing_proved h hp with h' | ⟨L, t, t', η₂, hη, hE, hU, hw, hline⟩
  · exact Or.inl h'
  have hflip : ∀ {A B : Diagram} {z : ℤ × ℤ}, A = translate z B → B = translate (-z) A := by
    intro A B z hz
    rw [hz, translate_translate, neg_add_cancel, translate_zero]
  have hL : LandsOn χ ψ L := by
    rcases hη with rfl | rfl
    · exact ⟨false, ⟨-t, hflip hE⟩, ⟨-t', hflip hU⟩, hw.symm⟩
    · exact ⟨true, ⟨-t, hflip hE⟩, ⟨-t', hflip hU⟩, hw.symm⟩
  have harea : L.E.card < n := by
    rw [show L.E.card = χ.ω.E.card by rw [hE, SkewGluing.card_translate]]
    rw [← h.area]
    exact h.properF.inner_card_lt_of_chartOf h.minF.2.1
  have hb : BranchCtx n F H χ ψ L :=
    ⟨h, hp, ribbonInheritance n F H χ ψ h hp, hline, hL, harea⟩
  exact Or.inr ⟨L, hb, matchedUpper_of_branch hb hf, common_domino_upper_of_branch hb hf⟩

end SkewRibbonRecognition
