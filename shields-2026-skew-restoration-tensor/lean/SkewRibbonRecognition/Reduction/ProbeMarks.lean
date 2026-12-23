-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Reduction/ProbeMarks.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Reduction/ProbeMarks.lean
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Reduction/ProbeMarks.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Reduction.Defs
import SkewRibbonRecognition.Reduction.PrefixDomino
import SkewRibbonRecognition.Charts.Bridge
import SkewRibbonRecognition.Charts.GluingInputs

/-!
# From a matching probe to equal marks

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Factor readout and the two-copy
reduction", subsection "Why the remaining original outer has two cells" (`sec:reduction`,
`rt:domino-probe`): the composition of a domino of the original outer is a strict subset of the
original parent; outer-independent minimality makes the probe chart source-minimal; lower full-fiber
transport puts the mate probe in its prescribed fiber; same-parent equal-period comparison then
identifies the marked inners up to translation, rotation and the ordinary gauge.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.Plan SkewRibbonPeriod SkewGluing.MarkedInner

/-- The prefix domino of the original outer. -/
noncomputable def probeDomino (χ : Chart) : Diagram :=
  χ.D.filter (fun x => content x ≤ minContent χ.D + 1)

/-- **The marks of two charts with matching probes agree up to translation, rotation and the
ordinary gauge.**  `Dom` is a domino outer of the first chart whose composition is strictly smaller
than the original parent, and `DH` a connected outer on the second chart's mark whose composition
has the same function. -/
theorem probe_marks_of_area {n : ℕ} {F H : Diagram} {χ ψ : Chart} (h : OriginalCharts n F H χ ψ)
    (hp : χ.period = ψ.period) {Dom : Diagram} (hDom : IsDomino Dom)
    (hlt : (χ.ω.compose Dom).card < n) {DH : Diagram} (hDH : IsConnectedSkew DH)
    (hmatch : cellSchur (χ.ω.compose Dom) = cellSchur (ψ.ω.compose DH)) :
    ∃ (ω' : MarkedInner) (δ : ℤ × ℤ), (ω' = χ.ω ∨ ω' = χ.ω.rotate) ∧
      ω'.E = translate δ ψ.ω.E ∧
      (ω' = ψ.ω.translate δ ∨
        (0 < ψ.ω.width ∧
          ((ψ.ω.case = .a ∧ ω'.case = .b ∧ ψ.ω.v = ω'.v + eCell) ∨
            (ψ.ω.case = .b ∧ ω'.case = .a ∧ ω'.v = ψ.ω.v + eCell)))) := by
  have hχp := h.properF
  have hψp := h.properH
  have hωl : χ.ω.IsLegal := hχp.2.2.2
  have hDc : IsConnectedSkew Dom := hDom.connected
  have hD2 : Dom.card = 2 := hDom.card
  have hPrc : IsConnectedSkew (χ.ω.compose Dom) := hωl.isConnectedSkew_compose hDc
  obtain ⟨t, ht⟩ := h.minF.2.1
  have hFconn : IsConnectedSkew F := by
    rw [ht]; exact isConnectedSkew_translate t (hωl.isConnectedSkew_compose h.ribbon.1)
  have hmin : χ.IsSourceMinimal χ.parent :=
    (Chart.isSourceMinimal_translate_iff χ χ.parent t).mp (ht ▸ h.minF)
  have hnl : ¬ LineInner χ.ω := fun hl =>
    h.noLine F ⟨hFconn, rfl⟩ ⟨χ, hχp, h.minF.2.1, hl⟩
  have hmd := hmin.outer_independent hnl hDc (by omega)
  have hlow := (lower_full_all h.joint hPrc hlt).1 (⟨Dom, χ.ω⟩ : Chart) hmd
    (ψ.ω.compose DH)
  have hψl : ψ.ω.IsLegal := hψp.2.2.2
  have hmem := hlow.mp ⟨hψl.isConnectedSkew_compose hDH, hmatch.symm⟩
  obtain ⟨F', ⟨A, hA, hA2, hAs, hF'⟩, t', hFt⟩ := hmem
  have hq : ψ.ω.period = χ.ω.period := hp.symm
  have key : ∀ ω' : MarkedInner, ω'.IsLegal → ω'.period = ψ.ω.period → F' = ω'.compose A →
      ∃ δ : ℤ × ℤ, ω'.E = translate δ ψ.ω.E ∧
        (ω' = ψ.ω.translate δ ∨
          (0 < ψ.ω.width ∧
            ((ψ.ω.case = .a ∧ ω'.case = .b ∧ ψ.ω.v = ω'.v + eCell) ∨
              (ψ.ω.case = .b ∧ ω'.case = .a ∧ ω'.v = ψ.ω.v + eCell)))) := by
    intro ω' hω'l hper hFeq
    have hF2 : ω'.compose A = translate (-t') (ψ.ω.compose DH) := by
      rw [← hFeq, hFt, SkewGluing.translate_translate, neg_add_cancel, SkewGluing.translate_zero]
    obtain ⟨δ, hδ, hc⟩ := MarkedInner.IsLegal.equal_periods_outer hψl hω'l hDH hA hper hF2
    refine ⟨δ, hδ, ?_⟩
    rcases hc with ⟨h1, -⟩ | ⟨h1, h2, -⟩
    · exact Or.inl h1
    · exact Or.inr ⟨h1, h2⟩
  rcases hF' with hF' | hF'
  · obtain ⟨δ, hδ, hr⟩ := key χ.ω hωl hq.symm hF'
    exact ⟨χ.ω, δ, Or.inl rfl, hδ, hr⟩
  · obtain ⟨δ, hδ, hr⟩ := key χ.ω.rotate (SkewGluing.MarkedInner.isLegal_rotate hωl)
      (by rw [period_rotate]; exact hq.symm) hF'
    exact ⟨χ.ω.rotate, δ, Or.inr rfl, hδ, hr⟩

/-- The composition of the prefix domino of the original outer is a strict subset of the parent,
hence has smaller area. -/
theorem probeDomino_area_lt {n : ℕ} {F H : Diagram} {χ ψ : Chart} (h : OriginalCharts n F H χ ψ)
    (h3 : 3 ≤ χ.D.card) : (χ.ω.compose (probeDomino χ)).card < n := by
  have hωl : χ.ω.IsLegal := h.properF.2.2.2
  have hDom : IsDomino (probeDomino χ) := prefix_domino h.ribbon (by omega)
  have hDc := hDom.connected
  have hsub : χ.ω.compose (probeDomino χ) ⊆ χ.parent := by
    refine compose_prefix_subset χ.ω (D := χ.D) hDc.2.1 (K := minContent χ.D + 1) ?_ ?_
    · intro x hx
      simp only [probeDomino, Finset.mem_filter]
      exact ⟨fun hxD => ⟨hxD, hx⟩, fun hxD => hxD.1⟩
    · intro x hx
      simp only [probeDomino, Finset.mem_filter] at hx
      exact hx.2
  obtain ⟨t, ht⟩ := h.minF.2.1
  have hcardF : F.card = χ.parent.card := by rw [ht, card_translate]
  have hspanP : (span (χ.ω.compose (probeDomino χ)) : ℤ) = 2 * χ.ω.period + χ.ω.width := by
    rw [span_compose hDc hωl, hDom.span]; push_cast; ring
  have hspanF : (span χ.parent : ℤ) = (χ.D.card : ℤ) * χ.ω.period + χ.ω.width := by
    have := span_compose h.ribbon.1 hωl
    rw [← h.ribbon.2] at this
    exact this
  have hpp := hωl.period_pos
  have hne : χ.ω.compose (probeDomino χ) ≠ χ.parent := by
    intro heq
    have : (span (χ.ω.compose (probeDomino χ)) : ℤ) = span χ.parent := by rw [heq]
    rw [hspanP, hspanF] at this
    have h3' : (3 : ℤ) ≤ χ.D.card := by exact_mod_cast h3
    nlinarith
  rw [← h.area, hcardF]
  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)

theorem probe_marks {n : ℕ} {F H : Diagram} {χ ψ : Chart} (h : OriginalCharts n F H χ ψ)
    (hp : χ.period = ψ.period) (h3 : 3 ≤ χ.D.card) {DH : Diagram} (hDH : IsConnectedSkew DH)
    (hDH2 : DH.card = 2)
    (hmatch : cellSchur (χ.ω.compose (probeDomino χ)) = cellSchur (ψ.ω.compose DH)) :
    ∃ (ω' : MarkedInner) (δ : ℤ × ℤ), (ω' = χ.ω ∨ ω' = χ.ω.rotate) ∧
      ω'.E = translate δ ψ.ω.E ∧
      (ω' = ψ.ω.translate δ ∨
        (0 < ψ.ω.width ∧
          ((ψ.ω.case = .a ∧ ω'.case = .b ∧ ψ.ω.v = ω'.v + eCell) ∨
            (ψ.ω.case = .b ∧ ω'.case = .a ∧ ω'.v = ψ.ω.v + eCell)))) :=
  probe_marks_of_area h hp (prefix_domino h.ribbon (by omega)) (probeDomino_area_lt h h3) hDH hmatch

end SkewRibbonRecognition
