/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/FiberClassAssembly.lean (cited tensor)
import SkewGluing.OlsonHarris.Frontier
import SkewGluing.EqualPeriods
import SkewRibbonPeriod.Faithful.Faithful
import SkewRestorationTensor.ChartWordBounds
import SkewRestorationTensor.SchurClass

/-!
# Identifying the prescribed marked fiber

Formalizes the assembly of `cor:fiber` from a chart on each specified mate and the literal-inner
alternative. The ordinary gauge and the transported half-turn reduce the reverse inclusion to
fixed-mark faithfulness; the forward inclusion uses the composition theorem of Olson-Harris.
-/

namespace SkewRestorationTensor

open SkewGluing

private theorem empty_legal_eq_horizontal {ω : MarkedInner} (hω : ω.IsLegal) (hW : ω.W = ∅) :
    ω = emptyMarkH ω.E := by
  obtain ⟨hw, hv, hc⟩ := (show ω.IsLegalEmpty from ⟨hω, hW⟩).isEmptyMark
  cases ω
  simp_all [emptyMarkH]

/-- On one literal inner, legal equal-pitch marks agree or differ by the ordinary gauge. -/
theorem fixed_inner_marks {ω η : MarkedInner} (hω : ω.IsLegal) (hη : η.IsLegal)
    (hE : η.E = ω.E) (hp : η.period = ω.period) :
    η = ω ∨ (ω.case = .a ∧ η.case = .b ∧ ω.v = η.v + eCell) ∨
      (ω.case = .b ∧ η.case = .a ∧ η.v = ω.v + eCell) := by
  have hw : η.width = ω.width := by
    have h := hη.1.span_eq
    rw [hE, hp] at h
    have e := hω.1.span_eq
    omega
  by_cases hW : ω.W = ∅
  · left
    have hWη : η.W = ∅ := by
      by_contra hn
      have h0 := MarkedInner.width_eq_zero_of_eq_empty hW
      have h1 := hη.width_pos_of_nonempty (Finset.nonempty_iff_ne_empty.mpr hn)
      omega
    rw [empty_legal_eq_horizontal hη hWη, empty_legal_eq_horizontal hω hW, hE]
  · have hWω := Finset.nonempty_iff_ne_empty.mpr hW
    have hWη : η.W.Nonempty := by
      by_contra hn
      have h0 := MarkedInner.width_eq_zero_of_eq_empty (Finset.not_nonempty_iff_eq_empty.mp hn)
      have h1 := hω.width_pos_of_nonempty hWω
      omega
    rcases hω.displacement_adjacent hη hWω hWη hE hw with he | he | he
    · exact Or.inl (hω.eq_of_displacement hη hWω hWη hE he)
    · have ⟨hωa, hηa⟩ := hω.double_cases hη hWω hWη hE hw he
      exact Or.inr (Or.inr ⟨hωa, hηa, he⟩)
    · have ⟨hηa, hωa⟩ := hη.double_cases hω hWη hWω hE.symm hw.symm he
      exact Or.inr (Or.inl ⟨hωa, hηa, he⟩)

private theorem fiberClass_rotate_mark (ω : MarkedInner) (s : Lambda) :
    fiberClass cellSchur ω.rotate s = fiberClass cellSchur ω s := by
  have e : fiber cellSchur ω.rotate s = fiber cellSchur ω s := by
    ext B
    simp only [fiber, Set.mem_ofPred_eq, MarkedInner.rotate_rotate, or_comm]
  unfold fiberClass
  rw [e]

/-- At equal pitch a translated literal inner admits the source mark after an ordinary change
of outer, without requiring the two parents to be Schur-equivalent. -/
theorem fixed_inner_parent_with_mark {χ ψ : Chart} (hχ : χ.IsProperLegal) (hψ : ψ.IsProperLegal)
    (hp : ψ.period = χ.period) {t : ℤ × ℤ} (hE : ψ.ω.E = translate t χ.ω.E) :
    ∃ B, IsConnectedSkew B ∧ 2 ≤ B.card ∧ ψ.parent = translate t (χ.ω.compose B) := by
  have transport (B : Diagram) : (χ.ω.translate t).compose B = translate t (χ.ω.compose B) :=
    MarkedInner.compose_translate t B χ.ω
  have legal := MarkedInner.isLegal_translate t hχ.2.2.2
  have ha : IsConnectedSkew (antitranspose ψ.D) := isConnectedSkew_antitranspose hψ.1
  have hcard : 2 ≤ (antitranspose ψ.D).card := by rw [card_antitranspose]; exact hψ.2.1
  rcases fixed_inner_marks legal hψ.2.2.2 hE hp with e | e | e
  · refine ⟨ψ.D, hψ.1, hψ.2.1, ?_⟩
    change ψ.ω.compose ψ.D = _
    rw [e, transport]
  · obtain ⟨hA, hB, hv⟩ := e
    have e' := MarkedInner.compose_antitranspose_gauge (D := antitranspose ψ.D)
      ha.2.1 (ωa := χ.ω.translate t) (ωb := ψ.ω) hE.symm hA hB hv
    rw [antitranspose_antitranspose, transport] at e'
    exact ⟨_, ha, hcard, e'.symm⟩
  · obtain ⟨hB, hA, hv⟩ := e
    have e' := MarkedInner.compose_antitranspose_gauge (D := ψ.D)
      hψ.1.2.1 (ωa := ψ.ω) (ωb := χ.ω.translate t) hE hA hB hv
    rw [transport] at e'
    exact ⟨_, ha, hcard, e'⟩

/-- Two Schur-equal equal-pitch charts whose literal inners are translates determine the same
prescribed branch, after the ordinary gauge when needed. -/
theorem fixed_inner_parent_mem_fiber {χ ψ : Chart} (hχ : χ.IsProperLegal) (hψ : ψ.IsProperLegal)
    (hp : ψ.period = χ.period) {t : ℤ × ℤ} (hE : ψ.ω.E = translate t χ.ω.E)
    (hs : cellSchur ψ.parent = cellSchur χ.parent) :
    ψ.parent ∈ fiberClass cellSchur χ.ω (cellSchur χ.D) := by
  obtain ⟨B, hB, hcard, hComp⟩ := fixed_inner_parent_with_mark hχ hψ hp hE
  have he : cellSchur (χ.ω.compose B) = cellSchur (χ.ω.compose χ.D) := by
    rw [← cellSchur_translate t (χ.ω.compose B), ← hComp]
    exact hs
  have h := SkewRibbonPeriod.faithful hχ.2.2.2 hB hχ.1 he
  exact ⟨χ.ω.compose B, ⟨B, hB, hcard, h, Or.inl rfl⟩, t, hComp⟩

private theorem fiber_member_schur {χ : Chart} (hχ : χ.IsProperLegal) {H : Diagram}
    (hH : H ∈ fiberClass cellSchur χ.ω (cellSchur χ.D)) :
    connectedClass (cellSchur χ.parent) H := by
  obtain ⟨F, ⟨A, hA, _, hS, rfl | rfl⟩, t, rfl⟩ := hH
  · refine ⟨isConnectedSkew_translate t (hχ.2.2.2.isConnectedSkew_compose hA), ?_⟩
    rw [cellSchur_translate]
    exact olsonHarrisComposition χ.ω hχ.2.2.2 A χ.D hA hχ.1 hS
  · have hlegal := MarkedInner.isLegal_rotate hχ.2.2.2
    refine ⟨isConnectedSkew_translate t (hlegal.isConnectedSkew_compose hA), ?_⟩
    rw [cellSchur_translate]
    have hr := MarkedInner.rotate_compose (isConnectedSkew_rotate hA).2.1 χ.ω
    rw [rotate_rotate] at hr
    rw [hr, cellSchur_rotate]
    exact olsonHarrisComposition χ.ω hχ.2.2.2 (rotate A) χ.D (isConnectedSkew_rotate hA) hχ.1
      ((cellSchur_rotate A).trans hS)

/-- The prescribed marked-fiber equality follows from restoration and literal-inner comparison.
The two supplied statements are the exact uses of the two headline theorems. -/
theorem fiber_class_eq_of_chart_comparison {χ : Chart} (hχ : χ.IsProperLegal)
    (restore : ∀ H, connectedClass (cellSchur χ.parent) H →
      ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H ∧ ψ.period = χ.period)
    (compare : ∀ (H : Diagram) (ψ : Chart),
      connectedClass (cellSchur χ.parent) H → ψ.IsProperLegal → ψ.IsChartOf H →
      ψ.period = χ.period → ∃ t, ψ.ω.E = translate t χ.ω.E ∨ ψ.ω.E = translate t (rotate χ.ω.E)) :
    {H | connectedClass (cellSchur χ.parent) H} = fiberClass cellSchur χ.ω (cellSchur χ.D) := by
  ext H
  constructor
  · intro hH
    obtain ⟨ψ, hψ, ⟨v, hv⟩, hp⟩ := restore H hH
    have hS := hH.2
    rw [hv, cellSchur_translate] at hS
    have lift {ω : MarkedInner} {s : Lambda} (he : ψ.parent ∈ fiberClass cellSchur ω s) :
        H ∈ fiberClass cellSchur ω s := by
      obtain ⟨Y, hY, u, hu⟩ := he
      exact ⟨Y, hY, v + u, by rw [hv, hu, translate_translate]⟩
    obtain ⟨t, hE | hE⟩ := compare H ψ hH hψ ⟨v, hv⟩ hp
    · exact lift (fixed_inner_parent_mem_fiber hχ hψ hp hE hS)
    · have hR : cellSchur ψ.parent = cellSchur χ.rotate.parent := by
        rw [Chart.parent_rotate hχ, cellSchur_rotate]; exact hS
      have hM := fixed_inner_parent_mem_fiber hχ.rotate hψ hp hE hR
      change ψ.parent ∈ fiberClass cellSchur χ.ω.rotate (cellSchur (rotate χ.D)) at hM
      rw [fiberClass_rotate_mark, cellSchur_rotate] at hM
      exact lift hM
  · exact fiber_member_schur hχ

/-- A divisor-free inner gives the prescribed fiber as soon as restoration and the one-step
divisor production are available. No iteration of the divisor theorem or inner Schur equality
is used in this implication. -/
theorem fiber_class_eq_of_divisor_free_and_step {χ : Chart} {p : ℕ}
    (hχ : χ.IsProperLegal) (hp : χ.period = p)
    (free : ∀ g, g ∣ p → 1 < g → g < p → ¬ HasProperPitch χ.ω.E g)
    (restore : ∀ H, connectedClass (cellSchur χ.parent) H →
      ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H ∧ ψ.period = p)
    (step : ∀ (H : Diagram) (ψ : Chart), connectedClass (cellSchur χ.parent) H →
      ψ.IsProperLegal → ψ.IsChartOf H →
      ψ.period = p → (¬ ∃ t, ψ.ω.E = translate t χ.ω.E ∨
        ψ.ω.E = translate t (rotate χ.ω.E)) →
      ∃ g, g ∣ p ∧ 1 < g ∧ g < p ∧ HasProperPitch χ.parent g) :
    {H | connectedClass (cellSchur χ.parent) H} = fiberClass cellSchur χ.ω (cellSchur χ.D) := by
  have hF := hχ.2.2.2.isConnectedSkew_compose hχ.1
  have hch : χ.IsChartOf χ.parent := ⟨0, translate_zero.symm⟩
  apply fiber_class_eq_of_chart_comparison hχ
  · intro H hH
    obtain ⟨ψ, hψ, hchart, hψp⟩ := restore H hH
    exact ⟨ψ, hψ, hchart, hψp.trans hp.symm⟩
  · intro H ψ hH hψ hchart hψp
    by_contra he
    obtain ⟨g, hd, hg, hgp, hgF⟩ := step H ψ hH hψ hchart (hψp.trans hp) he
    exact free g hd hg hgp ((properPitch_parent_iff_inner hF hχ hch hp hg hgp hd).mp hgF)

open scoped Classical in
/-- Once the whole connected class is identified with the marked fiber, its cardinality
has exactly the asserted dependence on rotation of the inner. -/
theorem normalized_class_ncard_of_fiber_eq {χ : Chart} (hχ : χ.IsProperLegal)
    (hf : {H | connectedClass (cellSchur χ.parent) H} = fiberClass cellSchur χ.ω (cellSchur χ.D)) :
    (normalizedSchurClass χ.parent).ncard =
      if (∃ t, rotate χ.ω.E = translate t χ.ω.E)
      then (normalizedSchurClass χ.D).ncard else 2 * (normalizedSchurClass χ.D).ncard := by
  have hF (H : Diagram) : H ∈ fiberClass cellSchur χ.ω (cellSchur χ.D) ↔
      connectedClass (cellSchur χ.parent) H := by simp only [← hf, Set.mem_ofPred_eq]
  have he : normalizedSchurClass χ.parent = normalizedMarkedFiber χ.ω χ.D := by
    ext H
    simp [normalizedSchurClass, normalizedMarkedFiber, hF, connectedClass, and_assoc]
  rw [he]
  exact normalized_marked_fiber_ncard hχ.2.2.2 hχ.1 hχ.2.1
end SkewRestorationTensor
