-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/RibbonNatives.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/RibbonNatives.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/RibbonNatives.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.CoreInterface
import SkewGluing.OlsonHarris.Plan.EdgeCase.Counts

/-!
# A native whose core is a line is a ribbon

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Reduction of the original comparison"
(`sec:reduction`, `prop:coprime-exit`): "a line core has area equal to span, and common-beta
deletion preserves both, so the native is a ribbon".

`interior_eq_empty_iff_card_eq_span`: a skew diagram has empty interior exactly when its area
equals its span.  `card_eq_span_of_line`: a connected row or column has area equal to span.
`native_ribbon_of_core_line`: if the core of a connected `E` is a line, `E` has empty interior.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

theorem interior_eq_empty_iff_card_eq_span {X : Diagram} (hX : IsSkew X) :
    interior X = ∅ ↔ X.card = span X := by
  have h := Plan.card_eq_span_add_countSE hX
  have e : (interior X).card = Plan.countSE X := rfl
  constructor
  · intro hi
    have : Plan.countSE X = 0 := by rw [← e, hi]; rfl
    omega
  · intro hc
    have : Plan.countSE X = 0 := by omega
    rw [← e] at this
    exact Finset.card_eq_zero.mp this

theorem card_eq_span_of_line {X : Diagram} (h : IsRowDiagram X ∨ IsColumnDiagram X) :
    X.card = span X := by
  unfold span contents
  symm
  apply Finset.card_image_of_injOn
  intro x hx y hy hxy
  simp only [content] at hxy
  rcases h with ⟨r, hr⟩ | ⟨c, hc⟩
  · exact Prod.ext (by rw [hr x hx, hr y hy]) (by have := hr x hx; have := hr y hy; omega)
  · exact Prod.ext (by have := hc x hx; have := hc y hy; omega) (by rw [hc x hx, hc y hy])

theorem native_ribbon_of_core_line {E : Diagram} (hE : IsConnectedSkew E) {u : ℤ × ℤ} {L : Diagram}
    (hL : L = translate u (coreDiagram E)) (hline : IsRowDiagram L ∨ IsColumnDiagram L) :
    interior E = ∅ := by
  have hcore : IsRowDiagram (coreDiagram E) ∨ IsColumnDiagram (coreDiagram E) := by
    have hsub : translate u (coreDiagram E) ⊆ L := by rw [hL]
    rcases hline with h | h
    · exact Or.inl (isRow_of_translate_subset hsub h)
    · exact Or.inr (isCol_of_translate_subset hsub h)
  have h1 := card_eq_span_of_line hcore
  rw [card_coreDiagram hE, span_coreDiagram hE] at h1
  exact (interior_eq_empty_iff_card_eq_span hE.1).2 h1

/-- **Coprime periods: both original natives are ribbons.**  On the cores of a comparison with
coprime periods, nothing is stripped and the core natives are lines, so `E` and `U` have empty
interior. -/
theorem coprime_natives_ribbon {n : ℕ} {F H : Diagram} {χ χ' : Chart}
    (hχ : χ.IsProperLegal) (hχ' : χ'.IsProperLegal) (hJ : JointBelow n) (hFn : F.card = n)
    (hFc : IsConnectedSkew F) (hHc : IsConnectedSkew H) (d : CoreChartPair F H χ χ')
    (hcop : Nat.Coprime χ.period.toNat χ'.period.toNat) (hq2 : 2 ≤ χ'.period.toNat)
    (hlt : χ'.period.toNat < χ.period.toNat) :
    interior χ.ω.E = ∅ ∧ interior χ'.ω.E = ∅ := by
  obtain ⟨ψ, ψ', -, -, -, -, -, -, -, -, -, -, ⟨u, hu⟩, ⟨u', hu'⟩, hax⟩ :=
    d.coprime_axis hχ hχ' hJ hFn hFc hHc hcop hq2 hlt
  have h1 : IsRowDiagram ψ.ω.E ∨ IsColumnDiagram ψ.ω.E := by
    rcases hax with ⟨a, -⟩ | ⟨a, -⟩
    · exact Or.inl a
    · exact Or.inr a
  have h2 : IsRowDiagram ψ'.ω.E ∨ IsColumnDiagram ψ'.ω.E := by
    rcases hax with ⟨-, a⟩ | ⟨-, a⟩
    · exact Or.inl a
    · exact Or.inr a
  exact ⟨native_ribbon_of_core_line hχ.2.2.2.1.1 hu h1,
    native_ribbon_of_core_line hχ'.2.2.2.1.1 hu' h2⟩

end SkewRibbonPeriod
