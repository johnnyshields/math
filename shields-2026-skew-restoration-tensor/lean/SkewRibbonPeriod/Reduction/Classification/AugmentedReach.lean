-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/Classification/AugmentedReach.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/Classification/AugmentedReach.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/Classification/AugmentedReach.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.Classification.ProductCuts
import SkewGluing.MainTheorems

/-!
# Reachability in the rotation-augmented common-factor graph

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Strict descent and actual realization"
(`sec:descent`: "for ribbon parents, the classification of ribbon Schur equality by
composition-factor reversal, together with source-minimal domination ...").

`AugReach P X Y`: both are connected diagrams with Schur function `P` and their translation
classes are joined in `Γ⁺(P)`.  It is an equivalence relation, invariant under translating either
end, joined by an edge of a common final factor, and joined from a diagram to its rotation.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

/-- Both are connected diagrams of Schur function `P` and are joined in `Γ⁺(P)`. -/
def AugReach (P : Lambda) (X Y : Diagram) : Prop :=
  ∃ (hX : connectedClass P X) (hY : connectedClass P Y),
    (connectedRotationData P).augmented.Reachable (classOf ⟨X, hX⟩) (classOf ⟨Y, hY⟩)

theorem AugReach.refl {P : Lambda} {X : Diagram} (h : connectedClass P X) : AugReach P X X :=
  ⟨h, h, SimpleGraph.Reachable.refl _⟩

theorem AugReach.symm {P : Lambda} {X Y : Diagram} (h : AugReach P X Y) : AugReach P Y X := by
  obtain ⟨hX, hY, r⟩ := h
  exact ⟨hY, hX, r.symm⟩

theorem AugReach.trans {P : Lambda} {X Y Z : Diagram} (h : AugReach P X Y)
    (h' : AugReach P Y Z) : AugReach P X Z := by
  obtain ⟨hX, hY, r⟩ := h
  obtain ⟨hY', hZ, r'⟩ := h'
  exact ⟨hX, hZ, r.trans r'⟩

theorem AugReach.left {P : Lambda} {X Y : Diagram} (h : AugReach P X Y) : connectedClass P X :=
  h.1

theorem AugReach.right {P : Lambda} {X Y : Diagram} (h : AugReach P X Y) : connectedClass P Y :=
  h.2.1

theorem connectedClass_translate {P : Lambda} {X : Diagram} (h : connectedClass P X)
    (t : ℤ × ℤ) : connectedClass P (translate t X) :=
  ⟨isConnectedSkew_translate t h.1, (cellSchur_translate t X).trans h.2⟩

theorem AugReach.of_translate {P : Lambda} {X Y : Diagram} (h : connectedClass P X)
    (t : ℤ × ℤ) (e : Y = translate t X) : AugReach P X Y := by
  have hY : connectedClass P Y := by rw [e]; exact connectedClass_translate h t
  refine ⟨h, hY, ?_⟩
  have : classOf (⟨X, h⟩ : {F : Diagram // connectedClass P F}) = classOf ⟨Y, hY⟩ :=
    classOf_eq_iff.mpr ⟨t, e⟩
  rw [this]

theorem AugReach.congr {P : Lambda} {X Y X' Y' : Diagram} (h : AugReach P X Y) (t u : ℤ × ℤ)
    (hX : X' = translate t X) (hY : Y' = translate u Y) : AugReach P X' Y' :=
  ((AugReach.of_translate h.left t hX).symm.trans h).trans (AugReach.of_translate h.right u hY)

/-- A diagram is joined to its rotation. -/
theorem AugReach.rotate {P : Lambda} {X : Diagram} (h : connectedClass P X) :
    AugReach P X (SkewGluing.rotate X) := by
  have hR : connectedClass P (SkewGluing.rotate X) := connectedClass_rotate h
  refine ⟨h, hR, ?_⟩
  by_cases e : classOf (⟨X, h⟩ : {F : Diagram // connectedClass P F}) =
      classOf ⟨SkewGluing.rotate X, hR⟩
  · rw [e]
  · apply SimpleGraph.Adj.reachable
    refine Or.inr ?_
    exact (SimpleGraph.fromRel_adj _ _ _).mpr ⟨e, Or.inl rfl⟩

/-- Two connected diagrams of one class with a common final factor are joined. -/
theorem AugReach.of_commonFinalFactor {P : Lambda} {X Y : Diagram} (hX : connectedClass P X)
    (hY : connectedClass P Y) (h : HasCommonFinalFactor cellSchur X Y) : AugReach P X Y := by
  refine ⟨hX, hY, ?_⟩
  apply SimpleGraph.Adj.reachable
  exact Or.inl (classGraph_adj_iff.mpr h)

/-- Two diagrams of one connected class with proper legal charts of one inner, up to rotation,
and outers of one Schur function are joined. -/
theorem AugReach.of_charts {P : Lambda} {X Y : Diagram} (hX : connectedClass P X)
    (hY : connectedClass P Y) (χ₁ χ₂ : Chart) (p₁ : χ₁.IsProperLegal) (p₂ : χ₂.IsProperLegal)
    (c₁ : χ₁.IsChartOf X) (c₂ : χ₂.IsChartOf Y)
    (hω : χ₁.ω.EquivTranslate χ₂.ω ∨ χ₁.ω.rotate.EquivTranslate χ₂.ω)
    (hs : cellSchur χ₁.D = cellSchur χ₂.D) : AugReach P X Y := by
  by_cases e : ∃ t, Y = translate t X
  · obtain ⟨t, ht⟩ := e
    exact AugReach.of_translate hX t ht
  · exact AugReach.of_commonFinalFactor hX hY ⟨e, χ₁, χ₂, p₁, p₂, c₁, c₂, hω, hs⟩

end SkewRibbonPeriod
