/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Classification.Statements
import SkewGluing.OlsonHarris
import SkewGluing.OlsonHarris.Plan.MarkFacts
import SkewGluing.Invariance

/-!
# Products of legal marks and sufficiency in `thm:connected`(i)

Legal products are connected, products commute with translating the first factor, and two
related presentations have the same skew Schur function (`thm:connected`(i), sufficiency).  The
last uses the Olson-Harris composition and half-turn theorems.
-/

namespace SkewExistenceAyb.Classification

open SkewGluing

theorem IsTranslate.refl (F : Diagram) : IsTranslate F F := ⟨0, translate_zero.symm⟩

theorem IsTranslate.symm {F G : Diagram} (h : IsTranslate F G) : IsTranslate G F := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨-t, by rw [translate_translate, neg_add_cancel, translate_zero]⟩

theorem IsTranslate.trans {F G H : Diagram} (h₁ : IsTranslate F G) (h₂ : IsTranslate G H) :
    IsTranslate F H := by
  obtain ⟨t, rfl⟩ := h₁
  obtain ⟨u, rfl⟩ := h₂
  exact ⟨t + u, by rw [translate_translate, add_comm]⟩

theorem IsTranslate.cellSchur_eq {F G : Diagram} (h : IsTranslate F G) :
    cellSchur G = cellSchur F := by
  obtain ⟨t, rfl⟩ := h
  exact cellSchur_translate t F

theorem IsTranslate.isConnectedSkew {F G : Diagram} (h : IsTranslate F G)
    (hF : IsConnectedSkew F) : IsConnectedSkew G := by
  obtain ⟨t, rfl⟩ := h
  exact isConnectedSkew_translate t hF

@[simp] theorem product_nil (D : Diagram) : product D [] = D := rfl

@[simp] theorem product_cons (D : Diagram) (ω : MarkedInner) (l : List MarkedInner) :
    product D (ω :: l) = product (ω.compose D) l := rfl

theorem product_append_singleton (D : Diagram) (l : List MarkedInner) (ω : MarkedInner) :
    product D (l ++ [ω]) = ω.compose (product D l) := by
  simp [product]

theorem isConnectedSkew_product {D : Diagram} {l : List MarkedInner} (hD : IsConnectedSkew D)
    (hl : ∀ ω ∈ l, ω.IsLegal) : IsConnectedSkew (product D l) := by
  induction l generalizing D with
  | nil => exact hD
  | cons ω l ih =>
    exact ih ((hl ω (by simp)).isConnectedSkew_compose hD) fun ω' h => hl ω' (by simp [h])

/-- Translating the outer factor translates the composite. -/
theorem IsTranslate.compose {D D' : Diagram} (h : IsTranslate D D') (hD : D.Nonempty)
    (ω : MarkedInner) : IsTranslate (ω.compose D) (ω.compose D') := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨_, MarkedInner.compose_translate_outer t hD ω⟩

/-- Related lists of legal marks over outers with one function give composites with one
function. -/
theorem cellSchur_product_eq {l l' : List MarkedInner}
    (h : List.Forall₂ (fun ω ω' => ω' = ω ∨ ω' = ω.rotate) l l') (hl : ∀ ω ∈ l, ω.IsLegal)
    {D D' : Diagram} (hD : IsConnectedSkew D) (hD' : IsConnectedSkew D')
    (hs : cellSchur D = cellSchur D') : cellSchur (product D l) = cellSchur (product D' l') := by
  induction h generalizing D D' with
  | nil => exact hs
  | @cons ω ω' l l' hω _ ih =>
    have hleg : ω.IsLegal := hl ω (by simp)
    have hleg' : ω'.IsLegal := by
      rcases hω with rfl | rfl
      · exact hleg
      · exact MarkedInner.isLegal_rotate hleg
    refine ih (fun ω'' h'' => hl ω'' (by simp [h''])) (hleg.isConnectedSkew_compose hD)
      (hleg'.isConnectedSkew_compose hD') ?_
    rcases hω with rfl | rfl
    · exact cellSchur_compose_eq hleg hD hD' hs
    · exact cellSchur_compose_eq_rotate_compose hleg hD hD' hs

/-- Two related presentations have the same skew Schur function, when the first is legal. -/
theorem Presentation.Related.cellSchur_diagram_eq {P Q : Presentation} (h : P.Related Q)
    (hP : P.IsLegal) : cellSchur P.diagram = cellSchur Q.diagram := by
  obtain ⟨hfirst, hmarks⟩ := h
  have hfirst' : IsConnectedSkew Q.first ∧ cellSchur P.first = cellSchur Q.first := by
    rcases hfirst with h | h <;> rw [h]
    · exact ⟨hP.1, rfl⟩
    · exact ⟨isConnectedSkew_rotate hP.1, (cellSchur_rotate _).symm⟩
  exact cellSchur_product_eq hmarks hP.2 hP.1 hfirst'.1 hfirst'.2

/-- **`thm:connected`(i), sufficiency.** -/
theorem cellSchur_eq_of_presentations {F G : Diagram} {P Q : Presentation} (hP : P.IsLegal)
    (hPQ : P.Related Q) (hF : P.Presents F) (hG : Q.Presents G) : cellSchur F = cellSchur G := by
  rw [IsTranslate.cellSchur_eq hF, IsTranslate.cellSchur_eq hG]
  exact hPQ.cellSchur_diagram_eq hP

end SkewExistenceAyb.Classification
