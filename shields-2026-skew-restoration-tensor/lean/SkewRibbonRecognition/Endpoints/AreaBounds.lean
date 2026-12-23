-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Endpoints/AreaBounds.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Endpoints/AreaBounds.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Endpoints/AreaBounds.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Endpoints.AreaFacts
import SkewRibbonRecognition.Endpoints.CopiesOverlap
import SkewRibbonRecognition.Endpoints.EndWindows

/-!
# The area bounds of the endpoint splices

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Endpoint scalars and ordinary
reflection" (`app:endpoints`, `ph:endpoint-splice`).

Both splices have strictly smaller area than the source `E = V ∘ J`.  The area of a splice is
`|cap| + |J|`; the caps have at most `|W|` cells; `|J| ≥ 2|W| + 1`; and `E` contains two translates of
`J` meeting in at most `|W|` cells, so `|E| ≥ 2|J| - |W|`.  Hence `|E| ≥ |J| + |W| + 1`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Endpoints

open SkewGluing SkewCofactorIndependence SkewCoframeRigidity SkewRibbonRecognition.Comparison

variable (L : LandingData) (hy : EndpointHyp L)

include hy

theorem endpoint_case_a : L.μ.case = .a := by
  have h := hy.finer_ordA
  unfold finerKind at h
  by_cases h0 : L.μ.width = 0
  · simp [h0] at h
  · simp only [h0, if_false] at h
    cases hc : L.μ.case <;> simp [hc] at h ⊢

omit hy in
theorem capB_card_le : (capB L).card ≤ L.μ.W.card := by
  unfold capB
  split_ifs
  · exact le_rfl
  · exact card_contentWindow_le _ _ _

omit hy in
theorem capD_card_le : (capD L).card ≤ L.μ.W.card := by
  unfold capD
  split_ifs
  · exact le_rfl
  · exact card_contentWindow_le _ _ _

/-- **`|E| ≥ |J| + |W| + 1`** for the source `E = V ∘ J`. -/
theorem endpoint_card_E_gt : L.μ.E.card + L.μ.W.card + 1 ≤ L.E.card := by
  have hWne := endpoint_nonempty L hy
  have hl : L.μ.IsLegalNonempty := ⟨L.legal, hWne⟩
  have h1 := two_mul_card_add_one_le hl
  have h2 := two_mul_card_le_compose hl hy.contacts (endpoint_case_a L hy) L.connV
    (by have := L.span_ge; omega)
  have : L.E = L.μ.compose L.V := rfl
  rw [this]
  omega

theorem endpoint_area_lt :
    BetaDiagram.area (spliceS L) < (L.E.card : ℤ) ∧ BetaDiagram.area (spliceT L) < (L.E.card : ℤ) := by
  obtain ⟨O, -⟩ := hy.upper
  have hWne := endpoint_nonempty L hy
  have hl : L.μ.IsLegalNonempty := ⟨L.legal, hWne⟩
  have hWc : IsConnectedSkew L.μ.W := hl.nonemptyMark.2.1
  have hwv : (L.w : ℤ) < L.μ.width := by exact_mod_cast hy.w_lt
  have hspan : (span L.μ.W : ℤ) = L.μ.width := rfl
  have hp : Pinches L (L.μ.width : ℤ) 0 :=
    pinches_of_original L hWne hy.contacts (by
      have : L.μ.widthZ = (L.μ.width : ℤ) := rfl
      omega) O
  obtain ⟨hBc, -⟩ := capB_connected L hWc hwv hspan hp
  obtain ⟨hDc, -⟩ := capD_connected L hWc hwv hspan hp
  have hEc : IsConnectedSkew L.μ.E := hl.isConnectedSkew_E
  have hbig := endpoint_card_E_gt L hy
  have hB := capB_card_le L
  have hD := capD_card_le L
  have aJ := betaWeight_profile hEc
  have aB := betaWeight_profile hBc
  have aD := betaWeight_profile hDc
  have hSdef : spliceS L = splice (betaDiagramOf (cellProfile (capD L)).2)
      (betaDiagramOf (cellProfile L.μ.E).2) (betaDiagramOf_isNorm _) (betaDiagramOf_isNorm _) := rfl
  have hTdef : spliceT L = splice (betaDiagramOf (cellProfile L.μ.E).2)
      (betaDiagramOf (cellProfile (capB L)).2) (betaDiagramOf_isNorm _) (betaDiagramOf_isNorm _) :=
    rfl
  have hS : BetaDiagram.area (spliceS L) = ((capD L).card : ℤ) + L.μ.E.card := by
    rw [hSdef]
    change betaWeight _ = _
    rw [betaWeight_splice, aD, aJ]
  have hT : BetaDiagram.area (spliceT L) = (L.μ.E.card : ℤ) + (capB L).card := by
    rw [hTdef]
    change betaWeight _ = _
    rw [betaWeight_splice, aB, aJ]
  rw [hS, hT]
  constructor <;> omega

end SkewRibbonRecognition.Endpoints
