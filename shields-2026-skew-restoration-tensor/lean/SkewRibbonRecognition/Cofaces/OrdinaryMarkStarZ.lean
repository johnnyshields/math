-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/OrdinaryMarkStarZ.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/OrdinaryMarkStarZ.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/OrdinaryMarkStarZ.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.OrdinaryMarkTopZ
import SkewRibbonRecognition.Cofaces.OrdinaryMarkSolveStar

/-!
# The high mark solve at the two-copy diagram

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-two-copy` ("the true high mark
solve"): the coordinate of the half-turn of `Z = Row₂ ∘_μ J` at its column `v - s` is
`g_t^* = Γ / A_{v,t}(W)`.

* `ordinary_mark_solve_star_Z`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ} (hph : μ.IsPhases s t)
  (hW : μ.W.Nonempty)
include hl hc hph hW

theorem lowerNormalizer_rotate_eq_upper :
    lowerNormalizer μ.rotate.W (μ.widthZ - t) (μ.widthZ - s) =
      upperNormalizer μ.W s t μ.width := by
  have hWc := pivot_connected_W hl hc hph hW
  have hspanU : span μ.upper = μ.width := by
    change span (translate μ.v μ.W) = span μ.W
    exact span_translate _
  have hcof : ∀ x y : ℤ, markCofactor μ.rotate.W x y = markCofactor μ.W (μ.widthZ - y)
      (μ.widthZ - x) := by
    intro x y
    change diagramAdj (rotate μ.upper) x y = _
    have hU : IsConnectedSkew μ.upper := isConnectedSkew_translate _ hWc
    rw [diagramAdj_rotate hU, hspanU]
    change diagramAdj (translate μ.v μ.W) _ _ = _
    rw [diagramAdj_translate hWc]
    rfl
  unfold lowerNormalizer upperNormalizer markGamma
  rw [hcof, hcof]
  simp
  rfl

theorem ordinary_mark_solve_star_Z :
    mixedGt (SkewGluing.rotate (twoCopy μ)) (μ.widthZ - s) = upperNormalizer μ.W s t μ.width := by
  classical
  have hl' : μ.rotate.IsLegal := MarkedInner.isLegal_rotate hl
  have hc' : μ.rotate.case = .a := by
    change μ.case.rotate = .a
    rw [hc]; rfl
  have hph' := isPhases_rotate (⟨hl, hW⟩ : μ.IsLegalNonempty) hph
  have hW' : μ.rotate.W.Nonempty := MarkedInner.rotate_W_nonempty hW
  have hJ' : IsConnectedSkew μ.rotate.E := hl'.1.1
  obtain ⟨hs1', hsv', ht0', htv', -⟩ := ordWords hl' hW' hc' hph'
  obtain ⟨hX, hY, hs⟩ := ordinary_mark_lists hl' hc' hph' hW'
  obtain ⟨hAne, hGE, -⟩ := ordinary_mark_solve hl' hc' hph' hW'
  have hwid : (μ.rotate.width : ℤ) = μ.width := by rw [MarkedInner.width_rotate]
  obtain ⟨-, hG, -⟩ := mark_solve_lists (cellProfile (SkewGluing.rotate (twoCopy μ))).2
    (cellProfile μ.rotate.W).2 (v := μ.rotate.width) (s := μ.widthZ - t)
    (fun y => by
      rw [hX y]
      refine or_congr_right (and_congr_left fun hy => ?_)
      exact (rowsZrot_le_v hl hc hph hW y (by omega)).symm)
    (fun y => by
      rw [hY y]
      refine or_congr_right (and_congr_left fun hy => ?_)
      exact (colsZrot_le_v hl hc hph hW y (by omega)).symm)
    (fun i hi => by
      obtain ⟨i', hi'⟩ := (rowsZrot_le_v hl hc hph hW (μ.widthZ - t) (by
        have : (μ.widthZ : ℤ) = μ.width := rfl
        omega)).mp ⟨i, hi⟩
      exact hs i' hi') hsv'
  have hlow : mixedGt (SkewGluing.rotate (twoCopy μ)) (μ.widthZ - s) =
      lowerNormalizer μ.rotate.W (μ.widthZ - t) (μ.widthZ - s) := by
    by_cases hex : ∃ j, properCols (cellProfile (SkewGluing.rotate (twoCopy μ))).2 j =
        μ.widthZ - s
    · have hvle : μ.widthZ - s ≤ μ.rotate.width := by
        have : (μ.widthZ : ℤ) = μ.width := rfl
        omega
      have := hG hex.choose _ hex.choose_spec hvle
      unfold mixedGt lowerNormalizer markGamma markCofactor diagramAdj
      rw [dite_eq_left hex]
      exact this
    · have hnot : ¬ ∃ j, properCols (cellProfile μ.rotate.E).2 j = μ.widthZ - s := by
        intro h
        apply hex
        refine (colsZrot_le_v hl hc hph hW _ (by
          have : (μ.widthZ : ℤ) = μ.width := rfl
          omega)).mpr h
      have h1 : mixedGt μ.rotate.E (μ.widthZ - s) = 1 := by
        unfold mixedGt; rw [dite_eq_right hnot]
      have h2 : mixedGt (SkewGluing.rotate (twoCopy μ)) (μ.widthZ - s) = 1 := by
        unfold mixedGt; rw [dite_eq_right hex]
      rw [h2, ← hGE, h1]
  rw [hlow]
  exact lowerNormalizer_rotate_eq_upper hl hc hph hW

end SkewRibbonRecognition
