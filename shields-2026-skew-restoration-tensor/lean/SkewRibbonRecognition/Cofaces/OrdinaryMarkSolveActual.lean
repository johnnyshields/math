-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/OrdinaryMarkSolveActual.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/OrdinaryMarkSolveActual.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/OrdinaryMarkSolveActual.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.OrdinaryMarkSolve
import SkewRibbonRecognition.Cofaces.MarkNormalizers
import SkewRibbonRecognition.Cofaces.MixedNormalizationActual
import SkewRibbonRecognition.Completion.SourceReductionPivotFlags

/-!
# The ordinary returned normalization on the actual finer

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "Cofaces, two-copy identities, and
native residues" (`app:cofaces`, `ph:coface-data`), the full one-period mark solve at an ordinary
case-(a) finer `J = μ.E` with phases `(s, t)` and lower copy `W = μ.W`:
`g_t = Γ / A_{s,0}(W)`, `R_0 = s_W / Γ`, `Γ = A_{s,t}(W)`.

* `ordinary_mark_solve`: `A_{s,0}(W) ≠ 0`; the coordinate `G_t` of `J` (`mixedGt μ.E t`, equal to
  `1` at `t = 0`) is the lower normalizer `lowerNormalizer μ.W s t`; and the numerator coefficient
  `P_s` of `J` is `s_W / A_{s,0}(W)`.
* `ordinary_clock`: hence `R_0 = P_s / g_t = s_W / Γ`, with `Γ ≠ 0`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

section Actual

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ} (hph : μ.IsPhases s t)
  (hW : μ.W.Nonempty)
include hl hc hph hW

/-- **The one-period mark solve at an ordinary finer.** -/
theorem ordinary_mark_solve :
    markCofactor μ.W s 0 ≠ 0 ∧ mixedGt μ.E t = lowerNormalizer μ.W s t ∧
      cofaceP (cellProfile μ.E).2 s =
        algebraMap Lambda (FractionRing Lambda) (cellSchur μ.W) /
          algebraMap Lambda (FractionRing Lambda) (markCofactor μ.W s 0) := by
  classical
  have hph' : μ.HasPhases s t := Or.inr ⟨hW, hph⟩
  have hJ : IsConnectedSkew μ.E := hl.1.1
  have hWc := pivot_connected_W hl hc hph hW
  obtain ⟨hr1, hspan⟩ := period_span hl
  obtain ⟨hs1, hsv, ht0, htv⟩ := ordinary_phases hl hc hph hW
  obtain ⟨-, hY1, -, -⟩ := ordinary_slots hl hc hph hW
  have hsX := ordinary_s_not_mem_betaX hl hph' hc
  have hxi0 : (cellProfile μ.E).2.xi 0 = μ.period + μ.width := by
    rw [← span_eq_xi_zero hJ, hspan]
  have hBX := pivot_betaX_W hl hc hph hW
  have hBY := pivot_betaY_W hl hc hph hW
  have hcol0 : ∀ y, 0 < y → ((∃ j, (cellProfile μ.E).2.zeta j = y) ↔
      ∃ j, properCols (cellProfile μ.E).2 j = y) := by
    intro y hy
    constructor
    · rintro ⟨j, hj⟩
      have hjl : j ≠ Fin.last _ := by rintro rfl; rw [Profile.zeta_last] at hj; omega
      obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr hjl
      exact ⟨k, hj⟩
    · rintro ⟨j, hj⟩
      exact ⟨j.castSucc, hj⟩
  have hX : ∀ y, (∃ i, (cellProfile μ.W).2.xi i = y) ↔
      y = s ∨ ((∃ i, properRows (cellProfile μ.E).2 i = y) ∧ y ≤ μ.width) := by
    intro y
    rw [← Endpoints.mem_betaX_iff, hBX, Finset.mem_insert, cutBp, Finset.mem_filter,
      Endpoints.mem_betaX_iff]
    refine or_congr_right (and_congr_left fun hy => ?_)
    constructor
    · rintro ⟨i, hi⟩
      obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.mpr (show i ≠ 0 from by
        rintro rfl; rw [hxi0] at hi; omega)
      exact ⟨i', hi⟩
    · rintro ⟨i, hi⟩
      exact ⟨i.succ, hi⟩
  have hY : ∀ y, (∃ j, (cellProfile μ.W).2.zeta j = y) ↔
      y = 0 ∨ ((∃ j, properCols (cellProfile μ.E).2 j = y) ∧ y ≤ μ.width) := by
    intro y
    rw [← Endpoints.mem_betaY_iff, hBY, Finset.mem_insert, cutCp, Finset.mem_filter,
      Endpoints.mem_betaY_iff]
    have htE : ∃ j, (cellProfile μ.E).2.zeta j = t := by
      rw [← Endpoints.mem_betaY_iff, mem_betaY_iff_Yw hJ]
      refine ⟨ht0, ?_, hY1⟩
      rw [hspan]; omega
    constructor
    · rintro (hyt | ⟨hy, hyv, hyt⟩)
      · rw [hyt]
        rcases ht0.lt_or_eq with h | h
        · exact Or.inr ⟨(hcol0 _ h).mp htE, by omega⟩
        · exact Or.inl h.symm
      · rcases ((mem_betaY_iff_Yw hJ y).mp (Endpoints.mem_betaY_iff.mpr hy)).1.lt_or_eq with h | h
        · exact Or.inr ⟨(hcol0 _ h).mp hy, hyv⟩
        · exact Or.inl h.symm
    · rintro (hy0 | ⟨hy, hyv⟩)
      · by_cases hyt : y = t
        · exact Or.inl hyt
        · exact Or.inr ⟨⟨Fin.last _, by rw [Profile.zeta_last, hy0]⟩, by omega, hyt⟩
      · by_cases hyt : y = t
        · exact Or.inl hyt
        · obtain ⟨j, hj⟩ := hy
          exact Or.inr ⟨⟨j.castSucc, hj⟩, hyv, hyt⟩
  have hs : ∀ i, properRows (cellProfile μ.E).2 i ≠ s := fun i hi =>
    hsX (Endpoints.mem_betaX_iff.mpr ⟨i.succ, hi⟩)
  obtain ⟨hAne, hG, hP⟩ := mark_solve_lists (cellProfile μ.E).2 (cellProfile μ.W).2 hX hY hs hsv
  refine ⟨hAne, ?_, ?_⟩
  · unfold mixedGt lowerNormalizer markGamma markCofactor diagramAdj
    by_cases hex : ∃ j, properCols (cellProfile μ.E).2 j = t
    · rw [dite_eq_left hex]
      exact hG hex.choose t hex.choose_spec htv.le
    · rw [dite_eq_right hex]
      have ht00 : t = 0 := by
        by_contra hne
        exact hex ((hcol0 t (by omega)).mp (by
          rw [← Endpoints.mem_betaY_iff, mem_betaY_iff_Yw hJ]
          exact ⟨ht0, by rw [hspan]; omega, hY1⟩))
      subst ht00
      have : algebraMap Lambda (FractionRing Lambda) (keyedAdj (cellProfile μ.W).2 s 0) ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective Lambda _)).mpr hAne
      rw [div_self this]
  · rw [cellSchur_of_isConnectedSkew hWc]
    exact hP

/-- **The ordinary clock.**  `Γ = A_{s,t}(W) ≠ 0`, and `R_0 = P_s / g_t = s_W / Γ`. -/
theorem ordinary_clock :
    markCofactor μ.W s t ≠ 0 ∧
      cofaceP (cellProfile μ.E).2 s / mixedGt μ.E t =
        algebraMap Lambda (FractionRing Lambda) (cellSchur μ.W) /
          algebraMap Lambda (FractionRing Lambda) (markCofactor μ.W s t) := by
  obtain ⟨hA, hG, hP⟩ := ordinary_mark_solve hl hc hph hW
  have hA' : algebraMap Lambda (FractionRing Lambda) (markCofactor μ.W s 0) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective Lambda _)).mpr hA
  have hg0 : mixedGt μ.E t ≠ 0 := by
    unfold mixedGt
    by_cases hex : ∃ j, properCols (cellProfile μ.E).2 j = t
    · rw [dite_eq_left hex]; exact cofaceG_ne_zero _ _
    · rw [dite_eq_right hex]; exact one_ne_zero
  have hΓ : algebraMap Lambda (FractionRing Lambda) (markCofactor μ.W s t) ≠ 0 := by
    intro h
    apply hg0
    rw [hG]
    unfold lowerNormalizer markGamma
    rw [h, zero_div]
  refine ⟨fun h => hΓ (by rw [h, map_zero]), ?_⟩
  rw [hP, hG]
  unfold lowerNormalizer markGamma
  field_simp

end Actual

end SkewRibbonRecognition
