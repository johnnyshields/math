-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/OrdinaryMarkListsZ.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/OrdinaryMarkListsZ.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/OrdinaryMarkListsZ.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.OrdinaryMarkSolveActual
import SkewRibbonRecognition.Cofaces.TwoCopyActual

/-!
# The mark lists of the finer, and of the two-copy diagram below the width

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-two-copy` ("the true low and
high mark solves"): the row and column list hypotheses of `mark_solve_lists` for `J = μ.E`
(`ordinary_mark_lists`), and for `Z = Row₂ ∘_μ J`, whose proper rows and columns at most `v` are
those of `J` (`rowsZ_le_v`, `colsZ_le_v`, `ordinary_mark_lists_Z`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ} (hph : μ.IsPhases s t)
  (hW : μ.W.Nonempty)
include hl hc hph hW

theorem ordinary_mark_lists :
    (∀ y, (∃ i, (cellProfile μ.W).2.xi i = y) ↔
      y = s ∨ ((∃ i, properRows (cellProfile μ.E).2 i = y) ∧ y ≤ μ.width)) ∧
    (∀ y, (∃ j, (cellProfile μ.W).2.zeta j = y) ↔
      y = 0 ∨ ((∃ j, properCols (cellProfile μ.E).2 j = y) ∧ y ≤ μ.width)) ∧
    (∀ i, properRows (cellProfile μ.E).2 i ≠ s) := by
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
  exact ⟨hX, hY, hs⟩


omit hl hc hph hW in
theorem properRows_ex_iff {n : ℕ} (P : Profile n) (y : ℤ) :
    (∃ i, properRows P i = y) ↔ (∃ i, P.xi i = y) ∧ y ≠ P.xi 0 := by
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨⟨i.succ, hi⟩, fun h => ?_⟩
    have := P.xi_strictAnti (Fin.succ_pos i)
    simp only [properRows] at hi
    omega
  · rintro ⟨⟨i, hi⟩, hne⟩
    have hi0 : i ≠ 0 := by rintro rfl; exact hne hi.symm
    obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 hi0
    exact ⟨k, hi⟩

omit hl hc hph hW in
theorem properCols_ex_iff {n : ℕ} (P : Profile n) (y : ℤ) :
    (∃ j, properCols P j = y) ↔ (∃ j, P.zeta j = y) ∧ y ≠ 0 := by
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨⟨j.castSucc, hj⟩, fun h => ?_⟩
    have := P.zeta_strictAnti (Fin.castSucc_lt_last j)
    rw [Profile.zeta_last] at this
    simp only [properCols] at hj
    omega
  · rintro ⟨⟨j, hj⟩, hne⟩
    have hj0 : j ≠ Fin.last n := by rintro rfl; rw [Profile.zeta_last] at hj; exact hne hj.symm
    obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.2 hj0
    exact ⟨k, hj⟩

theorem rowsZ_le_v (y : ℤ) (hy : y ≤ μ.width) :
    (∃ i, properRows (cellProfile (twoCopy μ)).2 i = y) ↔
      (∃ i, properRows (cellProfile μ.E).2 i = y) := by
  have hJ : IsConnectedSkew μ.E := hl.1.1
  have hZ := isConnectedSkew_twoCopy hl (μ := μ)
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, hsp, -⟩ := ordWords hl hW hc hph
  rw [properRows_ex_iff, properRows_ex_iff, ← Endpoints.mem_betaX_iff, ← Endpoints.mem_betaX_iff,
    ← span_eq_xi_zero hJ, ← span_eq_xi_zero hZ, span_twoCopy hl, mem_betaX_twoCopy hl hW hc hph,
    mem_betaX_iff_Xw hJ]
  simp only [mem_ordBp, mem_ordBm]
  constructor
  · rintro ⟨h | h | h | h | h | h, -⟩
    · exact ⟨⟨by omega, by omega, h.2⟩, by omega⟩
    · omega
    · omega
    · omega
    · omega
    · omega
  · rintro ⟨⟨h1, h2, h3⟩, -⟩
    exact ⟨Or.inl ⟨⟨h1, hy⟩, h3⟩, by omega⟩

theorem colsZ_le_v (y : ℤ) (hy : y ≤ μ.width) :
    (∃ j, properCols (cellProfile (twoCopy μ)).2 j = y) ↔
      (∃ j, properCols (cellProfile μ.E).2 j = y) := by
  have hJ : IsConnectedSkew μ.E := hl.1.1
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, hsp, -, -, -, -, -, -, hYt, -⟩ := ordWords hl hW hc hph
  rw [properCols_ex_iff, properCols_ex_iff, ← Endpoints.mem_betaY_iff, ← Endpoints.mem_betaY_iff,
    mem_betaY_twoCopy hl hW hc hph, mem_betaY_iff_Yw hJ]
  simp only [mem_ordCp, mem_ordCm]
  constructor
  · rintro ⟨h | h | h | h | h | h, hne⟩
    · exact ⟨⟨h.1.1, by omega, h.2.1⟩, hne⟩
    · omega
    · omega
    · omega
    · omega
    · exact ⟨⟨by omega, by omega, by rw [h]; exact hYt⟩, hne⟩
  · rintro ⟨⟨h1, h2, h3⟩, hne⟩
    by_cases hyt : y = t
    · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hyt)))), hne⟩
    · exact ⟨Or.inl ⟨⟨h1, hy⟩, h3, hyt⟩, hne⟩


/-- **The low mark solve at the two-copy diagram.**  The coordinate of `Z = Row₂ ∘_μ J` at its
column `t` is `g_t = Γ / A_{s,0}(W)`. -/
theorem ordinary_mark_solve_Z :
    markCofactor μ.W s 0 ≠ 0 ∧ mixedGt (twoCopy μ) t = lowerNormalizer μ.W s t := by
  classical
  have hJ : IsConnectedSkew μ.E := hl.1.1
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, hsp, -, -, -, -, -, -, hYt, -⟩ := ordWords hl hW hc hph
  obtain ⟨hX, hY, hs⟩ := ordinary_mark_lists hl hc hph hW
  obtain ⟨hAne, hG, -⟩ := mark_solve_lists (cellProfile (twoCopy μ)).2 (cellProfile μ.W).2
    (v := μ.width) (s := s)
    (fun y => by
      rw [hX y]
      refine or_congr_right (and_congr_left fun hy => ?_)
      exact (rowsZ_le_v hl hc hph hW y hy).symm)
    (fun y => by
      rw [hY y]
      refine or_congr_right (and_congr_left fun hy => ?_)
      exact (colsZ_le_v hl hc hph hW y hy).symm)
    (fun i hi => by
      obtain ⟨i', hi'⟩ := (rowsZ_le_v hl hc hph hW s hsv).mp ⟨i, hi⟩
      exact hs i' hi') hsv
  refine ⟨hAne, ?_⟩
  unfold mixedGt lowerNormalizer markGamma markCofactor diagramAdj
  by_cases hex : ∃ j, properCols (cellProfile (twoCopy μ)).2 j = t
  · rw [dite_eq_left hex]
    exact hG hex.choose t hex.choose_spec htv.le
  · rw [dite_eq_right hex]
    have ht00 : t = 0 := by
      by_contra hne
      apply hex
      refine (colsZ_le_v hl hc hph hW t htv.le).mpr ?_
      rw [properCols_ex_iff, ← Endpoints.mem_betaY_iff, mem_betaY_iff_Yw hJ]
      exact ⟨⟨ht0, by omega, hYt⟩, hne⟩
    subst ht00
    have : algebraMap Lambda (FractionRing Lambda) (keyedAdj (cellProfile μ.W).2 s 0) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective Lambda _)).mpr hAne
    rw [div_self this]

end SkewRibbonRecognition
