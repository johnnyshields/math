-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/EmptyToepSign.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/EmptyToepSign.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/EmptyToepSign.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.EmptyToepSpec
import SkewRibbonRecognition.Cofaces.EmptyToepSecond
import SkewRibbonRecognition.Cofaces.EmptyToepLeft
import SkewRibbonRecognition.Cofaces.OrdinaryF1ValueH
import SkewRibbonRecognition.Cofaces.OrdinaryF1AgreeH
import SkewRibbonRecognition.Cofaces.CofaceSolveUnique
import SkewRibbonRecognition.Cofaces.OrdinaryPairLinearPt

/-!
# The active entry at an empty finer is minus the pair constant

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-two-copy`, empty finer.

* `empty_g_coface`: the fixed-word solution of an empty finer is the right coframe of `J`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Polynomial SkewGluing Comparison Matrix

variable {L : LandingData}

/-- **The fixed-word solution at an empty finer is the right coframe of `J`.** -/
theorem empty_g_coface (hW : L.μ.W = ∅) {g : ℤ → FractionRing Lambda}
    (hrow0 : ∀ x ∈ fixedRowsA L.μ 0, hΛ (x - 0) + ∑ y ∈ fixedColsA L.μ 0, g y * hΛ (x - y) = 0)
    (hg0 : ∀ y, y ∉ fixedColsA L.μ 0 → g y = 0) (j : Fin (cellProfile L.μ.E).1) :
    cofaceG (cellProfile L.μ.E).2 j = g ((cellProfile L.μ.E).2.zeta j.castSucc) := by
  classical
  obtain ⟨hca, hw0, hph, hsp, hr⟩ := empty_words L.legal hW
  have hJ : IsConnectedSkew L.μ.E := L.legal.1.1
  have hN : (span L.μ.E : ℤ) = (cellProfile L.μ.E).2.xi 0 := span_eq_xi_zero hJ
  set P := (cellProfile L.μ.E).2 with hP
  have hdet : (jtK hΛ (properRows P) (properCols P)).det ≠ 0 := by
    rw [jtK_hΛ_eq_jtF]
    exact det_jtF_ne_zero (properRows_strictAnti _) (properCols_strictAnti _)
      (fun i => P.zeta_le_xi_succ i)
  have hneg : ∀ m < 0, hΛ m = 0 := fun m hm => by simp [hΛ, hh_of_neg hm]
  set g' : Fin ((cellProfile L.μ.E).1 + 1) → FractionRing Lambda := fun l =>
    if l = Fin.last _ then 1 else g (P.zeta l) with hg'
  have hY : betaY L.μ.E = Finset.univ.image P.zeta := by
    ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and]; exact Endpoints.mem_betaY_iff
  have hYe : (betaY L.μ.E).erase 0 =
      Finset.univ.image (fun l : Fin (cellProfile L.μ.E).1 => P.zeta l.castSucc) := by
    ext y
    simp only [Finset.mem_erase, hY, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hy0, l, rfl⟩
      have hl : l ≠ Fin.last _ := fun h => hy0 (by rw [h, Profile.zeta_last])
      obtain ⟨l', rfl⟩ := Fin.exists_castSucc_eq.mpr hl
      exact ⟨l', rfl⟩
    · rintro ⟨l, rfl⟩
      exact ⟨zeta_castSucc_ne_zero P l, l.castSucc, rfl⟩
  have hg : ∀ i : Fin (cellProfile L.μ.E).1,
      ∑ l : Fin ((cellProfile L.μ.E).1 + 1), g' l * hΛ (P.xi i.succ - P.zeta l) = 0 := by
    intro i
    have hxi : P.xi i.succ < span L.μ.E := by
      rw [hN]; exact P.xi_strictAnti (Fin.succ_pos i)
    have hxX : P.xi i.succ ∈ fixedRowsA L.μ 0 := by
      unfold fixedRowsA fixedRows
      refine Finset.mem_erase.mpr ⟨by omega, Finset.mem_union_left _
        (Endpoints.mem_betaX_iff.mpr ⟨_, rfl⟩)⟩
    have h1 := hrow0 _ hxX
    have hB : ∑ y ∈ (privY L.μ).image (L.μ.period + ·), g y * hΛ (P.xi i.succ - y) = 0 := by
      refine Finset.sum_eq_zero fun y hy => ?_
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
      have := (Finset.mem_filter.mp hz).2
      rw [hneg _ (by omega), mul_zero]
    have hdisj : Disjoint ((betaY L.μ.E).erase 0) ((privY L.μ).image (L.μ.period + ·)) := by
      rw [Finset.disjoint_left]
      intro y hy hy'
      have h2 := (mem_betaY_iff_Yw hJ y).mp (Finset.mem_of_mem_erase hy)
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy'
      have := (Finset.mem_filter.mp hz).2
      omega
    unfold fixedColsA at h1
    rw [Finset.sum_union hdisj, hB, add_zero, hYe,
      Finset.sum_image (fun a _ b _ h => by simpa using (properCols_strictAnti P).injective h)]
      at h1
    rw [Fin.sum_univ_castSucc]
    simp only [hg', Fin.castSucc_ne_last, if_false, if_true, Profile.zeta_last, sub_zero,
      one_mul]
    rw [sub_zero] at h1
    linear_combination h1
  have h0 : g' (Fin.last _) ≠ 0 := by simp [hg']
  have := cofaceGK_eq_of_solve hΛ P hdet g' hg h0 j
  rw [← cofaceGK_hΛ_eq, this]
  simp [hg']

end SkewRibbonRecognition
