-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/EmptyToepRight.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/EmptyToepRight.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/EmptyToepRight.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.EmptyToepSign4

/-!
# The right coframe of `Z` at an empty finer is the fixed-word solution

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-two-copy`, empty finer: the
fixed-word solution `g` of the extended system on `fixedRowsA μ 0 = I ⊔ (r + I)` and
`fixedColsA μ 0 = C ⊔ (r + C)` is the right coframe of `Z`: `cofaceG Z` at the proper column
`ζ` is `g ζ`.

* `empty_g_cofaceZ`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Polynomial SkewGluing Comparison Matrix

variable {μ : MarkedInner}

section Main

variable (hμ : μ.IsLegal) (hW : μ.W = ∅)
include hμ hW

/-- **The fixed-word solution at an empty finer is the right coframe of `Z`.** -/
theorem empty_g_cofaceZ {g : ℤ → FractionRing Lambda}
    (hrow0 : ∀ x ∈ fixedRowsA μ 0, hΛ (x - 0) + ∑ y ∈ fixedColsA μ 0, g y * hΛ (x - y) = 0)
    (j : Fin (cellProfile (twoCopy μ)).1) :
    cofaceG (cellProfile (twoCopy μ)).2 j = g ((cellProfile (twoCopy μ)).2.zeta j.castSucc) := by
  classical
  obtain ⟨hca, hw0, hph, hsp, hr⟩ := empty_words hμ hW
  have hJ : IsConnectedSkew μ.E := hμ.1.1
  have hZ := isConnectedSkew_twoCopy hμ
  have hNZ : (cellProfile (twoCopy μ)).2.xi 0 = 2 * μ.period := by
    have h1 := span_twoCopy hμ (μ := μ)
    have h2 := span_eq_xi_zero hZ
    omega
  set P := (cellProfile (twoCopy μ)).2 with hP
  have hdet : (jtK hΛ (properRows P) (properCols P)).det ≠ 0 := by
    rw [jtK_hΛ_eq_jtF]
    exact det_jtF_ne_zero (properRows_strictAnti _) (properCols_strictAnti _)
      (fun i => P.zeta_le_xi_succ i)
  have hneg : ∀ m < 0, hΛ m = 0 := fun m hm => by simp [hΛ, hh_of_neg hm]
  -- the columns
  have hYZ : (betaY (twoCopy μ)).erase 0 = fixedColsA μ 0 := by
    ext y
    simp only [Finset.mem_erase, empty_betaY_twoCopy hμ hW, fixedColsA, Finset.mem_union,
      Finset.mem_image, privY, Finset.mem_filter, mem_ordCm, hw0, mem_betaY_iff_Yw hJ]
    constructor
    · rintro ⟨hy0, h1 | h1 | h1⟩
      · exact absurd h1 hy0
      · exact Or.inl ⟨by omega, by omega, by omega, h1.2⟩
      · exact Or.inr ⟨y - μ.period, ⟨⟨by omega, by omega, h1.2⟩, by omega, by omega⟩, by ring⟩
    · rintro (⟨h0, h1, h2, h3⟩ | ⟨z, ⟨⟨h1, h2, h3⟩, h4, h5⟩, rfl⟩)
      · exact ⟨h0, Or.inr (Or.inl ⟨⟨by omega, by omega⟩, h3⟩)⟩
      · exact ⟨by omega, Or.inr (Or.inr ⟨⟨by omega, by omega⟩, by
          rw [show μ.period + z - μ.period = z by ring]; exact h3⟩)⟩
  have hYe : (betaY (twoCopy μ)).erase 0 =
      Finset.univ.image (fun l : Fin (cellProfile (twoCopy μ)).1 => P.zeta l.castSucc) := by
    ext y
    simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and]
    rw [Endpoints.mem_betaY_iff]
    constructor
    · rintro ⟨hy0, l, rfl⟩
      have hl : l ≠ Fin.last _ := fun h => hy0 (by rw [h, Profile.zeta_last])
      obtain ⟨l', rfl⟩ := Fin.exists_castSucc_eq.mpr hl
      exact ⟨l', rfl⟩
    · rintro ⟨l, rfl⟩
      exact ⟨zeta_castSucc_ne_zero P l, l.castSucc, rfl⟩
  set g' : Fin ((cellProfile (twoCopy μ)).1 + 1) → FractionRing Lambda := fun l =>
    if l = Fin.last _ then 1 else g (P.zeta l) with hg'
  have hg : ∀ i : Fin (cellProfile (twoCopy μ)).1,
      ∑ l : Fin ((cellProfile (twoCopy μ)).1 + 1), g' l * hΛ (P.xi i.succ - P.zeta l) = 0 := by
    intro i
    have hxX : P.xi i.succ ∈ fixedRowsA μ 0 := by
      have hmem : P.xi i.succ ∈ betaX (twoCopy μ) := Endpoints.mem_betaX_iff.mpr ⟨_, rfl⟩
      have hlt : P.xi i.succ < 2 * μ.period := by
        rw [← hNZ]; exact P.xi_strictAnti (Fin.succ_pos i)
      rw [empty_betaX_twoCopy hμ hW] at hmem
      unfold fixedRowsA fixedRows
      rcases hmem with h1 | h1 | h1
      · have := mem_ordBm.mp h1
        refine Finset.mem_erase.mpr ⟨by omega, Finset.mem_union_left _
          ((mem_betaX_iff_Xw hJ _).mpr ⟨by omega, by omega, this.2⟩)⟩
      · have := mem_ordBm.mp h1
        refine Finset.mem_erase.mpr ⟨by omega, Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨P.xi i.succ - μ.period, ?_, by ring⟩)⟩
        exact Finset.mem_filter.mpr ⟨(mem_betaX_iff_Xw hJ _).mpr ⟨by omega, by omega, this.2⟩,
          by omega, by omega⟩
      · omega
    have h1 := hrow0 _ hxX
    rw [← hYZ, hYe,
      Finset.sum_image (fun a _ b _ h => by simpa using (properCols_strictAnti P).injective h)]
      at h1
    rw [Fin.sum_univ_castSucc]
    simp only [hg', Fin.castSucc_ne_last, if_false, if_true, Profile.zeta_last, sub_zero, one_mul]
    rw [sub_zero] at h1
    linear_combination h1
  have h0 : g' (Fin.last _) ≠ 0 := by simp [hg']
  have := cofaceGK_eq_of_solve hΛ P hdet g' hg h0 j
  rw [← cofaceGK_hΛ_eq, this]
  simp [hg']

end Main

end SkewRibbonRecognition
