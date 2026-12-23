-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/OrdinaryClockH.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/OrdinaryClockH.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/OrdinaryClockH.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.OrdinaryDBoardH
import SkewRibbonRecognition.Cofaces.OrdFlagsH
import SkewRibbonRecognition.Cofaces.OrdRowsH
import SkewRibbonRecognition.Cofaces.JtCramer

/-!
# The returned coordinate of the ordinary point is an affine function of the top letter

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:ordinary-zero`, `ph:source-chart`): for the solution `g`
of the ordinary fixed-word system over the coherent letters, the residual
`R_1 = ∑_y g_y h_{r+s-y} + h_{r+s-t}` at the removed row `r + s` is `c₀ h_N + ρ`, `c₀ ≠ 0`,
`c₀, ρ ∈ ℚ(h_0, …, h_{N-1})`.

By Cramer's rule `R_1 · (± E) = D` with `E` the board of the fixed system and `D` the board with the
column `t` and the row `r + s` restored.  `E` lies below `r` and is nonzero (`ordinary_E_memH`),
and `D` factors at the threshold `N + 1` as `Π · s_J` with `s_J = κ h_N + d` (`ordinary_S_topH`).

* `ordinary_R1_clockH`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Comparison SkewCoframeRigidity SkewCoframeRigidity.Coframe
  SkewCoframeRigidity.FixedCap

section Actual

variable {μ : MarkedInner} (hl : μ.IsLegal) (hca : μ.case = .a) {s t : ℤ}
  (hph : μ.HasPhases s t)
include hl hca hph

theorem ordinary_rs_memH : μ.period + s ∈ fixedRows μ := by
  obtain ⟨-, -, -, hWX, -⟩ := ordinary_flagsH hl hca hph
  exact Finset.mem_union_left _ (hWX s (mem_ordMarkRows.2 (Or.inl rfl)))

theorem ordinary_RB_eqH : fixedRows μ = insert (μ.period + s) (fixedRowsA μ s) := by
  unfold fixedRowsA
  rw [Finset.insert_erase (ordinary_rs_memH hl hca hph)]

theorem ordinary_t_not_memH : t ∉ fixedColsA μ t := by
  have hJ : IsConnectedSkew μ.E := hl.1.1
  obtain ⟨hs1, hsv, ht0, hts, hv1, hvr, hsp, -⟩ := ordWordsH hl hca hph
  obtain ⟨hr1, hspan⟩ := period_span hl
  intro h
  rcases Finset.mem_union.mp h with h | h
  · exact (Finset.notMem_erase _ _) h
  · obtain ⟨y, hy, hyt⟩ := Finset.mem_image.mp h
    have := (Finset.mem_filter.mp hy).2
    omega

theorem ordinary_CB_eqH : insert t (fixedColsA μ t) =
    betaY μ.E ∪ (privY μ).image (μ.period + ·) := by
  have ht := ordinary_t_memH hl hca hph
  unfold fixedColsA
  ext x
  simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_erase]
  constructor
  · rintro (rfl | ⟨⟨-, h⟩ | h⟩)
    · exact Or.inl ht
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · by_cases hx : x = t
      · exact Or.inl hx
      · exact Or.inr (Or.inl ⟨hx, h⟩)
    · exact Or.inr (Or.inr h)

theorem ordinary_RB_splitH :
    ((fixedRows μ).filter (fun x => (span μ.E : ℤ) + 1 ≤ x) = (privX μ).image (μ.period + ·)) ∧
    ((fixedRows μ).filter (fun x => ¬ (span μ.E : ℤ) + 1 ≤ x) = betaX μ.E) := by
  have hJ : IsConnectedSkew μ.E := hl.1.1
  obtain ⟨hr1, hspan⟩ := period_span hl
  have hX := mem_betaX_iff_Xw hJ
  constructor
  · ext x
    simp only [fixedRows, Finset.mem_filter, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨h | ⟨y, hy, rfl⟩, h2⟩
      · have := (hX x).mp h; omega
      · exact ⟨y, hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      have := (Finset.mem_filter.mp hy).2
      exact ⟨Or.inr ⟨y, hy, rfl⟩, by omega⟩
  · ext x
    simp only [fixedRows, Finset.mem_filter, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨h | ⟨y, hy, rfl⟩, h2⟩
      · exact h
      · have := (Finset.mem_filter.mp hy).2; omega
    · intro h
      have := (hX x).mp h
      exact ⟨Or.inl h, by omega⟩

theorem ordinary_CB_splitH :
    ((insert t (fixedColsA μ t)).filter (fun x => (span μ.E : ℤ) + 1 ≤ x) =
      (privY μ).image (μ.period + ·)) ∧
    ((insert t (fixedColsA μ t)).filter (fun x => ¬ (span μ.E : ℤ) + 1 ≤ x) = betaY μ.E) := by
  have hJ : IsConnectedSkew μ.E := hl.1.1
  obtain ⟨hr1, hspan⟩ := period_span hl
  have hY := mem_betaY_iff_Yw hJ
  rw [ordinary_CB_eqH hl hca hph]
  constructor
  · ext x
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨h | ⟨y, hy, rfl⟩, h2⟩
      · have := (hY x).mp h; omega
      · exact ⟨y, hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      have := (Finset.mem_filter.mp hy).2
      exact ⟨Or.inr ⟨y, hy, rfl⟩, by omega⟩
  · ext x
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨h | ⟨y, hy, rfl⟩, h2⟩
      · exact h
      · have := (Finset.mem_filter.mp hy).2; omega
    · intro h
      have := (hY x).mp h
      exact ⟨Or.inl h, by omega⟩

set_option maxHeartbeats 1600000 in
/-- **The residual board factors as `Π · s_J`.** -/
theorem ordinary_D_factorH {k : ℕ} (hRB : (fixedRows μ).card = k + 1)
    (hCB : (insert t (fixedColsA μ t)).card = k + 1) :
    (jtG cohH (decEnum (fixedRows μ) hRB) (decEnum (insert t (fixedColsA μ t)) hCB)).det =
      (jtG cohH (decEnum (privX μ) rfl) (decEnum (privY μ)
        (ordinary_priv_interlaceH hl hca hph).1)).det *
      (jtG cohH (cellProfile μ.E).2.xi (cellProfile μ.E).2.zeta).det := by
  classical
  have hJ : IsConnectedSkew μ.E := hl.1.1
  obtain ⟨hr1, hspan⟩ := period_span hl
  obtain ⟨hsplitR1, hsplitR2⟩ := ordinary_RB_splitH hl hca hph
  obtain ⟨hsplitC1, hsplitC2⟩ := ordinary_CB_splitH hl hca hph
  have hcardP := (ordinary_priv_interlaceH hl hca hph).1
  have hcX : (betaX μ.E).card = (cellProfile μ.E).1 + 1 := by
    unfold betaX
    rw [Finset.card_image_of_injective _ (cellProfile μ.E).2.xi_strictAnti.injective]; simp
  have hcY : (betaY μ.E).card = (cellProfile μ.E).1 + 1 := by
    unfold betaY
    rw [Finset.card_image_of_injective _ (cellProfile μ.E).2.zeta_strictAnti.injective]; simp
  have hc : ((fixedRows μ).filter (fun x => (span μ.E : ℤ) + 1 ≤ x)).card = (privX μ).card := by
    rw [hsplitR1, Finset.card_image_of_injective _ (add_right_injective _)]
  have hc' : ((insert t (fixedColsA μ t)).filter (fun x => (span μ.E : ℤ) + 1 ≤ x)).card =
      (privX μ).card := by
    rw [hsplitC1, Finset.card_image_of_injective _ (add_right_injective _), hcardP]
  have hm : ((fixedRows μ).filter (fun x => ¬ (span μ.E : ℤ) + 1 ≤ x)).card = (cellProfile μ.E).1 + 1 := by
    rw [hsplitR2, hcX]
  have hm' : ((insert t (fixedColsA μ t)).filter (fun x => ¬ (span μ.E : ℤ) + 1 ≤ x)).card =
      (cellProfile μ.E).1 + 1 := by
    rw [hsplitC2, hcY]
  have hk : k + 1 = (privX μ).card + ((cellProfile μ.E).1 + 1) := by
    have := Finset.card_filter_add_card_filter_not (s := fixedRows μ)
      (fun x => (span μ.E : ℤ) + 1 ≤ x)
    omega
  rw [det_jtG_threshold cohH cohH_neg _ _ hRB hCB ((span μ.E : ℤ) + 1) _ _ hk hc hc' hm hm']
  -- the high block
  have e1 : decEnum ((fixedRows μ).filter (fun x => (span μ.E : ℤ) + 1 ≤ x)) hc =
      fun i => μ.period + decEnum (privX μ) rfl i :=
    (decEnum_eq_of_strictAnti _ hc (fun i => μ.period + decEnum (privX μ) rfl i) (fun i j hij => by
        have := decEnum_strictAnti (privX μ) rfl hij
        show μ.period + decEnum (privX μ) rfl j < μ.period + decEnum (privX μ) rfl i
        omega)
      (fun i => by
        rw [hsplitR1]
        exact Finset.mem_image.mpr ⟨_, decEnum_mem (privX μ) rfl i, rfl⟩)).symm
  have e2 : decEnum ((insert t (fixedColsA μ t)).filter (fun x => (span μ.E : ℤ) + 1 ≤ x)) hc' =
      fun i => μ.period + decEnum (privY μ) hcardP i :=
    (decEnum_eq_of_strictAnti _ hc' (fun i => μ.period + decEnum (privY μ) hcardP i) (fun i j hij => by
        have := decEnum_strictAnti (privY μ) hcardP hij
        show μ.period + decEnum (privY μ) hcardP j < μ.period + decEnum (privY μ) hcardP i
        omega)
      (fun i => by
        rw [hsplitC1]
        exact Finset.mem_image.mpr ⟨_, decEnum_mem (privY μ) hcardP i, rfl⟩)).symm
  have e3 : decEnum ((fixedRows μ).filter (fun x => ¬ (span μ.E : ℤ) + 1 ≤ x)) hm = (cellProfile μ.E).2.xi :=
    (decEnum_eq_of_strictAnti _ hm _ (cellProfile μ.E).2.xi_strictAnti (fun i => by
      rw [hsplitR2]
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)).symm
  have e4 : decEnum ((insert t (fixedColsA μ t)).filter (fun x => ¬ (span μ.E : ℤ) + 1 ≤ x)) hm' =
      (cellProfile μ.E).2.zeta :=
    (decEnum_eq_of_strictAnti _ hm' _ (cellProfile μ.E).2.zeta_strictAnti (fun i => by
      rw [hsplitC2]
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)).symm
  rw [e1, e2, e3, e4]
  have e5 : jtG cohH (fun i => μ.period + decEnum (privX μ) rfl i)
      (fun j => μ.period + decEnum (privY μ) hcardP j) =
      jtG cohH (decEnum (privX μ) rfl) (decEnum (privY μ) hcardP) := by
    ext i j
    simp only [jtG, Matrix.of_apply]
    congr 1; ring
  rw [e5]

set_option maxHeartbeats 1600000 in
/-- **The returned coordinate is `c₀ h_N + ρ`.** -/
theorem ordinary_R1_clockH (g : ℤ → CohField)
    (hg0 : ∀ y, y ∉ fixedColsA μ t → g y = 0)
    (hrow : ∀ x ∈ fixedRowsA μ s,
      cohH (x - t) + ∑ y ∈ fixedColsA μ t, g y * cohH (x - y) = 0) :
    ∃ c0 ρ : CohField, c0 ∈ letterField (span μ.E) ∧ ρ ∈ letterField (span μ.E) ∧ c0 ≠ 0 ∧
      (∑ y ∈ fixedColsA μ t, g y * cohH (μ.period + s - y) + cohH (μ.period + s - t)) =
        c0 * cohH (span μ.E) + ρ := by
  classical
  have hJ : IsConnectedSkew μ.E := hl.1.1
  obtain ⟨hr1, hspan⟩ := period_span hl
  have ht := ordinary_t_memH hl hca hph
  have hcardAB : (fixedColsA μ t).card = (fixedRowsA μ s).card :=
    (fixed_countsAH hl hca hph ht).1
  have hRBeq := ordinary_RB_eqH hl hca hph
  have hrsA : μ.period + s ∉ fixedRowsA μ s := Finset.notMem_erase _ _
  have htA := ordinary_t_not_memH hl hca hph
  have hRB : (fixedRows μ).card = (fixedRowsA μ s).card + 1 := by
    rw [hRBeq, Finset.card_insert_of_notMem hrsA]
  have hCB : (insert t (fixedColsA μ t)).card = (fixedRowsA μ s).card + 1 := by
    rw [Finset.card_insert_of_notMem htA, hcardAB]
  set R1 : CohField := ∑ y ∈ fixedColsA μ t, g y * cohH (μ.period + s - y) +
    cohH (μ.period + s - t) with hR1
  obtain ⟨i0, hi0⟩ := exists_decEnum _ hRB (ordinary_rs_memH hl hca hph)
  obtain ⟨j0, hj0⟩ := exists_decEnum _ hCB (Finset.mem_insert_self t (fixedColsA μ t))
  set ξ := decEnum (fixedRows μ) hRB with hξ
  set ζ := decEnum (insert t (fixedColsA μ t)) hCB with hζ
  set gt : Fin ((fixedRowsA μ s).card + 1) → CohField :=
    fun j => if ζ j = t then 1 else g (ζ j) with hgt
  have hg : gt j0 = 1 := by simp [hgt, hj0]
  have hrows : ∀ i, ∑ j, cohH (ξ i - ζ j) * gt j = if i = i0 then R1 else 0 := by
    intro i
    have hsum : ∑ j, cohH (ξ i - ζ j) * gt j =
        ∑ y ∈ insert t (fixedColsA μ t),
          cohH (ξ i - y) * (if y = t then 1 else g y) :=
      sum_decEnum (insert t (fixedColsA μ t)) hCB
        (fun y => cohH (ξ i - y) * (if y = t then 1 else g y))
    rw [hsum, Finset.sum_insert htA, if_pos rfl, mul_one]
    have hcong : ∑ y ∈ fixedColsA μ t, cohH (ξ i - y) * (if y = t then 1 else g y) =
        ∑ y ∈ fixedColsA μ t, g y * cohH (ξ i - y) :=
      Finset.sum_congr rfl fun y hy => by
        rw [if_neg (fun h => by have h2 := hy; rw [h] at h2; exact htA h2), mul_comm]
    rw [hcong]
    by_cases hi : i = i0
    · subst hi
      rw [if_pos rfl, hi0, hR1]
      rw [add_comm]
    · rw [if_neg hi]
      have hmem : ξ i ∈ fixedRowsA μ s := by
        have h1 : ξ i ∈ fixedRows μ := decEnum_mem _ hRB i
        rw [hRBeq] at h1
        rcases Finset.mem_insert.mp h1 with h | h
        · exact absurd ((decEnum_strictAnti _ hRB).injective (h.trans hi0.symm)) hi
        · exact h
      exact hrow _ hmem
  have hcr := residual_mul_minor cohH ξ ζ gt i0 j0 R1 hg hrows
  -- the minors
  have hmin1 : (fun a => ξ (i0.succAbove a)) = decEnum (fixedRowsA μ s) rfl :=
    decEnum_eq_of_strictAnti _ rfl _ ((decEnum_strictAnti _ _).comp_strictMono
      (Fin.strictMono_succAbove i0)) (fun a => by
        have h1 : ξ (i0.succAbove a) ∈ fixedRows μ := decEnum_mem _ hRB _
        rw [hRBeq] at h1
        rcases Finset.mem_insert.mp h1 with h | h
        · exact absurd ((decEnum_strictAnti _ hRB).injective (h.trans hi0.symm))
            (Fin.succAbove_ne i0 a)
        · exact h)
  have hmin2 : (fun b => ζ (j0.succAbove b)) = decEnum (fixedColsA μ t) hcardAB :=
    decEnum_eq_of_strictAnti _ hcardAB _ ((decEnum_strictAnti _ _).comp_strictMono
      (Fin.strictMono_succAbove j0)) (fun b => by
        have h1 : ζ (j0.succAbove b) ∈ insert t (fixedColsA μ t) := decEnum_mem _ hCB _
        rcases Finset.mem_insert.mp h1 with h | h
        · exact absurd ((decEnum_strictAnti _ hCB).injective (h.trans hj0.symm))
            (Fin.succAbove_ne j0 b)
        · exact h)
  rw [hmin1, hmin2, show (jtG cohH ξ ζ).det = _ from
    ordinary_D_factorH hl hca hph hRB hCB] at hcr
  have hE0 := ordinary_E_ne_zeroH hl hca hph hcardAB
  have hEm := ordinary_E_memH hl hca hph hcardAB (L := span μ.E) (by omega)
  obtain ⟨hP0, hPm⟩ := ordinary_PiH hl hca hph (L := span μ.E) (by omega)
  obtain ⟨κ, d, hκ0, hκm, hdm, hS⟩ := ordinary_S_topH hl hca hph
  rw [hS] at hcr
  set E := (jtG cohH (decEnum (fixedRowsA μ s) rfl) (decEnum (fixedColsA μ t) hcardAB)).det
  set Pi := (jtG cohH (decEnum (privX μ) rfl) (decEnum (privY μ)
    (ordinary_priv_interlaceH hl hca hph).1)).det
  have hε : ((-1 : CohField) ^ ((i0 : ℕ) + (j0 : ℕ))) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hεm : ((-1 : CohField) ^ ((i0 : ℕ) + (j0 : ℕ))) ∈ letterField (span μ.E) :=
    Subfield.pow_mem _ (Subfield.neg_mem _ (Subfield.one_mem _)) _
  have hεE : (-1 : CohField) ^ ((i0 : ℕ) + (j0 : ℕ)) * E ≠ 0 := mul_ne_zero hε hE0
  refine ⟨Pi * κ / ((-1) ^ ((i0 : ℕ) + (j0 : ℕ)) * E),
    Pi * d / ((-1) ^ ((i0 : ℕ) + (j0 : ℕ)) * E), ?_, ?_, ?_, ?_⟩
  · exact Subfield.div_mem _ (Subfield.mul_mem _ hPm hκm) (Subfield.mul_mem _ hεm hEm)
  · exact Subfield.div_mem _ (Subfield.mul_mem _ hPm hdm) (Subfield.mul_mem _ hεm hEm)
  · exact div_ne_zero (mul_ne_zero hP0 hκ0) hεE
  · field_simp
    linear_combination hcr

end Actual

end SkewRibbonRecognition
