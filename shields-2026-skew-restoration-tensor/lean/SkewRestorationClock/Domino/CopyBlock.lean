/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/CopyBlock.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Operators.Border

/-!
# The intrinsic proper inverse of a component block

Formalizes `shields-2026-skew-restoration-clock.tex`, «A component enclosing the first active row»
(`lem:ceiling`, `eq:extreme-ratio`): "By the two outside cuts and the bare last column in
`eq:border`".

Let `L` be the padded inverse of the lower triangular square `M[I, C]`, and let `[g, y]` be an
interval with `g ∈ C`, `y ∈ I`, `L g y ≠ 0`, across whose ends `L` has the cuts
`L x k = 0` for `x < g ≤ k` and for `x ≤ y < k`.  The diagonal block of `L` on `[g, y]` is the
padded inverse of the bordered square, and its proper inverse (the square with the column `g` and
the row `y` deleted) is the rank one correction `compInv`.

* `compInv_isPaddedInverse`: `compInv L g y` is the padded inverse of `M[I', C']` with
  `C' = (C ∩ [g, y]) \ {g}`, `I' = (I ∩ [g, y]) \ {y}`.
* `compInv_borderU`: its border vector is the column `y` of `L` divided by the extreme entry,
  `U_A(c) = L c y / L g y` for `c ∈ [g, y]`, and zero elsewhere.
* `compInv_borderChi`: its Schur complement is `χ = (L g y)⁻¹`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewRestorationClock.Operators Matrix Finset

variable {K : Type*} [Field K] {n : ℕ}

/-- The data of a component `[g, y]` of a padded inverse `L` of a lower triangular square: the two
outside cuts, the extreme entry `L g y ≠ 0` with `g` an output seat and `y` an input seat. -/
structure CompData (M L : Matrix (Fin n) (Fin n) K) (C I : Finset (Fin n)) (g y : Fin n) :
    Prop where
  lower : ∀ i c : Fin n, i < c → M i c = 0
  inv : IsPaddedInverse M L C I
  cutL : ∀ x k : Fin n, x < g → g ≤ k → L x k = 0
  cutR : ∀ x k : Fin n, x ≤ y → y < k → L x k = 0
  hg : g ∈ C
  hy : y ∈ I
  hgy : g ≤ y
  ne : L g y ≠ 0

/-- The proper padded inverse of the component block: the rank one correction of the diagonal block
of `L` that removes the column `g` and the row `y`. -/
noncomputable def compInv (L : Matrix (Fin n) (Fin n) K) (g y : Fin n) :
    Matrix (Fin n) (Fin n) K :=
  Matrix.of fun c i =>
    if c ∈ Icc g y ∧ i ∈ Icc g y then L c i - L c y * L g i / L g y else 0

variable {M L : Matrix (Fin n) (Fin n) K} {C I : Finset (Fin n)} {g y : Fin n}

theorem compInv_apply_of_mem {c i : Fin n} (hc : c ∈ Icc g y) (hi : i ∈ Icc g y) :
    compInv L g y c i = L c i - L c y * L g i / L g y := by
  simp only [compInv, Matrix.of_apply]
  exact if_pos ⟨hc, hi⟩

theorem compInv_apply_of_not_mem_left {c : Fin n} (hc : c ∉ Icc g y) (i : Fin n) :
    compInv L g y c i = 0 := by
  simp only [compInv, Matrix.of_apply]
  exact if_neg fun hh => hc hh.1

theorem compInv_apply_of_not_mem_right {i : Fin n} (hi : i ∉ Icc g y) (c : Fin n) :
    compInv L g y c i = 0 := by
  simp only [compInv, Matrix.of_apply]
  exact if_neg fun hh => hi hh.2

namespace CompData

variable (h : CompData M L C I g y)
include h

/-- The left identity of the block: the sum over the input seats of the block. -/
theorem left_block {c c' : Fin n} (hc : c ∈ C) (hcB : c ∈ Icc g y) (hc' : c' ∈ C)
    (hc'B : c' ∈ Icc g y) :
    ∑ i ∈ I ∩ Icc g y, L c i * M i c' = if c = c' then 1 else 0 := by
  rw [← h.inv.left c hc c' hc']
  refine Finset.sum_subset Finset.inter_subset_left ?_
  intro i hiI hiN
  have hiB : i ∉ Icc g y := fun hb => hiN (Finset.mem_inter.mpr ⟨hiI, hb⟩)
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hiB
  rw [Finset.mem_Icc] at hcB hc'B
  rcases hiB with hlt | hlt
  · rw [h.lower i c' (lt_of_lt_of_le hlt hc'B.1), mul_zero]
  · rw [h.cutR c i hcB.2 hlt, zero_mul]

/-- The right identity of the block: the sum over the output seats of the block. -/
theorem right_block {i i' : Fin n} (hi : i ∈ I) (hiB : i ∈ Icc g y) (hi' : i' ∈ I)
    (hi'B : i' ∈ Icc g y) :
    ∑ c ∈ C ∩ Icc g y, M i c * L c i' = if i = i' then 1 else 0 := by
  rw [← h.inv.right i hi i' hi']
  refine Finset.sum_subset Finset.inter_subset_left ?_
  intro c hcC hcN
  have hcB : c ∉ Icc g y := fun hb => hcN (Finset.mem_inter.mpr ⟨hcC, hb⟩)
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hcB
  rw [Finset.mem_Icc] at hiB hi'B
  rcases hcB with hlt | hlt
  · rw [h.cutL c i' hlt hi'B.1, mul_zero]
  · rw [h.lower i c (lt_of_le_of_lt hiB.2 hlt), zero_mul]

theorem g_mem : g ∈ Icc g y := Finset.mem_Icc.mpr ⟨le_rfl, h.hgy⟩

theorem y_mem : y ∈ Icc g y := Finset.mem_Icc.mpr ⟨h.hgy, le_rfl⟩

/-- `(L M)_{c g} = [c = g]`. -/
theorem LM_col (c : Fin n) : (L * M) c g = if c = g then 1 else 0 := by
  by_cases hc : c ∈ C
  · rw [h.inv.mul_apply_left, h.inv.left c hc g h.hg]
  · have hne : c ≠ g := fun e => hc (e ▸ h.hg)
    rw [h.inv.mul_apply_left, if_neg hne]
    exact Finset.sum_eq_zero fun i _ => by rw [h.inv.row_eq_zero c hc i, zero_mul]

/-- `(M L)_{y c} = [y = c]`. -/
theorem ML_row (i : Fin n) : (M * L) y i = if y = i then 1 else 0 := by
  by_cases hi : i ∈ I
  · rw [h.inv.mul_apply_right, h.inv.right y h.hy i hi]
  · have hne : y ≠ i := fun e => hi (e ▸ h.hy)
    rw [h.inv.mul_apply_right, if_neg hne]
    exact Finset.sum_eq_zero fun c _ => by rw [h.inv.col_eq_zero c i hi, mul_zero]

/-- The padded inverse axioms of `compInv`. -/
theorem compInv_isPaddedInverse :
    IsPaddedInverse M (compInv L g y) ((C ∩ Icc g y).erase g) ((I ∩ Icc g y).erase y) := by
  have hκ := h.ne
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c hc i
    by_cases hcB : c ∈ Icc g y
    · by_cases hcg : c = g
      · subst hcg
        by_cases hiB : i ∈ Icc c y
        · rw [compInv_apply_of_mem hcB hiB]; field_simp; ring
        · exact compInv_apply_of_not_mem_right hiB _
      · have hcC : c ∉ C := fun hC =>
          hc (Finset.mem_erase.mpr ⟨hcg, Finset.mem_inter.mpr ⟨hC, hcB⟩⟩)
        by_cases hiB : i ∈ Icc g y
        · rw [compInv_apply_of_mem hcB hiB, h.inv.row_eq_zero c hcC i,
            h.inv.row_eq_zero c hcC y]
          simp
        · exact compInv_apply_of_not_mem_right hiB _
    · exact compInv_apply_of_not_mem_left hcB i
  · intro c i hi
    by_cases hiB : i ∈ Icc g y
    · by_cases hiy : i = y
      · subst hiy
        by_cases hcB : c ∈ Icc g i
        · rw [compInv_apply_of_mem hcB hiB]; field_simp; ring
        · exact compInv_apply_of_not_mem_left hcB _
      · have hiI : i ∉ I := fun hI =>
          hi (Finset.mem_erase.mpr ⟨hiy, Finset.mem_inter.mpr ⟨hI, hiB⟩⟩)
        by_cases hcB : c ∈ Icc g y
        · rw [compInv_apply_of_mem hcB hiB, h.inv.col_eq_zero c i hiI,
            h.inv.col_eq_zero g i hiI]
          simp
        · exact compInv_apply_of_not_mem_left hcB _
    · exact compInv_apply_of_not_mem_right hiB c
  · intro c hc c' hc'
    obtain ⟨hcg, hc2⟩ := Finset.mem_erase.mp hc
    obtain ⟨hc'g, hc'2⟩ := Finset.mem_erase.mp hc'
    obtain ⟨hcC, hcB⟩ := Finset.mem_inter.mp hc2
    obtain ⟨hc'C, hc'B⟩ := Finset.mem_inter.mp hc'2
    rw [Finset.sum_erase_eq_sub (Finset.mem_inter.mpr ⟨h.hy, h.y_mem⟩)]
    have e1 := h.left_block hcC hcB hc'C hc'B
    have e2 := h.left_block h.hg h.g_mem hc'C hc'B
    rw [if_neg (Ne.symm hc'g)] at e2
    have hsum : ∑ i ∈ I ∩ Icc g y, compInv L g y c i * M i c' =
        ∑ i ∈ I ∩ Icc g y, L c i * M i c' -
          L c y / L g y * ∑ i ∈ I ∩ Icc g y, L g i * M i c' := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [compInv_apply_of_mem hcB (Finset.mem_inter.mp hi).2]
      field_simp
    rw [hsum, e1, e2, compInv_apply_of_mem hcB h.y_mem]
    have : L g y ≠ 0 := hκ
    field_simp
    ring_nf
  · intro i hi i' hi'
    obtain ⟨hiy, hi2⟩ := Finset.mem_erase.mp hi
    obtain ⟨hi'y, hi'2⟩ := Finset.mem_erase.mp hi'
    obtain ⟨hiI, hiB⟩ := Finset.mem_inter.mp hi2
    obtain ⟨hi'I, hi'B⟩ := Finset.mem_inter.mp hi'2
    have hsub : ∑ c ∈ (C ∩ Icc g y).erase g, M i c * compInv L g y c i' =
        ∑ c ∈ C ∩ Icc g y, M i c * compInv L g y c i' := by
      rw [Finset.sum_erase_eq_sub (Finset.mem_inter.mpr ⟨h.hg, h.g_mem⟩),
        compInv_apply_of_mem h.g_mem hi'B]
      have hκ := h.ne
      have : L g i' - L g y * L g i' / L g y = 0 := by field_simp; ring
      rw [this, mul_zero, sub_zero]
    rw [hsub]
    have e1 := h.right_block hiI hiB hi'I hi'B
    have e2 := h.right_block hiI hiB h.hy h.y_mem
    rw [if_neg hiy] at e2
    have hsum : ∑ c ∈ C ∩ Icc g y, M i c * compInv L g y c i' =
        ∑ c ∈ C ∩ Icc g y, M i c * L c i' -
          L g i' / L g y * ∑ c ∈ C ∩ Icc g y, M i c * L c y := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c hc => ?_
      rw [compInv_apply_of_mem (Finset.mem_inter.mp hc).2 hi'B]
      field_simp
    rw [hsum, e1, e2]
    simp

/-- A sum over all inputs of a row of the block equals the sum over the block. -/
theorem sum_block_eq {c : Fin n} (hc : c ∈ Icc g y) :
    ∑ i ∈ Icc g y, L c i * M i g = (L * M) c g := by
  rw [Matrix.mul_apply]
  refine Finset.sum_subset (Finset.subset_univ _) ?_
  intro i _ hi
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hi
  rw [Finset.mem_Icc] at hc
  rcases hi with hlt | hlt
  · rw [h.lower i g hlt, mul_zero]
  · rw [h.cutR c i hc.2 hlt, zero_mul]

/-- The product of the proper block inverse with the column `g` of the square. -/
theorem compInv_mulVec {c : Fin n} (hc : c ∈ Icc g y) :
    ((compInv L g y) *ᵥ fun i => M i g) c = (if c = g then 1 else 0) - L c y / L g y := by
  have hκ := h.ne
  simp only [Matrix.mulVec, dotProduct]
  have h1 : ∑ i, compInv L g y c i * M i g = ∑ i ∈ Icc g y, compInv L g y c i * M i g :=
    (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by
      rw [compInv_apply_of_not_mem_right hi, zero_mul])).symm
  have h2 : ∑ i ∈ Icc g y, compInv L g y c i * M i g =
      ∑ i ∈ Icc g y, L c i * M i g - L c y / L g y * ∑ i ∈ Icc g y, L g i * M i g := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [compInv_apply_of_mem hc hi]
    field_simp
  rw [h1, h2, h.sum_block_eq hc, h.sum_block_eq h.g_mem, h.LM_col, h.LM_col]
  simp

/-- **The column `y` of the component is `χ U_A`**: the border vector of the proper block inverse is
the column `y` of `L` divided by the extreme entry. -/
theorem compInv_borderU {c : Fin n} (hc : c ∈ Icc g y) :
    borderU M (compInv L g y) g c = L c y / L g y := by
  rw [borderU, Pi.sub_apply, h.compInv_mulVec hc, Pi.single_apply]
  ring

/-- Outside the block the border vector vanishes. -/
theorem compInv_borderU_of_not_mem {c : Fin n} (hc : c ∉ Icc g y) :
    borderU M (compInv L g y) g c = 0 := by
  have hcg : c ≠ g := fun e => hc (e ▸ h.g_mem)
  rw [borderU, Pi.sub_apply, Pi.single_apply, if_neg hcg]
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_zero fun i _ => by rw [compInv_apply_of_not_mem_left hc, zero_mul]]
  simp

/-- **The Schur complement of the block is the reciprocal of the extreme entry.** -/
theorem compInv_borderChi : borderChi M (compInv L g y) g y = (L g y)⁻¹ := by
  rw [← sum_mul_borderU_b (M := M) (L := compInv L g y) g y]
  have hterm : ∀ c, M y c * borderU M (compInv L g y) g c = M y c * L c y * (L g y)⁻¹ := by
    intro c
    by_cases hc : c ∈ Icc g y
    · rw [h.compInv_borderU hc]; ring
    · rw [h.compInv_borderU_of_not_mem hc]
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hc
      rcases hc with hlt | hlt
      · rw [h.cutL c y hlt h.hgy]; ring
      · rw [h.lower y c (lt_of_le_of_lt le_rfl hlt)]; ring
  rw [Finset.sum_congr rfl fun c _ => hterm c, ← Finset.sum_mul]
  have := h.ML_row y
  rw [Matrix.mul_apply, if_pos rfl] at this
  rw [this, one_mul]

end CompData

end SkewRestorationClock.Domino
