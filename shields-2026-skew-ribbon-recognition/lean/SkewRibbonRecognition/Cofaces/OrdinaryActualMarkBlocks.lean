/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Cofaces.OrdinaryCofaceProductPairs

/-!
# The actual ordinary mark blocks

Formalizes the two actual mark witnesses of `ph:coface-data` and `ph:ordinary-two-copy`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Comparison

private theorem ordinary_mark_block_of_lists {N : ℕ} {W : Diagram} (P : Profile N) {v : ℕ} {s : ℤ}
    (hX : ∀ y, (∃ i, (cellProfile W).2.xi i = y) ↔
      y = s ∨ ((∃ i, properRows P i = y) ∧ y ≤ v))
    (hY : ∀ y, (∃ j, (cellProfile W).2.zeta j = y) ↔
      y = 0 ∨ ((∃ j, properCols P j = y) ∧ y ≤ v))
    (hs : ∀ i, properRows P i ≠ s) :
    Nonempty (OrdinaryMarkBlock P v (markCofactor W s 0)) := by
  obtain ⟨b, e, hn, hr, hcol, hminor⟩ := ordinary_mark_product_lists P (cellProfile W).2 hX hY hs
  exact ⟨⟨b, by omega, e, hr, hcol, hminor⟩⟩

/-- The low mark block at the first end of the original finer. -/
theorem ordinary_low_mark_block {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a)
    {s t : ℤ} (hp : μ.IsPhases s t) (hW : μ.W.Nonempty) :
    Nonempty (OrdinaryMarkBlock (cellProfile μ.E).2 μ.width (markCofactor μ.W s 0)) := by
  obtain ⟨hX, hY, hs⟩ := ordinary_mark_lists hl hc hp hW
  exact ordinary_mark_block_of_lists _ hX hY hs

/-- The low mark block at the first end of the actual two-copy diagram. -/
theorem ordinary_low_mark_block_twoCopy {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a)
    {s t : ℤ} (hp : μ.IsPhases s t) (hW : μ.W.Nonempty) :
    Nonempty (OrdinaryMarkBlock (cellProfile (twoCopy μ)).2 μ.width (markCofactor μ.W s 0)) := by
  obtain ⟨hX, hY, hs⟩ := ordinary_mark_lists hl hc hp hW
  exact ordinary_mark_block_of_lists _
    (fun y => by rw [hX y]; exact or_congr_right (and_congr_left fun hy =>
      (rowsZ_le_v hl hc hp hW y hy).symm))
    (fun y => by rw [hY y]; exact or_congr_right (and_congr_left fun hy =>
      (colsZ_le_v hl hc hp hW y hy).symm))
    (fun i hi => by
      obtain ⟨j, hj⟩ := (rowsZ_le_v hl hc hp hW s (ordWords hl hW hc hp).2.1).mp ⟨i, hi⟩
      exact hs j hj)

private theorem ordinary_mark_minor_rotate {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a)
    {s t : ℤ} (hp : μ.IsPhases s t) (hW : μ.W.Nonempty) :
    markCofactor μ.rotate.W (μ.widthZ - t) 0 = markCofactor μ.W μ.width t := by
  have hWc := pivot_connected_W hl hc hp hW
  have hU : IsConnectedSkew μ.upper := isConnectedSkew_translate _ hWc
  have hsp : span μ.upper = μ.width := span_translate _
  change diagramAdj (SkewGluing.rotate μ.upper) (μ.widthZ - t) 0 = _
  rw [diagramAdj_rotate hU, hsp]
  change diagramAdj (translate μ.v μ.W) ((μ.width : ℤ) - 0)
    ((μ.width : ℤ) - (μ.widthZ - t)) = _
  rw [diagramAdj_translate hWc]
  have hw : μ.widthZ = (μ.width : ℤ) := rfl
  rw [hw, sub_zero, show (μ.width : ℤ) - (μ.width - t) = t by ring]
  rfl

/-- The normalized opposite field uses the top mark minor, not the first-end minor. -/
theorem ordinary_upper_mark_block {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a)
    {s t : ℤ} (hp : μ.IsPhases s t) (hW : μ.W.Nonempty) :
    Nonempty (OrdinaryMarkBlock (cellProfile (SkewGluing.rotate μ.E)).2 μ.width
      (markCofactor μ.W μ.width t)) := by
  have hl' := MarkedInner.isLegal_rotate hl
  have hc' : μ.rotate.case = .a := by rw [MarkedInner.rotate_case, hc]; rfl
  have hp' := isPhases_rotate (⟨hl, hW⟩ : μ.IsLegalNonempty) hp
  have hW' := MarkedInner.rotate_W_nonempty hW
  have he := ordinary_low_mark_block hl' hc' hp' hW'
  rwa [ordinary_mark_minor_rotate hl hc hp hW, MarkedInner.width_rotate, MarkedInner.rotate_E] at he

/-- The opposite field of the actual two-copy diagram has the same top mark minor. -/
theorem ordinary_upper_mark_block_twoCopy {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a)
    {s t : ℤ} (hp : μ.IsPhases s t) (hW : μ.W.Nonempty) :
    Nonempty (OrdinaryMarkBlock (cellProfile (SkewGluing.rotate (twoCopy μ))).2 μ.width
      (markCofactor μ.W μ.width t)) := by
  have hl' := MarkedInner.isLegal_rotate hl
  have hc' : μ.rotate.case = .a := by
    change μ.case.rotate = .a
    rw [hc]; rfl
  have hp' := isPhases_rotate (⟨hl, hW⟩ : μ.IsLegalNonempty) hp
  have hW' := MarkedInner.rotate_W_nonempty hW
  obtain ⟨hX, hY, hs⟩ := ordinary_mark_lists hl' hc' hp' hW'
  have hv : (μ.rotate.width : ℤ) = μ.width := by rw [MarkedInner.width_rotate]
  rw [← ordinary_mark_minor_rotate hl hc hp hW]
  refine ordinary_mark_block_of_lists _ (s := μ.widthZ - t) (v := μ.width) ?_ ?_ ?_
  · intro y
    rw [hX y, hv]
    exact or_congr_right (and_congr_left fun hy => (rowsZrot_le_v hl hc hp hW y hy).symm)
  · intro y
    rw [hY y, hv]
    exact or_congr_right (and_congr_left fun hy => (colsZrot_le_v hl hc hp hW y hy).symm)
  · intro i hi
    have hvle : μ.widthZ - t ≤ μ.width := by
      have ht := hp.2.2.1
      change (μ.width : ℤ) - t ≤ μ.width
      omega
    obtain ⟨j, hj⟩ := (rowsZrot_le_v hl hc hp hW _ hvle).mp ⟨i, hi⟩
    exact hs j hj

/-- A genuine empty mark has a unit own factor and no marked rows to remove. -/
def ordinary_empty_mark_block {n : ℕ} (P : Profile n) : OrdinaryMarkBlock P 0 1 where
  cut := n
  cut_le := le_rfl
  sign := 0
  rows i := by
    have h := P.xi_pos i.succ
    have hi := i.isLt
    change properRows P i > 0 at h
    omega
  cols i := by
    have h := properCols_pos P i
    have hi := i.isLt
    omega
  minor := by
    have e : lowerCells P n = ∅ := by
      unfold lowerCells
      have h : (Finset.univ.filter fun i : Fin n => n ≤ i.val) = ∅ := by ext i; simp [not_le.mpr i.isLt]
      rw [h]
      simp
    rw [e, cellSchur_empty, pow_zero, MvPolynomial.C_1, one_mul]

end SkewRibbonRecognition
