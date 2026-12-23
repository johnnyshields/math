/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/CopyWindow.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Cell.CopyGaugeCut
import SkewRestorationClock.Cell.CopyChild

/-!
# The cell-gauge projection is the projection of the child board

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal
head» (`lem:cell-blocks`, `eq:free-first`).

For a cell `[g, g + s]` of the read `L` with child board `LY` of span `s`
(`LY x z = compInv L g y (g + x) (g + z)`, `compInv_eq_child`):
* `compU_coeff_eq`: the cell input `U_A` (`compU`) agrees with `unitU s LY H` through degree `s`;
* `pCell_sub_eq_projOp`: the principal block of `pCell` at offset `g` is `projOp s LY H`
  (Toeplitz shift invariance);
* `pCell_block_eq_projOp_block`: the terminal block `blk (pCell ..) (g + p)` of the head window is
  `Operators.blk (projOp s LY H) p p (w + 1)`, for `s = p + w`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewRestorationClock.Operators SkewRestorationClock.Domino Matrix Finset PowerSeries

variable {K : Type*} [Field K] {n s : ℕ}

/-- A sum over `Fin n` of a function supported in `[g, g + s]` is the sum over the window. -/
theorem sum_fin_shift (F : Fin n → K) (g : ℕ) (hs : g + s < n)
    (hF : ∀ k : Fin n, ((k : ℕ) < g ∨ g + s < (k : ℕ)) → F k = 0) :
    ∑ k, F k = ∑ x : Fin (s + 1), F ⟨g + x, by have := x.2; omega⟩ := by
  have hinj : Function.Injective (fun x : Fin (s + 1) =>
      (⟨g + x, by have := x.2; omega⟩ : Fin n)) := fun a b h =>
    Fin.ext (by have := congrArg Fin.val h; simp only at this; omega)
  rw [← Finset.sum_image (f := F) (g := fun x : Fin (s + 1) =>
    (⟨g + x, by have := x.2; omega⟩ : Fin n)) (fun a _ b _ h => hinj h)]
  refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_).symm
  by_contra hne
  have hk' : g ≤ (k : ℕ) ∧ (k : ℕ) ≤ g + s := by
    by_contra hh
    exact hne (hF k (by omega))
  apply hk
  rw [Finset.mem_image]
  exact ⟨⟨(k : ℕ) - g, by omega⟩, Finset.mem_univ _, Fin.ext (by simp only; omega)⟩

theorem compInv_zero_of_not {L : Matrix (Fin n) (Fin n) K} {g y c i : Fin n}
    (h : ¬ (c ∈ Icc g y ∧ i ∈ Icc g y)) : compInv L g y c i = 0 := by
  unfold compInv
  simp only [Matrix.of_apply, if_neg h]

/-- The principal block of a triple product, when the middle factor is supported on the window. -/
theorem sub_triple (A B Cm : Matrix (Fin n) (Fin n) K) (g : ℕ) (hs : g + s < n)
    (hC : ∀ k l : Fin n, ((k : ℕ) < g ∨ g + s < (k : ℕ) ∨ (l : ℕ) < g ∨ g + s < (l : ℕ)) →
      Cm k l = 0) (x z : Fin (s + 1)) :
    (A * Cm * B) ⟨g + x, by have := x.2; omega⟩ ⟨g + z, by have := z.2; omega⟩ =
      ∑ k' : Fin (s + 1), ∑ l' : Fin (s + 1),
        A ⟨g + x, by have := x.2; omega⟩ ⟨g + k', by have := k'.2; omega⟩ *
          Cm ⟨g + k', by have := k'.2; omega⟩ ⟨g + l', by have := l'.2; omega⟩ *
          B ⟨g + l', by have := l'.2; omega⟩ ⟨g + z, by have := z.2; omega⟩ := by
  rw [mul3_apply]
  rw [sum_fin_shift (s := s) _ g hs]
  · refine Finset.sum_congr rfl fun k' _ => ?_
    rw [sum_fin_shift (s := s) _ g hs]
    intro l hl
    rw [hC _ _ (Or.inr (Or.inr hl)), mul_zero, zero_mul]
  · intro k hk
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [hC _ _ (by rcases hk with h | h; exact Or.inl h; exact Or.inr (Or.inl h)), mul_zero,
      zero_mul]

/-- **The cell input agrees with the input of the child board through degree `s`.** -/
theorem compU_coeff_eq {H : K⟦X⟧} {L : Matrix (Fin n) (Fin n) K} {g y : Fin n} (hy : (y : ℕ) = g + s)
    {LY : Matrix (Fin (s + 1)) (Fin (s + 1)) K}
    (hLY : ∀ x z : Fin (s + 1), LY x z =
      compInv L g y ⟨g + x, by have := y.2; have := x.2; omega⟩
        ⟨g + z, by have := y.2; have := z.2; omega⟩) :
    ∀ c ≤ s, coeff c (compU H L g y) = coeff c (unitU s LY H) := by
  intro c hc
  have hyn := y.2
  have hgc : (g : ℕ) + c < n := by omega
  rw [compU, coeff_vecSeries _ _ hgc]
  unfold unitU
  rw [map_sub, coeff_one, coeff_ofVec_of_lt _ (by omega : c < s + 1)]
  simp only [borderU, Pi.sub_apply, Pi.single_apply, Matrix.mulVec, dotProduct, coeffVec]
  have hdelta : ((⟨(g : ℕ) + c, hgc⟩ : Fin n) = g) ↔ c = 0 := by
    constructor
    · intro h; have := congrArg Fin.val h; simp only at this; omega
    · intro h; subst h; exact Fin.ext (by simp)
  have hsum : ∑ k : Fin n, compInv L g y ⟨(g : ℕ) + c, hgc⟩ k * toep n H k g =
      ∑ j : Fin (s + 1), LY ⟨c, by omega⟩ j * coeff (j : ℕ) H := by
    rw [sum_fin_shift (s := s) _ g (by omega)]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [hLY ⟨c, by omega⟩ j, toep_apply]
      simp only [le_add_iff_nonneg_right, zero_le, if_true, Nat.add_sub_cancel_left]
    · intro k hk
      rw [compInv_zero_of_not, zero_mul]
      rintro ⟨_, h2⟩
      have := Finset.mem_Icc.1 h2
      have := Fin.le_def.1 this.1
      have := Fin.le_def.1 (Finset.mem_Icc.1 h2).2
      omega
  rw [hsum]
  by_cases h0 : c = 0
  · simp [hdelta, h0]
  · simp [h0, hdelta]

/-- **The principal block of `pCell` at offset `g` is the projection of the child board.** -/
theorem pCell_sub_eq_projOp [NeZero n] {H : K⟦X⟧} {L : Matrix (Fin n) (Fin n) K}
    {C I : Finset (Fin n)} {g y : Fin n} (h : CompData (toep n H) L C I g y)
    (hy : (y : ℕ) = g + s) {LY : Matrix (Fin (s + 1)) (Fin (s + 1)) K}
    (hLY : ∀ x z : Fin (s + 1), LY x z =
      compInv L g y ⟨g + x, by have := y.2; have := x.2; omega⟩
        ⟨g + z, by have := y.2; have := z.2; omega⟩) (x z : Fin (s + 1)) :
    pCell H L g y ⟨g + x, by have := y.2; have := x.2; omega⟩
        ⟨g + z, by have := y.2; have := z.2; omega⟩ = projOp s LY H x z := by
  have hyn := y.2
  have hs : (g : ℕ) + s < n := by omega
  have hU0 : constantCoeff (compU H L g y) ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_compU_zero h]; exact one_ne_zero
  have e1 : mulMat s (compU H L g y)⁻¹ = mulMat s (unitU s LY H)⁻¹ :=
    mulMat_congr (inv_coeff_congr (compU_coeff_eq hy hLY) hU0)
  have e2 : mulMat s (H * compU H L g y) = mulMat s (valueV s LY H) :=
    mulMat_congr fun k hk => coeff_mul_congr (B := s + 1) (fun _ _ => rfl)
      (fun j hj => compU_coeff_eq hy hLY j (by omega)) (by omega)
  have hC : ∀ k l : Fin n, ((k : ℕ) < g ∨ g + s < (k : ℕ) ∨ (l : ℕ) < g ∨ g + s < (l : ℕ)) →
      compInv L g y k l = 0 := by
    intro k l hkl
    refine compInv_zero_of_not ?_
    rintro ⟨h1, h2⟩
    have a1 := Finset.mem_Icc.1 h1
    have a2 := Finset.mem_Icc.1 h2
    have := Fin.le_def.1 a1.1; have := Fin.le_def.1 a1.2
    have := Fin.le_def.1 a2.1; have := Fin.le_def.1 a2.2
    omega
  unfold pCell
  rw [sub_triple _ _ _ g hs hC x z, projOp_eq, mul3_apply, ← e1, ← e2]
  refine Finset.sum_congr rfl fun k' _ => Finset.sum_congr rfl fun l' _ => ?_
  have ht : ∀ (F : K⟦X⟧) (a b : Fin (s + 1)),
      toep n F ⟨g + a, by have := a.2; omega⟩ ⟨g + b, by have := b.2; omega⟩ = mulMat s F a b := by
    intro F a b
    rw [toep_apply, mulMat_apply]
    simp only [Fin.val_mk]
    by_cases hba : (b : ℕ) ≤ a
    · rw [if_pos (by omega), if_pos hba, show (g : ℕ) + a - (g + b) = (a : ℕ) - b by omega]
    · rw [if_neg (by omega), if_neg hba]
  rw [ht, ht, hLY k' l']

/-- **`hT`: the terminal block of the cell-gauge projection is the terminal block of the child
board's projection.**  `s = p + w`, the window at `p`. -/
theorem pCell_block_eq_projOp_block [NeZero n] {H : K⟦X⟧} {L : Matrix (Fin n) (Fin n) K}
    {C I : Finset (Fin n)} {g y : Fin n} {p w : ℕ} (h : CompData (toep n H) L C I g y)
    (hy : (y : ℕ) = g + (p + w)) {LY : Matrix (Fin (p + w + 1)) (Fin (p + w + 1)) K}
    (hLY : ∀ x z : Fin (p + w + 1), LY x z =
      compInv L g y ⟨g + x, by have := y.2; have := x.2; omega⟩
        ⟨g + z, by have := y.2; have := z.2; omega⟩) (hs : (g : ℕ) + p + w < n) :
    blk (pCell H L g y) ((g : ℕ) + p) hs = Operators.blk (projOp (p + w) LY H) p p (w + 1) := by
  ext i j
  have hi := i.2
  have hj := j.2
  simp only [blk, Matrix.of_apply, Operators.blk, Operators.ext]
  rw [dif_pos ⟨by omega, by omega⟩]
  have := pCell_sub_eq_projOp (s := p + w) h hy hLY ⟨p + i, by omega⟩ ⟨p + j, by omega⟩
  rw [← this]
  congr 1 <;> exact Fin.ext (by simp only; omega)

section Window

variable {m : ℕ} [NeZero (m + 1)] {H : K⟦X⟧} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
  {C I : Finset (Fin (m + 1))} {g y : Fin (m + 1)} {p w : ℕ} {W : K⟦X⟧}

/-- **`hT` for a cell with the cut at `g + p`**: the terminal head `E.T 1` of `cell_blocks_pair` is
the terminal block of the projection of the child board `LY` (profile board of the cell `K`), in
the gauge of that board. -/
theorem hT_window (R : CellRead H L C I g y p w W) (E : EndHeads K w W)
    (hcut : ∀ x z : Fin (m + 1), (x : ℕ) < g + p → g + p ≤ (z : ℕ) → compInv L g y x z = 0)
    (hs2 : (g : ℕ) + p + w < m + 1)
    (hT : E.T 1 = blk (properP H L g y) ((g : ℕ) + p) hs2)
    {LY : Matrix (Fin (p + w + 1)) (Fin (p + w + 1)) K}
    (hLY : ∀ x z : Fin (p + w + 1), LY x z =
      compInv L g y ⟨g + x, by have := y.2; have := R.hy; have := x.2; omega⟩
        ⟨g + z, by have := y.2; have := R.hy; have := z.2; omega⟩) :
    E.T 1 = Operators.blk (projOp (p + w) LY H) p p (w + 1) := by
  rw [cell_blocks_pair_cut R E hcut hs2 hT]
  exact pCell_block_eq_projOp_block R.comp R.hy hLY hs2

end Window

end SkewRestorationClock.Cell
