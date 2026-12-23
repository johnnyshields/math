/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/CellBlocksCross.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.CellBlocksTwo
import SkewRestorationClock.Cell.CopyChild

/-!
# The vector `b` of a cell depends only on the shape of the cell

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`lem:cell-blocks`): "`L_σ/U_{H^σ} = 1 + z^p d_σ (mod z^{S+1})`, `b_σ = d_σ/χ_K`", where
`L_σ` is the intrinsic cell input of `K` in the read `σ`.

For a component `[g, y]` of a padded inverse `L`, `y = g + s`, the inverse `compInv L g y` of the
cell block, shifted by `g`, is the child board of the component (`compInv_eq_child`, a padded
inverse of `toep (s + 1) H` with the selections of the component).  Two components with the same
shape (`hCY`, `hIY`: the selections, shifted by `g`, agree) therefore have the same block
(`blockOf_eq`), hence the same entry `L[g, y]` (`entry_eq`: `(L g y)⁻¹ = borderChi`, a function of
the block: `borderChi_block`) and the same cell input `U_A` through degree `s`
(`coeff_compU_block`).  Since `U` is common to both components of one read, the vectors `b` agree
(`bVec_eq_of_blocks`).  `cross_of_shapes` gives the three cross identities of `cell_blocks_two`
from the shapes of the two components in the plain and in the turned read.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewRestorationClock.Operators SkewRestorationClock.Domino Matrix Finset PowerSeries

variable {K : Type*} [Field K] {n : ℕ}

/-- A sum of a function vanishing off a window `[g, g + s]` is the sum over the window. -/
theorem sum_block {g : ℕ} {s : ℕ} (hs : g + s < n) (F : Fin n → K)
    (hF : ∀ z : Fin n, ¬ ((g : ℕ) ≤ z ∧ (z : ℕ) ≤ g + s) → F z = 0) :
    ∑ z, F z = ∑ k : Fin (s + 1), F ⟨g + k, by omega⟩ := by
  have hinj : Function.Injective (fun k : Fin (s + 1) => (⟨g + k, by omega⟩ : Fin n)) := by
    intro a b hab
    have := congrArg Fin.val hab
    simp only at this
    exact Fin.ext (by omega)
  rw [← Finset.sum_image (f := F) (g := fun k : Fin (s + 1) => (⟨g + k, by omega⟩ : Fin n))
    (fun a _ b _ hab => hinj hab)]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => hF z fun hzw => hz ?_
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨⟨(z : ℕ) - g, by omega⟩, Fin.ext (by simp only; omega)⟩

variable {H : K⟦X⟧} {L : Matrix (Fin n) (Fin n) K} {C I : Finset (Fin n)} {g y : Fin n} {s : ℕ}

theorem toep_shift (hy : (y : ℕ) = g + s) (a b : Fin (s + 1)) :
    toep n H ⟨g + a, by have := y.2; omega⟩ ⟨g + b, by have := y.2; omega⟩ =
      toep (s + 1) H a b := by
  rw [toep_apply, toep_apply]
  simp only
  by_cases hc : (b : ℕ) ≤ a
  · rw [if_pos (show (g : ℕ) + b ≤ g + a by omega), if_pos hc]
    congr 2; omega
  · rw [if_neg (show ¬ ((g : ℕ) + b ≤ g + a) by omega), if_neg hc]

theorem toep_col (hy : (y : ℕ) = g + s) (a : Fin (s + 1)) :
    toep n H ⟨g + a, by have := y.2; omega⟩ g = toep (s + 1) H a 0 := by
  have := toep_shift (H := H) (g := g) (y := y) hy a 0
  simpa using this

theorem toep_row (hy : (y : ℕ) = g + s) (a : Fin (s + 1)) :
    toep n H y ⟨g + a, by have := y.2; omega⟩ = toep (s + 1) H (Fin.last s) a := by
  have h := toep_shift (H := H) (g := g) (y := y) hy (Fin.last s) a
  have e : (⟨g + ((Fin.last s : Fin (s + 1)) : ℕ), by have := y.2; simp; omega⟩ : Fin n) = y :=
    Fin.ext (by simp; omega)
  rw [e] at h
  exact h

theorem toep_cell (hy : (y : ℕ) = g + s) :
    toep n H y g = toep (s + 1) H (Fin.last s) 0 := by
  have h := toep_shift (H := H) (g := g) (y := y) hy (Fin.last s) 0
  have e : (⟨g + ((Fin.last s : Fin (s + 1)) : ℕ), by have := y.2; simp; omega⟩ : Fin n) = y :=
    Fin.ext (by simp; omega)
  have e0 : (⟨g + ((0 : Fin (s + 1)) : ℕ), by have := y.2; simp only [Fin.val_zero]; omega⟩ :
      Fin n) = g := Fin.ext (by simp)
  rw [e, e0] at h
  exact h

/-- The block of `compInv` as a matrix over `Fin (s + 1)`. -/
noncomputable def blockOf (L : Matrix (Fin n) (Fin n) K) (g y : Fin n) (hy : (y : ℕ) = g + s) :
    Matrix (Fin (s + 1)) (Fin (s + 1)) K :=
  Matrix.of fun x z => compInv L g y ⟨g + x, by have := y.2; omega⟩ ⟨g + z, by have := y.2; omega⟩

theorem blk_zero_left (hy : (y : ℕ) = g + s) {c : Fin n} (hc : ¬ ((g : ℕ) ≤ c ∧ (c : ℕ) ≤ g + s))
    (i : Fin n) : compInv L g y c i = 0 :=
  compInv_apply_of_not_mem_left (fun hm => hc (by
    have := Finset.mem_Icc.mp hm
    rw [Fin.le_def, Fin.le_def] at this; omega)) i

theorem blk_zero_right (hy : (y : ℕ) = g + s) {i : Fin n} (hc : ¬ ((g : ℕ) ≤ i ∧ (i : ℕ) ≤ g + s))
    (c : Fin n) : compInv L g y c i = 0 :=
  compInv_apply_of_not_mem_right (fun hm => hc (by
    have := Finset.mem_Icc.mp hm
    rw [Fin.le_def, Fin.le_def] at this; omega)) c

/-- **`borderChi` of the cell block is a function of the block.** -/
theorem borderChi_block (hy : (y : ℕ) = g + s) :
    borderChi (toep n H) (compInv L g y) g y =
      toep (s + 1) H (Fin.last s) 0 - ∑ a : Fin (s + 1), toep (s + 1) H (Fin.last s) a *
        ∑ b : Fin (s + 1), blockOf L g y hy a b * toep (s + 1) H b 0 := by
  have hs : (g : ℕ) + s < n := by have := y.2; omega
  have e1 : borderChi (toep n H) (compInv L g y) g y = toep n H y g -
      ∑ c, toep n H y c * ∑ i, compInv L g y c i * toep n H i g := rfl
  rw [e1, toep_cell hy]
  congr 1
  rw [sum_block hs (fun c => toep n H y c * ∑ i, compInv L g y c i * toep n H i g)]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [toep_row hy]
    congr 1
    rw [sum_block hs (fun i => compInv L g y ⟨g + a, by have := y.2; omega⟩ i * toep n H i g)]
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [toep_col hy]; rfl
    · intro z hz
      rw [blk_zero_right hy hz, zero_mul]
  · intro c hc
    have : ∑ i, compInv L g y c i * toep n H i g = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [blk_zero_left hy hc, zero_mul]
    rw [this, mul_zero]

/-- **The cell input `U_A` through degree `s` is a function of the block.** -/
theorem coeff_compU_block (hy : (y : ℕ) = g + s) (m : Fin (s + 1)) :
    coeff m (compU H L g y) = (if (m : ℕ) = 0 then 1 else 0) -
      ∑ b : Fin (s + 1), blockOf L g y hy m b * toep (s + 1) H b 0 := by
  have hm2 := m.2
  have hs : (g : ℕ) + s < n := by have := y.2; omega
  unfold compU
  rw [coeff_vecSeries _ _ (show (g : ℕ) + m < n by omega)]
  have e1 : borderU (toep n H) (compInv L g y) g ⟨(g : ℕ) + m, by omega⟩ =
      (Pi.single g (1 : K) : Fin n → K) ⟨(g : ℕ) + m, by omega⟩ -
        ∑ i, compInv L g y ⟨(g : ℕ) + m, by omega⟩ i * toep n H i g := by
    simp only [borderU, Pi.sub_apply, Matrix.mulVec, dotProduct]
  rw [e1]
  congr 1
  · simp only [Pi.single_apply]
    by_cases hm : (m : ℕ) = 0
    · have : (⟨(g : ℕ) + m, by omega⟩ : Fin n) = g := Fin.ext (by simp only [Fin.val_mk]; omega)
      simp [this, hm]
    · have : (⟨(g : ℕ) + m, by omega⟩ : Fin n) ≠ g := fun h => hm (by
        have := congrArg Fin.val h; simp only [Fin.val_mk] at this; omega)
      simp [this, hm]
  · rw [sum_block hs (fun i => compInv L g y ⟨(g : ℕ) + m, by omega⟩ i * toep n H i g)]
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [toep_col hy]; rfl
    · intro z hz
      rw [blk_zero_right hy hz, zero_mul]


section Cross

variable {g₁ y₁ g₂ y₂ : Fin n}

/-- **Two components of the same shape have the same block.**  `hCY`, `hIY`: the selections of the
two components, read from `g₁` and `g₂`, agree (`x ∈ (C ∩ [g, y]) \ {g}`,
`x ∈ (I ∩ [g, y]) \ {y}`). -/
theorem blockOf_eq {H : K⟦X⟧} {L : Matrix (Fin n) (Fin n) K} {C I : Finset (Fin n)}
    (h₁ : CompData (toep n H) L C I g₁ y₁) (h₂ : CompData (toep n H) L C I g₂ y₂)
    (hy₁ : (y₁ : ℕ) = g₁ + s) (hy₂ : (y₂ : ℕ) = g₂ + s)
    (hCY : ∀ x : Fin (s + 1), (⟨g₁ + x, by have := y₁.2; omega⟩ : Fin n) ∈
        (C ∩ Icc g₁ y₁).erase g₁ ↔
      (⟨g₂ + x, by have := y₂.2; omega⟩ : Fin n) ∈ (C ∩ Icc g₂ y₂).erase g₂)
    (hIY : ∀ x : Fin (s + 1), (⟨g₁ + x, by have := y₁.2; omega⟩ : Fin n) ∈
        (I ∩ Icc g₁ y₁).erase y₁ ↔
      (⟨g₂ + x, by have := y₂.2; omega⟩ : Fin n) ∈ (I ∩ Icc g₂ y₂).erase y₂) :
    blockOf L g₁ y₁ hy₁ = blockOf L g₂ y₂ hy₂ := by
  classical
  have hY := compInv_shift_inv h₁ hy₁
    (CY := Finset.univ.filter fun x : Fin (s + 1) => (⟨g₁ + x, by have := y₁.2; omega⟩ : Fin n) ∈
      (C ∩ Icc g₁ y₁).erase g₁)
    (IY := Finset.univ.filter fun x : Fin (s + 1) => (⟨g₁ + x, by have := y₁.2; omega⟩ : Fin n) ∈
      (I ∩ Icc g₁ y₁).erase y₁) (by simp) (by simp)
  ext x z
  have := compInv_eq_child h₂ hy₂ hY (by intro x; simp [hCY]) (by intro x; simp [hIY]) x z
  simpa [blockOf] using this

variable [NeZero n] {H : K⟦X⟧} {L : Matrix (Fin n) (Fin n) K} {C I : Finset (Fin n)}

theorem entry_eq (h₁ : CompData (toep n H) L C I g₁ y₁) (h₂ : CompData (toep n H) L C I g₂ y₂)
    (hy₁ : (y₁ : ℕ) = g₁ + s) (hy₂ : (y₂ : ℕ) = g₂ + s)
    (hblk : blockOf L g₁ y₁ hy₁ = blockOf L g₂ y₂ hy₂) : L g₁ y₁ = L g₂ y₂ := by
  have e1 := h₁.compInv_borderChi
  have e2 := h₂.compInv_borderChi
  rw [borderChi_block hy₁, hblk] at e1
  rw [borderChi_block hy₂] at e2
  exact inv_injective (e1.symm.trans e2)

/-- **The vector `b` of a cell is a function of its block**: two components of the same shape in the
same read have the same `b` (`y = g + (p + w)`). -/
theorem bVec_eq_of_blocks (h₁ : CompData (toep n H) L C I g₁ y₁)
    (h₂ : CompData (toep n H) L C I g₂ y₂) {p w : ℕ}
    (hy₁ : (y₁ : ℕ) = g₁ + (p + w)) (hy₂ : (y₂ : ℕ) = g₂ + (p + w))
    (hblk : blockOf L g₁ y₁ hy₁ = blockOf L g₂ y₂ hy₂) :
    bVec H L g₁ y₁ p w = bVec H L g₂ y₂ p w := by
  funext k
  have hk := k.2
  simp only [bVec, dSer]
  rw [entry_eq h₁ h₂ hy₁ hy₂ hblk]
  congr 1
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun ab hab => ?_
  have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
  have hlt : ab.1 < p + w + 1 := by omega
  have := coeff_compU_block (H := H) (L := L) hy₁ ⟨ab.1, hlt⟩
  have h' := coeff_compU_block (H := H) (L := L) hy₂ ⟨ab.1, hlt⟩
  rw [hblk] at this
  have e : coeff ab.1 (compU H L g₁ y₁) = coeff ab.1 (compU H L g₂ y₂) := by
    simp only at this h'
    rw [this, h']
  rw [e]

end Cross

section Shapes

variable {m : ℕ} {H : K⟦X⟧} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
  {C I : Finset (Fin (m + 1))} {g₁ y₁ g₂ y₂ : Fin (m + 1)} {p w : ℕ} {W : K⟦X⟧}

/-- **The three cross identities of `cell_blocks_two` from the shapes of the components.**  `R₁`,
`R₂` are cells of the read `L`; the plain components `[g₁, y₁]`, `[g₂, y₂]` have the same
selections (`hCY`, `hIY`) and so do their reflections in the turned read (`hCYt`, `hIYt`). -/
theorem cross_of_shapes (R₁ : CellRead H L C I g₁ y₁ p w W) (R₂ : CellRead H L C I g₂ y₂ p w W)
    (hCY : ∀ x : Fin (p + w + 1), (⟨g₁ + x, by have := R₁.hy; have := y₁.2; omega⟩ : Fin (m + 1)) ∈
        (C ∩ Icc g₁ y₁).erase g₁ ↔
      (⟨g₂ + x, by have := R₂.hy; have := y₂.2; omega⟩ : Fin (m + 1)) ∈
        (C ∩ Icc g₂ y₂).erase g₂)
    (hIY : ∀ x : Fin (p + w + 1), (⟨g₁ + x, by have := R₁.hy; have := y₁.2; omega⟩ : Fin (m + 1)) ∈
        (I ∩ Icc g₁ y₁).erase y₁ ↔
      (⟨g₂ + x, by have := R₂.hy; have := y₂.2; omega⟩ : Fin (m + 1)) ∈
        (I ∩ Icc g₂ y₂).erase y₂)
    (hCYt : ∀ x : Fin (p + w + 1), (⟨(y₁.rev : ℕ) + x, by
          have := R₁.turn.hy; have := g₁.rev.2; omega⟩ : Fin (m + 1)) ∈
        ((I.map Fin.revPerm.toEmbedding) ∩ Icc y₁.rev g₁.rev).erase y₁.rev ↔
      (⟨(y₂.rev : ℕ) + x, by have := R₂.turn.hy; have := g₂.rev.2; omega⟩ : Fin (m + 1)) ∈
        ((I.map Fin.revPerm.toEmbedding) ∩ Icc y₂.rev g₂.rev).erase y₂.rev)
    (hIYt : ∀ x : Fin (p + w + 1), (⟨(y₁.rev : ℕ) + x, by
          have := R₁.turn.hy; have := g₁.rev.2; omega⟩ : Fin (m + 1)) ∈
        ((C.map Fin.revPerm.toEmbedding) ∩ Icc y₁.rev g₁.rev).erase g₁.rev ↔
      (⟨(y₂.rev : ℕ) + x, by have := R₂.turn.hy; have := g₂.rev.2; omega⟩ : Fin (m + 1)) ∈
        ((C.map Fin.revPerm.toEmbedding) ∩ Icc y₂.rev g₂.rev).erase g₂.rev) :
    bVec H (antiT L) y₁.rev g₁.rev p w = bVec H (antiT L) y₂.rev g₂.rev p w ∧
      bVec H L g₂ y₂ p w = bVec H L g₁ y₁ p w ∧ L g₂ y₂ = L g₁ y₁ := by
  have hb := blockOf_eq (s := p + w) R₁.comp R₂.comp R₁.hy R₂.hy hCY hIY
  have hbt := blockOf_eq (s := p + w) R₁.turn.comp R₂.turn.comp R₁.turn.hy R₂.turn.hy hCYt hIYt
  exact ⟨bVec_eq_of_blocks R₁.turn.comp R₂.turn.comp R₁.turn.hy R₂.turn.hy hbt,
    (bVec_eq_of_blocks R₁.comp R₂.comp R₁.hy R₂.hy hb).symm,
    (entry_eq R₁.comp R₂.comp R₁.hy R₂.hy hb).symm⟩

end Shapes

end SkewRestorationClock.Cell
