/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/TwoStartsKFlags.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.TwoStartsKBoard
import SkewRestorationClock.Cell.CompUnitCellRead
import SkewRestorationClock.Compensation.Comp2FlagLayout

/-!
# Flags of a cell component against the flags of `K`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`: "every cell component [...] a translate of `K`"; the first and last `p`-diagonal
windows of `K` agree with those of `H`) in the form used by `sec:cell`.

* `fin_flag_left`, `fin_flag_right`: if the positions `g + x` of a selection `C` (resp. `I`) are
  those of the flags `Sk` of `K` for `1 ≤ x ≤ s` (resp. `x < s`), then the selection of the
  component `[g, g + s]`, `(C ∩ [g, y]) \ {g}` (resp. `(I ∩ [g, y]) \ {y}`), read at `g + x`, is
  `Sk`.
* `turn_flag_iff_left`, `turn_flag_iff_right`: the selections of the turned component, read at
  `rev y + x`, are those of the plain component read at `g + (s - x)`.
* `col_flag_of_word`, `row_flag_of_word`: equal words at positions give equal flags.
* `blk_antiT_window`: the block of a reflected matrix at the reflected window is the reflection of
  the block.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Domino
  SkewRestorationClock.Ribbon SkewRestorationClock.Windows SkewRestorationClock.Compensation
  SkewRestorationClock.Words Matrix PowerSeries Finset

/-- Equal words give equal column flags. -/
theorem col_flag_of_word {a a' : ℕ} (Q : Profile a) (Q' : Profile a') (k k' : ℕ)
    (hk : k ≤ Prof.span Q) (hk' : k' ≤ Prof.span Q') (h : wordY Q.cells k = wordY Q'.cells k')
    (h0 : k = 0 ↔ k' = 0) : k ∈ profCols Q ↔ k' ∈ profCols Q' := by
  rw [← col_iff_flags Q hk, ← col_iff_flags Q' hk', h]
  exact and_congr Iff.rfl (not_congr h0)

/-- Equal words give equal row flags. -/
theorem row_flag_of_word {a a' : ℕ} (Q : Profile a) (Q' : Profile a') (k k' : ℕ)
    (hk : k ≤ Prof.span Q) (hk' : k' ≤ Prof.span Q') (h : wordX Q.cells k = wordX Q'.cells k')
    (h0 : k = Prof.span Q ↔ k' = Prof.span Q') : k ∈ profRows Q ↔ k' ∈ profRows Q' := by
  rw [← row_iff_flags Q hk, ← row_iff_flags Q' hk', h]
  exact and_congr Iff.rfl (not_congr h0)

section Fin

variable {m : ℕ}

/-- The selection of a component, read at `g + x`, in terms of the flags `Sk` of `K`
(columns: the endpoint `g` is erased). -/
theorem fin_flag_left {C : Finset (Fin (m + 1))} {Sc Sk : Finset ℕ}
    (hC : ∀ k : Fin (m + 1), k ∈ C ↔ (k : ℕ) ∈ Sc) {g y : Fin (m + 1)} {s : ℕ}
    (hy : (y : ℕ) = g + s) (h0 : 0 ∉ Sk)
    (hK : ∀ x, 1 ≤ x → x ≤ s → ((g : ℕ) + x ∈ Sc ↔ x ∈ Sk)) (x : Fin (s + 1)) :
    (⟨(g : ℕ) + x, by have := y.2; have := x.2; omega⟩ : Fin (m + 1)) ∈ (C ∩ Icc g y).erase g ↔
      x ∈ Finset.univ.filter fun j : Fin (s + 1) => (j : ℕ) ∈ Sk := by
  have hx := x.2
  simp only [Finset.mem_erase, Finset.mem_inter, Finset.mem_Icc, Fin.le_def, ne_eq, Fin.ext_iff,
    hC, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h : (x : ℕ) = 0
  · constructor
    · intro hh; exact absurd (by omega : (g : ℕ) + x = g) hh.1
    · intro hh; rw [h] at hh; exact absurd hh h0
  · rw [← hK x (by omega) (by omega)]
    constructor
    · intro hh; exact hh.2.1
    · intro hh; exact ⟨by omega, hh, by omega, by omega⟩

/-- The selection of a component, read at `g + x`, in terms of the flags `Sk` of `K`
(rows: the endpoint `y` is erased). -/
theorem fin_flag_right {I : Finset (Fin (m + 1))} {Sc Sk : Finset ℕ}
    (hI : ∀ k : Fin (m + 1), k ∈ I ↔ (k : ℕ) ∈ Sc) {g y : Fin (m + 1)} {s : ℕ}
    (hy : (y : ℕ) = g + s) (hs : s ∉ Sk)
    (hK : ∀ x, x < s → ((g : ℕ) + x ∈ Sc ↔ x ∈ Sk)) (x : Fin (s + 1)) :
    (⟨(g : ℕ) + x, by have := y.2; have := x.2; omega⟩ : Fin (m + 1)) ∈ (I ∩ Icc g y).erase y ↔
      x ∈ Finset.univ.filter fun j : Fin (s + 1) => (j : ℕ) ∈ Sk := by
  have hx := x.2
  simp only [Finset.mem_erase, Finset.mem_inter, Finset.mem_Icc, Fin.le_def, ne_eq, Fin.ext_iff,
    hI, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h : (x : ℕ) = s
  · constructor
    · intro hh; exact absurd (by omega : (g : ℕ) + x = y) hh.1
    · intro hh; rw [h] at hh; exact absurd hh hs
  · rw [← hK x (by omega)]
    constructor
    · intro hh; exact hh.2.1
    · intro hh; exact ⟨by omega, hh, by omega, by omega⟩

theorem mem_map_rev_iff {S : Finset (Fin (m + 1))} (a : Fin (m + 1)) :
    a ∈ S.map Fin.revPerm.toEmbedding ↔ a.rev ∈ S := by
  rw [Finset.mem_map_equiv]
  simp [Fin.revPerm]

/-- The selection of the turned component, read at `rev y + x`, is that of the plain component read
at `g + (s - x)` (the endpoint `y` is erased on both sides). -/
theorem turn_flag_iff_right {I : Finset (Fin (m + 1))} {g y : Fin (m + 1)} {s : ℕ}
    (hy : (y : ℕ) = g + s) (x : Fin (s + 1)) :
    (⟨(y.rev : ℕ) + x, by have := y.2; have := g.2; have := x.2; simp only [Fin.val_rev]; omega⟩ :
        Fin (m + 1)) ∈ ((I.map Fin.revPerm.toEmbedding) ∩ Icc y.rev g.rev).erase y.rev ↔
      (⟨(g : ℕ) + (s - x), by have := y.2; have := x.2; omega⟩ : Fin (m + 1)) ∈
        (I ∩ Icc g y).erase y := by
  have hx := x.2
  have hym := y.2
  have hgm := g.2
  have hrev : (⟨(y.rev : ℕ) + x, by simp only [Fin.val_rev]; omega⟩ : Fin (m + 1)).rev =
      ⟨(g : ℕ) + (s - x), by omega⟩ := Fin.ext (by simp only [Fin.val_rev]; omega)
  have h1 : (⟨(y.rev : ℕ) + x, by simp only [Fin.val_rev]; omega⟩ : Fin (m + 1)) ∈
      I.map Fin.revPerm.toEmbedding ↔ (⟨(g : ℕ) + (s - x), by omega⟩ : Fin (m + 1)) ∈ I := by
    rw [mem_map_rev_iff, hrev]
  simp only [Finset.mem_erase, Finset.mem_inter, Finset.mem_Icc, Fin.le_def, ne_eq, Fin.ext_iff,
    Fin.val_rev]
  constructor
  · rintro ⟨k1, k2, k3, k4⟩
    exact ⟨by omega, h1.1 k2, by omega, by omega⟩
  · rintro ⟨k1, k2, k3, k4⟩
    exact ⟨by omega, h1.2 k2, by omega, by omega⟩

/-- Columns: the same with the endpoint `g` erased in the plain component (`rev g` in the turned
one). -/
theorem turn_flag_iff_left {C : Finset (Fin (m + 1))} {g y : Fin (m + 1)} {s : ℕ}
    (hy : (y : ℕ) = g + s) (x : Fin (s + 1)) :
    (⟨(y.rev : ℕ) + x, by have := y.2; have := g.2; have := x.2; simp only [Fin.val_rev]; omega⟩ :
        Fin (m + 1)) ∈ ((C.map Fin.revPerm.toEmbedding) ∩ Icc y.rev g.rev).erase g.rev ↔
      (⟨(g : ℕ) + (s - x), by have := y.2; have := x.2; omega⟩ : Fin (m + 1)) ∈
        (C ∩ Icc g y).erase g := by
  have hx := x.2
  have hym := y.2
  have hgm := g.2
  have hrev : (⟨(y.rev : ℕ) + x, by simp only [Fin.val_rev]; omega⟩ : Fin (m + 1)).rev =
      ⟨(g : ℕ) + (s - x), by omega⟩ := Fin.ext (by simp only [Fin.val_rev]; omega)
  have h1 : (⟨(y.rev : ℕ) + x, by simp only [Fin.val_rev]; omega⟩ : Fin (m + 1)) ∈
      C.map Fin.revPerm.toEmbedding ↔ (⟨(g : ℕ) + (s - x), by omega⟩ : Fin (m + 1)) ∈ C := by
    rw [mem_map_rev_iff, hrev]
  simp only [Finset.mem_erase, Finset.mem_inter, Finset.mem_Icc, Fin.le_def, ne_eq, Fin.ext_iff,
    Fin.val_rev]
  constructor
  · rintro ⟨k1, k2, k3, k4⟩
    exact ⟨by omega, h1.1 k2, by omega, by omega⟩
  · rintro ⟨k1, k2, k3, k4⟩
    exact ⟨by omega, h1.2 k2, by omega, by omega⟩

end Fin

/-- **The block of a reflected matrix at the reflected window is the reflection of the block.** -/
theorem blk_antiT_window {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField)
    {g y : Fin (m + 1)} {s : ℕ} (hy : (y : ℕ) = g + s) :
    Operators.blk (antiT M) (y.rev : ℕ) (y.rev : ℕ) (s + 1) =
      antiT (Operators.blk M (g : ℕ) (g : ℕ) (s + 1)) := by
  have hym := y.2
  ext i j
  have hi := i.2
  have hj := j.2
  simp only [Operators.blk, Matrix.of_apply, Operators.ext, antiT_apply]
  rw [dif_pos (by simp only [Fin.val_rev]; omega), dif_pos (by omega)]
  congr 1 <;> congr 1 <;> apply Fin.ext <;> simp only [Fin.val_rev, Fin.val_mk] <;> omega

end SkewRestorationClock.Cell
