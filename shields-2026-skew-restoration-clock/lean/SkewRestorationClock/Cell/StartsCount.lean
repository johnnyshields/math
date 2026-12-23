/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.StartsEntries

/-!
# The count of starts from the corner entries of `P_+ + P_-`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`): "The number of starts at a given position in the two reads together is common to
both boards."

The mechanism of the proof is that of the paper: the paired sum `P_+ + P_-` of the two readings is
common to the source and the mate (`pairedSumAt_of_profiles`, `lem:paired`); its entry `(i p, i p + s)`,
`s = p + w`, is the corner `L(g, y) = 1/χ` of a cell `[g, y]` that starts at `i p` in the plain read or
whose reflection starts there (`entry_plain`, `entry_turn`), and vanishes otherwise.  Hence
`κ · StartCount P i` is that entry, `κ` the common corner of the cells.

* `startCount_eq_ite`: `StartCount P i` as the number of cells at `i p` in the two reads.
* `cellBlocksCount_of_corner`: `CellBlocksCount P₁ P₂` from the common corner `κ ≠ 0` of the cells of
  both profiles (hypotheses `hκ₁`, `hκ₂`: the entry `L(g, y)` of every positive component of span `s`
  of the proper board is `κ`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Windows
  SkewRestorationClock.Words SkewRestorationClock.Grid Matrix PowerSeries

open Classical in
/-- **`StartCount` as the number of cells at `i p` in the two reads**, in the cell setting. -/
theorem startCount_eq_ite {n p w : ℕ} (P : Profile n) (hp0 : 0 < p) (hwp : w < p)
    (hcells : ∀ A B, IsPosComp (profRows P, profCols P) A B → p ≤ B - A → B = A + (p + w)) (i : ℕ) :
    StartCount P p w i =
      (if IsPosComp (profRows P, profCols P) (i * p) (i * p + (p + w)) then 1 else 0) +
      (if IsPosComp (profRows P, profCols P) (Prof.span P - (i * p + (p + w))) (Prof.span P - i * p)
        then 1 else 0) := by
  unfold StartCount
  congr 1
  · refine if_congr ?_ rfl rfl
    constructor
    · rintro ⟨l, A, B, hc, hl, hA, hB⟩
      have := hcells A B hc hl
      have hl1 : l = 1 := by
        have e : (i + l) * p + w = i * p + l * p + w := by ring
        have : l * p = p := by
          have h1 : B = A + (p + w) := this
          rw [hA, hB, e] at h1
          omega
        exact (Nat.mul_left_cancel_iff (by omega : 0 < p)).1 (by rw [mul_comm, this, mul_one])
      subst hl1
      rw [hA] at hc
      have e : (i + 1) * p + w = i * p + (p + w) := by ring
      rw [hB, e] at hc
      exact hc
    · intro h
      exact ⟨1, i * p, i * p + (p + w), h, by omega, rfl, by ring⟩
  · refine if_congr ?_ rfl rfl
    constructor
    · rintro ⟨l, A, B, hc, hl, hA, hB⟩
      have hr := isPosComp_reflect P.rotate hc
      rw [Profile.rotate_rotate, Domino.span_rotate_eq] at hr
      have hbs : B < Prof.span P.rotate := rows_lt_span P.rotate (posComp_b hc).1
      rw [Domino.span_rotate_eq] at hbs
      have := hcells _ _ hr (by have := hc.1; omega)
      have e1 : B - A = p + w := by have := hc.1; omega
      have e2 : Prof.span P - B = Prof.span P - (i * p + (p + w)) := by omega
      rw [e2] at hr
      have e3 : Prof.span P - A = Prof.span P - i * p := by rw [hA]
      rw [e3] at hr
      exact hr
    · intro h
      have hyl := rows_lt_span P (posComp_b h).1
      have hga := cols_pos _ (posComp_a h).1
      have hr := isPosComp_reflect P h
      have e1 : Prof.span P - (Prof.span P - i * p) = i * p := by have := h.1; omega
      have e2 : Prof.span P - (Prof.span P - (i * p + (p + w))) = i * p + (p + w) := by
        have := h.1; omega
      rw [e1, e2] at hr
      exact ⟨1, i * p, i * p + (p + w), hr, by omega, rfl, by ring⟩

/-- **The count of starts of `lem:cell-blocks` from the common corner of the cells.**  Source and mate
in the cell setting (every positive component of span at least `p` has span `p + w`): if the entry
`L(g, y)` of the proper board at every cell `[g, y]` is the same nonzero `κ` on both boards, the
numbers of starts at every position `i` in the two reads together agree.  The paired sum of the two
readings of the corners is common (`lem:paired`). -/
theorem cellBlocksCount_of_corner {r p w : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) (hw0 : 0 < Prof.span P₁) (hp0 : 0 < p) (hwp : w < p)
    (hc₁ : ∀ A B, IsPosComp (profRows P₁, profCols P₁) A B → p ≤ B - A → B = A + (p + w))
    (hc₂ : ∀ A B, IsPosComp (profRows P₂, profCols P₂) A B → p ≤ B - A → B = A + (p + w))
    (κ : LambdaField) (hκ0 : κ ≠ 0)
    (hκ₁ : ∀ g y, IsPosComp (profRows P₁, profCols P₁) g y → y = g + (p + w) →
      Operators.ext (Prof.properPaddedInverse P₁) g y = κ)
    (hκ₂ : ∀ g y, IsPosComp (profRows P₂, profCols P₂) g y → y = g + (p + w) →
      Operators.ext (Prof.properPaddedInverse P₂) g y = κ) :
    CellBlocksCount P₁ P₂ p w := by
  classical
  intro i
  have hm : Prof.span P₂ = Prof.span P₁ := by
    have h1 := span_eq_of_cellSchur_eq P₁.isConnectedSkew_cells P₂.isConnectedSkew_cells
      (by rw [cellSchur_cells, cellSchur_cells]; exact hS)
    rw [Prof.span_cells (P := P₁), Prof.span_cells (P := P₂)] at h1
    exact h1.symm
  have hsum := pairedSumAt_of_profiles hS hm hw0 p (p + w) i
  unfold PairedSumAt at hsum
  have h0 := congrFun (congrFun hsum 0) (Fin.last (p + w))
  simp only [Matrix.add_apply, Operators.blk, Matrix.of_apply, Fin.val_zero, add_zero,
    Fin.val_last] at h0
  have hp : p ≤ p + w := by omega
  rw [entry_plain P₂ hp0 hp hc₂ κ hκ₂, entry_turn P₂ hp0 hp hc₂ κ hκ₂, entry_plain P₁ hp0 hp hc₁ κ hκ₁,
    entry_turn P₁ hp0 hp hc₁ κ hκ₁] at h0
  have key : ∀ (a b : Prop) [Decidable a] [Decidable b],
      (if a then κ else 0) + (if b then κ else 0) =
        κ * (((if a then 1 else 0) + (if b then 1 else 0) : ℕ) : LambdaField) := by
    intro a b _ _
    split_ifs <;> simp <;> ring
  rw [key, key] at h0
  rw [startCount_eq_ite P₁ hp0 hwp hc₁ i, startCount_eq_ite P₂ hp0 hwp hc₂ i]
  exact (Nat.cast_injective (R := LambdaField) (mul_left_cancel₀ hκ0 h0)).symm

end SkewRestorationClock.Cell
