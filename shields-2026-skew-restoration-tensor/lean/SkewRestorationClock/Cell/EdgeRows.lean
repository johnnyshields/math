/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/EdgeRows.lean (dependency closure of the cell admission)
import SkewRestorationClock.Cell.FreeEdgeBoard

/-!
# `eq:edge` in the rows `1, …, w` of the receiving window

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`lem:free-stop`): "The sender's before-cut and the receiver's no-later-input positive rows suffice,
even on the stopping edge."

`Operators.edge_block` needs the receiving window of the board to have no input beyond it, for every
row of the window (`EdgeCuts.row`).  At a head that starts a cell the first row of the window has
inputs beyond it, but the rows `1, …, w` do not.  `EdgeCutsW` keeps the two other fields and asks
`row` only for the rows `1, …, w` of the window; `edge_block_row` is `edge_block` in those rows
(`RowEq`: equality of all entries off the first row).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open PowerSeries Matrix SkewRestorationClock.Operators Finset

variable {K : Type*} [Field K] {m : ℕ}

/-- Two square matrices agree in every row but the first. -/
def RowEq {ℓ : ℕ} (X Y : Matrix (Fin ℓ) (Fin ℓ) K) : Prop :=
  ∀ i : Fin ℓ, (i : ℕ) ≠ 0 → ∀ j, X i j = Y i j

theorem RowEq.refl' {ℓ : ℕ} (X : Matrix (Fin ℓ) (Fin ℓ) K) : RowEq X X := fun _ _ _ => rfl

theorem RowEq.symm' {ℓ : ℕ} {X Y : Matrix (Fin ℓ) (Fin ℓ) K} (h : RowEq X Y) : RowEq Y X :=
  fun i hi j => (h i hi j).symm

theorem RowEq.trans' {ℓ : ℕ} {X Y Z : Matrix (Fin ℓ) (Fin ℓ) K} (h : RowEq X Y) (h' : RowEq Y Z) :
    RowEq X Z := fun i hi j => (h i hi j).trans (h' i hi j)

theorem RowEq.mul_right' {ℓ : ℕ} {X Y : Matrix (Fin ℓ) (Fin ℓ) K} (h : RowEq X Y)
    (Z : Matrix (Fin ℓ) (Fin ℓ) K) : RowEq (X * Z) (Y * Z) := fun i hi j => by
  simp only [Matrix.mul_apply, h i hi]

/-- **The block of a product through an intermediate window, in the rows `1, …, ℓ - 1`.** -/
theorem block_mul_row (X Y : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (a a' c ℓ : ℕ)
    (hc : c + ℓ ≤ m + 1)
    (h0 : ∀ i j : Fin ℓ, (i : ℕ) ≠ 0 → ∀ k, (k < c ∨ c + ℓ ≤ k) →
      ext X (a + i) k * ext Y k (a' + j) = 0) :
    RowEq (blk (X * Y) a a' ℓ) (blk X a c ℓ * blk Y c a' ℓ) := by
  intro i hi j
  simp only [blk, Matrix.of_apply, Matrix.mul_apply]
  rw [ext_mul]
  have hsub : Finset.Ico c (c + ℓ) ⊆ range (m + 1) := fun k hk => by
    simp only [mem_Ico] at hk; simp only [mem_range]; omega
  rw [← Finset.sum_subset hsub (fun k _ hk => by
    simp only [mem_Ico, not_and_or, not_le, not_lt] at hk
    exact h0 i j hi k (by omega))]
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left,
    ← Fin.sum_univ_eq_sum_range (fun k => ext X (a + i) (c + k) * ext Y (c + k) (a' + j)) ℓ]

section Edge

variable (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (u : K⟦X⟧) (s ℓ a : ℕ)

/-- The cuts of `eq:edge` with the row condition only for the rows `1, …, ℓ - 1` of the receiving
window. -/
structure EdgeCutsW : Prop where
  start : ∀ n, n < s → coeff n (drive P u s) = 0
  col : ∀ k l, a ≤ l → l < a + ℓ → k < a → ext P k l = 0
  row : ∀ i k, a + s + 1 ≤ i → i < a + s + ℓ → a + s + ℓ ≤ k → ext P i k = 0

variable {P u s ℓ a}

/-- `EdgeCuts` gives `EdgeCutsW`. -/
theorem EdgeCuts.toW (hc : EdgeCuts P u s ℓ a) : EdgeCutsW P u s ℓ a :=
  ⟨hc.start, hc.col, fun i k h1 h2 h3 => hc.row i k (by omega) h2 h3⟩

theorem blk_mulMat_mul_w (hc : EdgeCutsW P u s ℓ a) (g : K⟦X⟧) (hg : ∀ n, n < s → coeff n g = 0)
    (hw : a + s + ℓ ≤ m + 1) :
    blk (mulMat m g * P) (a + s) a ℓ = blk (mulMat m g) (a + s) a ℓ * blk P a a ℓ := by
  refine block_mul _ _ _ _ _ _ (by omega) fun i j k hk => ?_
  rcases hk with hk | hk
  · rw [hc.col k (a + j) (by omega) (by omega) hk, mul_zero]
  · rw [ext_mulMat]
    split_ifs with h
    · rw [hg _ (by omega), zero_mul]
    · rw [zero_mul]

theorem blk_mul_mulMat_row (hc : EdgeCutsW P u s ℓ a) (g : K⟦X⟧)
    (hg : ∀ n, n < s → coeff n g = 0) (hw : a + s + ℓ ≤ m + 1) :
    RowEq (blk (P * mulMat m g) (a + s) a ℓ)
      (blk P (a + s) (a + s) ℓ * blk (mulMat m g) (a + s) a ℓ) := by
  refine block_mul_row _ _ _ _ _ _ hw fun i j hi k hk => ?_
  rcases hk with hk | hk
  · rw [ext_mulMat (g := g) k (a + j)]
    split_ifs with h
    · rw [hg _ (by omega), mul_zero]
    · rw [mul_zero]
  · rw [hc.row (a + s + i) k (by omega) (by omega) hk, zero_mul]

theorem blk_mul_mulMat_mul_row (hc : EdgeCutsW P u s ℓ a) (g : K⟦X⟧)
    (hg : ∀ n, n < s → coeff n g = 0) (hw : a + s + ℓ ≤ m + 1) :
    RowEq (blk (P * mulMat m g * P) (a + s) a ℓ) (blk (P * mulMat m g) (a + s) a ℓ * blk P a a ℓ) := by
  refine block_mul_row _ _ _ _ _ _ (by omega) fun i j hi k hk => ?_
  rcases hk with hk | hk
  · rw [hc.col k (a + j) (by omega) (by omega) hk, mul_zero]
  · have : ext (P * mulMat m g) (a + s + i) k = 0 := by
      rw [ext_mul]
      refine Finset.sum_eq_zero fun l hl => ?_
      by_cases hl2 : a + s + ℓ ≤ l
      · rw [hc.row (a + s + i) l (by omega) (by omega) hl2, zero_mul]
      · rw [ext_mulMat (g := g) l k]
        split_ifs with h
        · rw [hg _ (by omega), mul_zero]
        · rw [mul_zero]
    rw [this, zero_mul]

theorem blk_mulMat_drive_w (hc : EdgeCutsW P u s ℓ a) (hw : a + s + ℓ ≤ m + 1) :
    blk (mulMat m (drive P u s)) (a + s) a ℓ = Zmat P u s ℓ :=
  blk_mulMat_shift s ℓ a _ hc.start hw

/-- **`eq:edge` in the rows `1, …, ℓ - 1` of the receiving window.** -/
theorem edge_block_row (hc : EdgeCutsW P u s ℓ a) (hw : a + s + ℓ ≤ m + 1) :
    RowEq (blk (mulMat m (drive P u s) * P - P * mulMat m (drive P u s) +
        P * mulMat m ((X : K⟦X⟧) ^ s * u) * (1 - P)) (a + s) a ℓ)
      (blk P (a + s) (a + s) ℓ * Tmat u ℓ * (1 - blk P a a ℓ) + Zmat P u s ℓ * blk P a a ℓ -
        blk P (a + s) (a + s) ℓ * Zmat P u s ℓ) := by
  have hf : ∀ n, n < s → coeff n ((X : K⟦X⟧) ^ s * u) = 0 := fun n hn => coeff_lt_shift_mul u s hn
  have hD : ∀ n, n < s → coeff n (drive P u s) = 0 := hc.start
  rw [Matrix.mul_sub, Matrix.mul_one, blk_add, blk_sub, blk_sub, blk_mulMat_mul_w hc _ hD hw,
    blk_mulMat_drive_w hc hw]
  have e2 := blk_mul_mulMat_row hc (drive P u s) hD hw
  have e3 := blk_mul_mulMat_row hc ((X : K⟦X⟧) ^ s * u) hf hw
  have e4 := blk_mul_mulMat_mul_row hc ((X : K⟦X⟧) ^ s * u) hf hw
  rw [blk_mulMat_drive_w hc hw] at e2
  rw [blk_mulMat_f u s ℓ a hw] at e3
  have e5 := e3.mul_right' (blk P a a ℓ)
  intro i hi j
  have hR : (blk P (a + s) (a + s) ℓ * Tmat u ℓ * (1 - blk P a a ℓ) + Zmat P u s ℓ * blk P a a ℓ -
        blk P (a + s) (a + s) ℓ * Zmat P u s ℓ) =
      (Zmat P u s ℓ * blk P a a ℓ - blk P (a + s) (a + s) ℓ * Zmat P u s ℓ) +
        (blk P (a + s) (a + s) ℓ * Tmat u ℓ -
          blk P (a + s) (a + s) ℓ * Tmat u ℓ * blk P a a ℓ) := by
    simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
    abel
  rw [hR]
  simp only [Matrix.add_apply, Matrix.sub_apply]
  rw [e2 i hi j, e3 i hi j, (e4 i hi j).trans (e5 i hi j)]

end Edge

end SkewRestorationClock.Cell
