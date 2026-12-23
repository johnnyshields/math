-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/WholeSign/ShiftHeights.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/WholeSign/ShiftHeights.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/WholeSign/ShiftHeights.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.WholeSign.ShiftSignCol

/-!
# The height form of the shift signs

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Whole-determinant noncancellation"
(`sec:whole-sign`, `lem:shift-sign`, the second equalities of `eq:shift-sign`).

With `H(u) = #{X > u} - #{Y > u}`, the exponents of the row and column clauses agree modulo two
with `H(w) - H(x - 1) + 1_{w ∈ Y}` and `H(y) - H(v - 1) + 1_{v ∈ X}`.

Sorry-free.
-/

namespace SkewRibbonPeriod

variable {k : ℕ}

/-- The source height `#{X > u} - #{Y > u}`. -/
def srcHeight (X Y : Fin k → ℤ) (u : ℤ) : ℤ :=
  ((Finset.univ.filter fun i => u < X i).card : ℤ) - (Finset.univ.filter fun j => u < Y j).card

theorem card_gt_pred (f : Fin k → ℤ) (b : ℤ) :
    (Finset.univ.filter fun i => b - 1 < f i).card = (Finset.univ.filter fun i => b ≤ f i).card := by
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  omega

theorem card_gt_split (f : Fin k → ℤ) {a b : ℤ} (hab : a < b) :
    (Finset.univ.filter fun i => a < f i).card
      = (Finset.univ.filter fun i => a < f i ∧ f i < b).card
        + (Finset.univ.filter fun i => b ≤ f i).card := by
  simp only [Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> omega

theorem card_ge_split (f : Fin k → ℤ) {a b : ℤ} (hab : a ≤ b) :
    (Finset.univ.filter fun i => a ≤ f i).card
      = (Finset.univ.filter fun i => a ≤ f i ∧ f i < b).card
        + (Finset.univ.filter fun i => b ≤ f i).card := by
  simp only [Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> omega

theorem card_ge_eq (f : Fin k → ℤ) (a : ℤ) :
    (Finset.univ.filter fun i => a ≤ f i).card
      = (Finset.univ.filter fun i => a < f i).card + (Finset.univ.filter fun i => f i = a).card := by
  simp only [Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> omega

/-- Row clause: `m - cnt + 1_{w ∈ Y} = H(w) - H(x - 1)`, hence the exponents agree mod two. -/
theorem row_height_form (X Y : Fin k → ℤ) {w x : ℤ} (hwx : w < x) :
    ((Finset.univ.filter fun i => w < X i ∧ X i < x).card : ℤ)
      - (Finset.univ.filter fun j => w ≤ Y j ∧ Y j < x).card
      + (Finset.univ.filter fun j => Y j = w).card
      = srcHeight X Y w - srcHeight X Y (x - 1) := by
  unfold srcHeight
  have h1 := card_gt_split X hwx
  have h2 := card_gt_pred X x
  have h3 := card_ge_split Y hwx.le
  have h4 := card_ge_eq Y w
  have h5 := card_gt_pred Y x
  omega

/-- Column clause: `#(Y ∩ (y, v)) + #(X ∩ (y, v])` is `H(y) - H(v - 1) + 1_{v ∈ X}` up to the
parity of `2 · #(Y ∩ (y, v))`. -/
theorem col_height_form (X Y : Fin k → ℤ) {y v : ℤ} (hyv : y < v) :
    ((Finset.univ.filter fun j => y < Y j ∧ Y j < v).card : ℤ)
      + (Finset.univ.filter fun i => y < X i ∧ X i ≤ v).card
      = srcHeight X Y y - srcHeight X Y (v - 1)
        + (Finset.univ.filter fun i => X i = v).card
        + 2 * (Finset.univ.filter fun j => y < Y j ∧ Y j < v).card := by
  unfold srcHeight
  have h1 := card_gt_split Y hyv
  have h2 := card_gt_pred Y v
  have h3 := card_ge_split X (a := y + 1) (b := v + 1) (by omega)
  have h4 := card_gt_pred X (y + 1)
  have h5 := card_gt_pred X (v + 1)
  have h6 : (Finset.univ.filter fun i => y < X i ∧ X i ≤ v)
      = (Finset.univ.filter fun i => y + 1 ≤ X i ∧ X i < v + 1) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have h7 := card_gt_split X hyv
  have h8 := card_gt_pred X v
  have h9 := card_ge_eq X v
  have h10 : (Finset.univ.filter fun i => y < X i ∧ X i ≤ v)
      = (Finset.univ.filter fun i => y < X i ∧ X i < v) ∪ (Finset.univ.filter fun i => X i = v) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
  have h11 : Disjoint (Finset.univ.filter fun i => y < X i ∧ X i < v)
      (Finset.univ.filter fun i => X i = v) := by
    rw [Finset.disjoint_filter]; intro i _ h e; omega
  rw [h10, Finset.card_union_of_disjoint h11] at *
  omega

end SkewRibbonPeriod
