/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.LastColumn.Data
import SkewExistenceAyb.LastColumn.Weak
import SkewExistenceAyb.CoreA.WholeForce

/-!
# `app:forces`: the post rows of a weak mask and the statement of `lem:whole-force`

* `WeakMask.stopInverse`: the weak inverse through the last whole touched by `w`.
* `WeakMask.stopPostRow`: the row of `eq:post-row` of a gap.
* `stopPostRow_congr`: gaps agreeing through the stop have the same row.
* `ForceData`, `WholeForceStatement`: the data and the statement of `lem:whole-force`.

The statement is relative to a predicate `Setting` on the data.  It stands for the facts of
`app:forces` that tie the gaps and the unit to the column ratios (the lines of
`eq:ending-line`, the functional `eq:force-functional`, the widths and alignment of the openings);
they are not formalized, and the statement is not proved.
-/

namespace SkewExistenceAyb.LastColumn

open Finset Matrix SkewGluing
open PowerSeries (coeff)

namespace WeakMask

variable {n : ℕ} (W : WeakMask n)

/-- The weak inverse through the last whole touched by `w`, padded with zeros after the stop. -/
noncomputable def stopInverse (w : Fin (n + 1)) : Matrix (Fin (n + 1)) (Fin (n + 1)) HField :=
  (W.cut (W.stopFrom w) (W.stopFrom_spec w).2).inverse

/-- On the positions through the stop it is the weak inverse of the whole mask. -/
theorem stopInverse_apply {w x y : Fin (n + 1)} (hx : x ≤ W.stopFrom w)
    (hy : y ≤ W.stopFrom w) : W.stopInverse w x y = W.inverse x y :=
  W.inverse_cut _ _ x y hx hy

/-- It vanishes outside the stop. -/
theorem stopInverse_eq_zero {w x y : Fin (n + 1)} (h : ¬(x ≤ W.stopFrom w ∧ y ≤ W.stopFrom w)) :
    W.stopInverse w x y = 0 := by
  by_contra c
  have s := (W.cut (W.stopFrom w) (W.stopFrom_spec w).2).isPaddedInverse.support x y c
  exact h ⟨(mem_filter.1 s.1).2, (mem_filter.1 s.2).2⟩

/-- **The post row of a gap** (`eq:post-row`), `(e_w^T M_{1/u} - η e_0^T) L`. -/
noncomputable def stopPostRow (u : PowerSeries HField) (w : Fin (n + 1)) (η : HField) :
    Fin (n + 1) → HField :=
  postRow u (W.stopInverse w) w η

/-- **Gaps agreeing through the stop have the same post row.** -/
theorem stopPostRow_congr (W' : WeakMask n) (u : PowerSeries HField) (w : Fin (n + 1))
    (η : HField) (stop : W'.stopFrom w = W.stopFrom w)
    (hS : W'.S.filter (· ≤ W.stopFrom w) = W.S.filter (· ≤ W.stopFrom w))
    (hP : W'.P.filter (· ≤ W.stopFrom w) = W.P.filter (· ≤ W.stopFrom w)) :
    W'.stopPostRow u w η = W.stopPostRow u w η := by
  have congr : ∀ A B : WeakMask n, A.S = B.S → A.P = B.P → A.inverse = B.inverse := by
    intro A B h1 h2
    exact B.eq_inverse (h1 ▸ h2 ▸ A.isPaddedInverse)
  have e : W'.stopInverse w = W.stopInverse w := by
    refine congr _ _ ?_ ?_
    · change W'.S.filter (· ≤ W'.stopFrom w) = W.S.filter (· ≤ W.stopFrom w)
      rw [stop, hS]
    · change W'.P.filter (· ≤ W'.stopFrom w) = W.P.filter (· ≤ W.stopFrom w)
      rw [stop, hP]
  rw [stopPostRow, stopPostRow, e]

end WeakMask

/-- The data of `lem:whole-force`: the column data, the level `j` whose source is `D`, the fresh
distance `n`, the gaps `T_i` of the levels, the following slab, the unit and the column ratios. -/
structure ForceData (M : ℕ) where
  /-- The column data. -/
  data : ColumnData
  /-- The level of the last dividing source `D = t_j`. -/
  level : ℕ
  level_pos : 0 < level
  level_le : level ≤ data.k
  /-- The distance of the fresh position. -/
  dist : ℕ
  dist_pos : 0 < dist
  /-- The gaps `T_i`, started at their fresh positions. -/
  gap : ℕ → WeakMask M
  /-- The following slab `S`, started at its fresh position. -/
  slab : WeakMask M
  /-- The initial unit. -/
  unit : PowerSeries HField
  unit_head : coeff 0 unit = 1
  /-- The column ratios `α_w = c_{T+w} / c_T`. -/
  α : ℕ → HField
  α_zero : α 0 = 1

namespace ForceData

variable {M : ℕ} (F : ForceData M)

/-- The first source `D` of the statement. -/
def D : ℕ := F.data.t F.level

/-- Its immediate predecessor `z`. -/
def z : ℕ := F.data.t (F.level - 1)

/-- `a_i = R_i + n`. -/
def date (i : ℕ) : ℕ := F.data.rem (F.data.t i) + F.dist

/-- `a = a_j`. -/
def a : ℕ := F.date F.level

end ForceData

/-- **`lem:whole-force`**, for the data satisfying `Setting`.  Suppose `a = z`,
`0 < δ ≤ w < z`, `α_i = 0` for `0 < i < δ`, `∂_{h_y} α_w = 0` for `y ≥ z + δ`, and `w = δ` or
`w < δ + p` with `p < z` the last source dividing `δ`.  Then the rows of `eq:post-row` with
`η = α_w` agree for all forces. -/
def WholeForceStatement {M : ℕ} (Setting : ForceData M → Prop) : Prop :=
  ∀ F : ForceData M, Setting F → F.a = F.z → ∀ (δ : ℕ) (w : Fin (M + 1)),
    0 < δ → δ ≤ w.val → w.val < F.z →
    (∀ i, 0 < i → i < δ → F.α i = 0) →
    (∀ y : ℕ+, F.z + δ ≤ (y : ℕ) → dh y (F.α w.val) = 0) →
    (w.val = δ ∨ ∃ p, F.data.IsLastSource δ p ∧ p < F.z ∧ w.val < δ + p) →
    ∀ i, F.level ≤ i → i ≤ F.data.k →
      (F.gap i).stopPostRow F.unit w (F.α w.val) = F.slab.stopPostRow F.unit w (F.α w.val)

/-- The case of the statement with nothing to show: all gaps agree with the slab through the
stop. -/
theorem wholeForce_of_common_stop {M : ℕ} :
    WholeForceStatement (M := M) fun F => ∀ (w : Fin (M + 1)), ∀ i, F.level ≤ i → i ≤ F.data.k →
      (F.gap i).stopFrom w = F.slab.stopFrom w
        ∧ (F.gap i).S.filter (· ≤ F.slab.stopFrom w) = F.slab.S.filter (· ≤ F.slab.stopFrom w)
        ∧ (F.gap i).P.filter (· ≤ F.slab.stopFrom w) = F.slab.P.filter (· ≤ F.slab.stopFrom w) := by
  intro F h _ δ w _ _ _ _ _ _ i hi hik
  obtain ⟨h1, h2, h3⟩ := h w i hi hik
  exact F.slab.stopPostRow_congr (F.gap i) F.unit w _ h1 h2 h3

end SkewExistenceAyb.LastColumn
