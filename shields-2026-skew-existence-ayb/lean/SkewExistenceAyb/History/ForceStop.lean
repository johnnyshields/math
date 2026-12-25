/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.ClosingColumn.Order

/-!
# `lem:force-stop`: the column equations, and reduction to one row

The conclusion of the lemma is that a free head has no right gain: its column differences `c_y`
vanish on the rows `0 < y ≤ c`.  From the growth rule, `eq:nested-intervals` and `eq:column-sum` on
`eq:column-direction`, the least nonzero row is `A_q`; so the conclusion is the vanishing of the
single response `c_{A_q}`, and holds with no further hypothesis when `q > c`.
-/

namespace SkewExistenceAyb.History

open Finset SkewExistenceAyb.Slab SkewExistenceAyb.LastColumn SkewExistenceAyb.ClosingColumn

variable {K : Type*} [Field K] [CharZero K]

/-- **No free right gain**: the column differences vanish on the rows `0 < y ≤ c`. -/
def NoFreeGain (c : ℕ) (w : ℕ → K) : Prop := ∀ y, 0 < y → y ≤ c → w y = 0

/-- **`lem:force-stop` reduces to the row `A_q`.** -/
theorem noFreeGain_iff_last_row (C : ColumnData) {Q : ℕ → ZMod C.b → K} {w : ℕ → K}
    (hQ : SlabLists C.b C.d C.c C.e Q)
    (hsucc : ∀ i ≤ C.k, IsSucc C.c C.e Q (C.t i) (C.t (i + 1))) (hw : NestedRows C w)
    (sums : ∀ J ∈ activeRows C.c w, (∀ y ∈ activeRows C.c w, J ≤ y) →
      ∀ N, J ≤ N → N < 2 * J → N < C.b → ColumnSumVanishes C.b C.c C.e N Q w) :
    NoFreeGain C.c w ↔ (0 < C.site C.q → w (C.site C.q) = 0) := by
  constructor
  · intro h pos
    exact h _ pos (Nat.sub_le _ _)
  · intro h y y0 yc
    by_contra hy
    have mem : y ∈ activeRows C.c w := mem_activeRows.2 ⟨⟨y0, yc⟩, hy⟩
    have ne : (activeRows C.c w).Nonempty := ⟨y, mem⟩
    have hJ := (activeRows C.c w).min'_mem ne
    have least := fun z hz => (activeRows C.c w).min'_le z hz
    have row := column_least hQ hsucc hw hJ least (sums _ hJ least)
    obtain ⟨⟨J0, -⟩, wJ⟩ := mem_activeRows.1 hJ
    rw [row.2.1] at J0 wJ
    exact wJ (h J0)

/-- A step past the width: no free right gain. -/
theorem noFreeGain_of_width_lt (C : ColumnData) {Q : ℕ → ZMod C.b → K} {w : ℕ → K}
    (hQ : SlabLists C.b C.d C.c C.e Q)
    (hsucc : ∀ i ≤ C.k, IsSucc C.c C.e Q (C.t i) (C.t (i + 1))) (hw : NestedRows C w)
    (sums : ∀ J ∈ activeRows C.c w, (∀ y ∈ activeRows C.c w, J ≤ y) →
      ∀ N, J ≤ N → N < 2 * J → N < C.b → ColumnSumVanishes C.b C.c C.e N Q w)
    (hq : C.c < C.q) : NoFreeGain C.c w := by
  refine (noFreeGain_iff_last_row C hQ hsucc hw sums).2 fun pos => ?_
  change 0 < C.c - C.c % C.q at pos
  rw [Nat.mod_eq_of_lt hq, Nat.sub_self] at pos
  exact absurd pos (lt_irrefl 0)

/-! ### The column equations of the lemma and its statement -/

/-- **The two end sums**: `Z_K` vanishes at the direction `h = -e` and at its reflection
`h = r - K + e`, `r = c - e`, for the sums `A_q ≤ K < A_q + q`, `K < b`. -/
def EndSums (C : ColumnData) (Q : ℕ → ZMod C.b → K) (w : ℕ → K) : Prop :=
  ∀ N, C.site C.q ≤ N → N < C.site C.q + C.q → N < C.b →
    closingSum Q w N ((-(C.e : ℤ) : ℤ) : ZMod C.b) = 0 ∧
      closingSum Q w N (((C.c : ℤ) - N : ℤ) : ZMod C.b) = 0

/-- **The quiet-row extension** at `t = c`, that is `h = r`: with `p' = N + r - b`, the sum `Z_N(r)`
vanishes when `p'` is negative or the row `p'` of the column is zero. -/
def QuietRow (C : ColumnData) (Q : ℕ → ZMod C.b → K) (w : ℕ → K) : Prop :=
  ∀ J ∈ activeRows C.c w, (∀ y ∈ activeRows C.c w, J ≤ y) →
    ∀ N, J ≤ N → N < 2 * J → N < C.b →
      (N + C.r < C.b ∨ w (N + C.r - C.b) = 0) → closingSum Q w N (C.r : ZMod C.b) = 0

/-- The hypotheses of `lem:force-stop` which are statements about the column lists: the lists and
the growth rule, `eq:nested-intervals` at the nonzero rows, `eq:column-sum` on
`eq:column-direction`, the two end sums and the quiet-row extension. -/
structure ColumnEquations (C : ColumnData) (Q : ℕ → ZMod C.b → K) (w : ℕ → K) : Prop where
  lists : SlabLists C.b C.d C.c C.e Q
  steps : ∀ i ≤ C.k, IsSucc C.c C.e Q (C.t i) (C.t (i + 1))
  nested : NestedRows C w
  sums : ∀ J ∈ activeRows C.c w, (∀ y ∈ activeRows C.c w, J ≤ y) →
    ∀ N, J ≤ N → N < 2 * J → N < C.b → ColumnSumVanishes C.b C.c C.e N Q w
  ends : EndSums C Q w
  quiet : QuietRow C Q w

/-- **The shape of `lem:force-stop`.**  `Comparisons` stands for the hypotheses on the words which
are not statements about the column lists: the direct windows, the ordered tests in their domains,
the proper conjugation and the raw restriction.  They are not defined here. -/
def ForceStopStatement (K : Type*) [Field K]
    (Comparisons : (C : ColumnData) → (ℕ → ZMod C.b → K) → (ℕ → K) → Prop) : Prop :=
  ∀ (C : ColumnData) (Q : ℕ → ZMod C.b → K) (w : ℕ → K),
    ColumnEquations C Q w → Comparisons C Q w → NoFreeGain C.c w

/-- The statement follows from the vanishing of the single row `A_q`. -/
theorem forceStopStatement_of_last_row
    (Comparisons : (C : ColumnData) → (ℕ → ZMod C.b → K) → (ℕ → K) → Prop)
    (last : ∀ (C : ColumnData) (Q : ℕ → ZMod C.b → K) (w : ℕ → K),
      ColumnEquations C Q w → Comparisons C Q w → 0 < C.site C.q → w (C.site C.q) = 0) :
    ForceStopStatement K Comparisons := fun C Q w E h =>
  (noFreeGain_iff_last_row C E.lists E.steps E.nested E.sums).2 (last C Q w E h)

omit [CharZero K] in
/-- With the zero column, every equation on the column holds on any lists of the growth rule. -/
theorem columnEquations_zero (C : ColumnData) {Q : ℕ → ZMod C.b → K}
    (lists : SlabLists C.b C.d C.c C.e Q)
    (steps : ∀ i ≤ C.k, IsSucc C.c C.e Q (C.t i) (C.t (i + 1))) :
    ColumnEquations C Q 0 := by
  have z : ∀ N s, closingSum Q (0 : ℕ → K) N s = 0 := fun N s => by simp [closingSum]
  refine ⟨lists, steps, fun x hx => absurd rfl (mem_activeRows.1 hx).2,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => z _ _, fun _ _ _ _ => ⟨z _ _, z _ _⟩,
    fun _ _ _ _ _ _ _ _ => z _ _⟩

end SkewExistenceAyb.History
