/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Slab.PositionedRow

/-!
# Refining the interior of a head and of the open slab (`subsec:refine-column`)

`RefineData.internal_vanish`: a difference `Δ i j` vanishes at `0 < i ≤ j < c` and at
`c < i ≤ j < b`, by induction along the steps of the growth rule.  At a step `D → D'` the corners
`j = i + c mod D` go to `D'` by `lem:positioned-row` at the sites of `eq:internal-sites`, directly
and turned; the entries further from the diagonal go to `D'` by hypothesis
(`eq:nested-intervals`).  The inputs are collected in `RefineData`.
-/

namespace SkewExistenceAyb.ClosingInternal

open SkewExistenceAyb.Slab

variable {K : Type*} [Field K] [CharZero K] {b d c e D D' : ℕ}

/-- The entries strictly inside the head `[0, c]` or in the open slab `(c, b)`. -/
def Internal (b c : ℕ) (i j : ℤ) : Prop := (0 < i ∧ i ≤ j ∧ j < c) ∨ ((c : ℤ) < i ∧ i ≤ j ∧ j < b)

/-- The internal support is on starts in `D` and columns of phase `c` modulo `D`. -/
def OnGrid (b c : ℕ) (Δ : ℤ → ℤ → K) (D : ℕ) : Prop :=
  ∀ i j, Internal b c i j → Δ i j ≠ 0 → (D : ℤ) ∣ i ∧ (D : ℤ) ∣ c - j

/-- The difference turned about `m / 2`: `m = c` for the head, `m = b + c` for the open slab. -/
def turned (m : ℕ) (Δ : ℤ → ℤ → K) (i j : ℤ) : K := Δ (m - j) (m - i)

/-- The sites of `eq:internal-sites` in one period: the multiples of `D` in `(0, b)` other than
`c - (c mod D)`. -/
abbrev Site (b c D : ℕ) : Type := {x : ℕ // 0 < x ∧ x < b ∧ D ∣ x ∧ x ≠ c - c % D}

/-- A site, its copy turned about the head, and its copy turned about the slab. -/
abbrev Sites (b c D : ℕ) : Type := Site b c D ⊕ Site b c D ⊕ Site b c D

/-- The column of a member of the family. -/
def column {b c D : ℕ} : Sites b c D → ℕ := Sum.elim (·.1) (Sum.elim (·.1) (·.1))

/-- The responses `c_j = Δ_{x+j, x+ρ}`, `ρ = c mod D`, of the difference and of its two turns. -/
def response (b c D : ℕ) (Δ : ℤ → ℤ → K) : Sites b c D → ℕ → K :=
  Sum.elim (fun x j => Δ (x.1 + j) (x.1 + (c % D : ℕ)))
    (Sum.elim (fun x j => turned c Δ (x.1 + j) (x.1 + (c % D : ℕ)))
      fun x j => turned (b + c) Δ (x.1 + j) (x.1 + (c % D : ℕ)))

/-- The column of a site is off the exceptional class. -/
theorem column_ne_zero {b c D : ℕ} (cb : c < b) (y : Sites b c D) :
    (((c : ℤ) - (c % D : ℕ) - column y : ℤ) : ZMod b) ≠ 0 := by
  have ρc : c % D ≤ c := Nat.mod_le _ _
  have key : ∀ y : Site b c D, (((c : ℤ) - (c % D : ℕ) - y.1 : ℤ) : ZMod b) ≠ 0 := by
    intro y z
    obtain ⟨y0, yb, -, ya⟩ := y.2
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at z
    have := Int.eq_zero_of_abs_lt_dvd z (abs_lt.2 ⟨by omega, by omega⟩)
    omega
  rcases y with y | y | y <;> exact key y

/-- The inputs of the refinement for a difference `Δ` with lists `Q`.

* `base`: the support on the leading period.
* `nested`: entries further from the diagonal than the corner are already on the next grid
  (`eq:nested-intervals`).
* `rows`: the ordered subtractions `eq:positioned-row` for the sites and their two turns. -/
structure RefineData [NeZero b] (d c e : ℕ) (Δ : ℤ → ℤ → K) (Q : ℕ → ZMod b → K) : Prop where
  cb : c < b
  lists : SlabLists b d c e Q
  growth : SlabStep b d c e Q b
  base : OnGrid b c Δ d
  nested : ∀ D D', SlabStep b d c e Q D → IsSucc c e Q D D' → D < b → OnGrid b c Δ D →
    ∀ i j, Internal b c i j → i + (c % D : ℕ) < j → Δ i j ≠ 0 →
      (D' : ℤ) ∣ i ∧ (D' : ℤ) ∣ c - j
  rows : ∀ D D', SlabStep b d c e Q D → IsSucc c e Q D D' → D < b → OnGrid b c Δ D →
    RowEquations c e D D' Q (column (b := b) (c := c) (D := D)) (response b c D Δ)

namespace RefineData

variable [NeZero b] {Δ : ℤ → ℤ → K} {Q : ℕ → ZMod b → K}

/-- **Refinement at one source.** -/
theorem refine (h : RefineData d c e Δ Q) (hD : SlabStep b d c e Q D)
    (hs : IsSucc c e Q D D') (grid : OnGrid b c Δ D) : OnGrid b c Δ D' := by
  intro i j hij ne
  obtain ⟨Di, Dj⟩ := grid i j hij ne
  have i0 : 0 < i := by unfold Internal at hij; omega
  have ij : i ≤ j := by unfold Internal at hij; omega
  have ib : i < b := by have := h.cb; unfold Internal at hij; omega
  have Db : D < b := by have := Int.le_of_dvd i0 Di; omega
  have D0 : 0 < D := Nat.pos_of_ne_zero fun q => by
    rw [q, Nat.cast_zero, zero_dvd_iff] at Di
    omega
  set ρ := c % D with hρ
  have ρD : ρ < D := Nat.mod_lt _ D0
  have ρc : ρ ≤ c := Nat.mod_le _ _
  have Dρ : (D : ℤ) ∣ (c : ℤ) - ρ := by
    rw [← Nat.cast_sub ρc]
    exact Int.natCast_dvd_natCast.2 (Nat.dvd_sub_mod c)
  have corner : i + ρ ≤ j := by
    by_contra lt
    have : (D : ℤ) ∣ i + ρ - j := by
      have e1 : i + (ρ : ℤ) - j = ((c : ℤ) - j) + i - ((c : ℤ) - ρ) := by ring
      rw [e1]
      exact dvd_sub (dvd_add Dj Di) Dρ
    have := Int.le_of_dvd (by omega) this
    omega
  rcases corner.lt_or_eq with far | near
  · exact h.nested D D' hD hs Db grid i j hij far ne
  have row := positioned_row h.lists hD hs (h.rows D D' hD hs Db grid)
  obtain ⟨x, rfl⟩ : ∃ x : ℕ, i = x := ⟨i.toNat, by omega⟩
  have Dx : D ∣ x := Int.natCast_dvd_natCast.1 Di
  have slab : (c : ℤ) < x → j < b := fun q => by unfold Internal at hij; omega
  have head : (x : ℤ) < c → j < c := fun q => by unfold Internal at hij; omega
  have xc : x ≠ c := by unfold Internal at hij; omega
  have xa : x ≠ c - ρ := by
    intro q
    rcases lt_or_gt_of_ne xc with lt | gt
    · have := head (by omega)
      omega
    · omega
  refine ⟨?_, ?_⟩
  · refine Int.natCast_dvd_natCast.2 (row.2 (.inl ⟨x, by omega, by omega, Dx, xa⟩) ?_)
    change Δ (x + (0 : ℕ)) (x + (ρ : ℕ)) ≠ 0
    rwa [Nat.cast_zero, add_zero, near]
  -- the turned site, about the head or about the slab
  rcases lt_or_gt_of_ne xc with lt | gt
  · have jc := head (by omega)
    obtain ⟨y, hy⟩ : ∃ y : ℕ, (c : ℤ) - j = y := ⟨((c : ℤ) - j).toNat, by omega⟩
    have Dy : D ∣ y := Int.natCast_dvd_natCast.1 (hy ▸ Dj)
    have yb : y < b := by have := h.cb; unfold Internal at hij; omega
    rw [hy]
    refine Int.natCast_dvd_natCast.2 (row.2 (.inr (.inl ⟨y, by omega, yb, Dy, by omega⟩)) ?_)
    change Δ (c - (y + (ρ : ℕ))) (c - (y + (0 : ℕ))) ≠ 0
    have e1 : (c : ℤ) - (y + (ρ : ℕ)) = x := by omega
    have e2 : (c : ℤ) - (y + (0 : ℕ)) = j := by push_cast; omega
    rwa [e1, e2]
  · have jb := slab (by omega)
    obtain ⟨y, hy⟩ : ∃ y : ℕ, (b : ℤ) + c - j = y := ⟨((b : ℤ) + c - j).toNat, by omega⟩
    have Db' : (D : ℤ) ∣ b := Int.natCast_dvd_natCast.2 (hD.dvd h.lists.d_dvd).2
    have Dy : D ∣ y := Int.natCast_dvd_natCast.1 (by
      rw [← hy, add_sub_assoc]
      exact dvd_add Db' Dj)
    have D'y := row.2 (.inr (.inr ⟨y, by omega, by omega, Dy, by omega⟩)) (by
      change Δ (((b + c : ℕ) : ℤ) - (y + (ρ : ℕ))) (((b + c : ℕ) : ℤ) - (y + (0 : ℕ))) ≠ 0
      have e1 : ((b + c : ℕ) : ℤ) - (y + (ρ : ℕ)) = x := by omega
      have e2 : ((b + c : ℕ) : ℤ) - (y + (0 : ℕ)) = j := by push_cast; omega
      rwa [e1, e2])
    have D'b : (D' : ℤ) ∣ b := Int.natCast_dvd_natCast.2 hs.dvd_b
    have e3 : (c : ℤ) - j = y - b := by omega
    rw [e3]
    exact dvd_sub (Int.natCast_dvd_natCast.2 D'y) D'b

theorem onGrid_step (h : RefineData d c e Δ Q) (hD : SlabStep b d c e Q D) :
    OnGrid b c Δ D := by
  induction hD with
  | base => exact h.base
  | succ hD hs ih => exact h.refine hD hs ih

/-- **The internal comparisons.**  Once the growth reaches `b`, the difference vanishes at
`0 < i ≤ j < c` and at `c < i ≤ j < b`. -/
theorem internal_vanish (h : RefineData d c e Δ Q) {i j : ℤ}
    (hij : Internal b c i j) : Δ i j = 0 := by
  by_contra ne
  have bi := (h.onGrid_step h.growth i j hij ne).1
  have i0 : 0 < i := by unfold Internal at hij; omega
  have ib : i < b := by have := h.cb; unfold Internal at hij; omega
  have := Int.le_of_dvd i0 bi
  omega

end RefineData

end SkewExistenceAyb.ClosingInternal
