-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Contacts/Leading/ExtSets.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Contacts.Leading.Assembly

/-!
# The anchor lists of the column-extension system

Formalizes `shields-2026-skew-ribbon-period.tex`, section "An alternative geometric realization
of the scalar" (`app:alternative`, `lem:column-extension`).

The vector `R_ext` annihilates every row of `E` on the columns of `E` together with a column `v`,
normalized at the global column `0`.  Adding a fresh row `ρ₀` whose equation is not imposed makes
it the contact vector of a label system with `τ = 0`.  Its anchor rows are `X \ {v}` and its anchor
columns are `Y \ {0}`, with `v` added when `v` is not a row of `X`.

Sorry-free.
-/

namespace SkewRibbonPeriod

namespace Contacts

open Finset

variable {X Y ZE ZF : Finset ℤ} {m t v : ℤ}

/-- The anchor columns of the column-extension system. -/
def extC (X Y : Finset ℤ) (v : ℤ) : Finset ℤ :=
  if v ∈ X then Y.erase 0 else insert v (Y.erase 0)

theorem Heights.zero_mem (H : Heights X Y m) (hm : 1 ≤ m) : 0 ∈ Y := by
  by_contra h0
  have hp := H.pos 1 le_rfl hm
  have e1 : cnt X 1 = X.card := by
    unfold cnt
    rw [Finset.filter_true_of_mem]
    intro y hy
    exact (H.X_sub y hy).1
  have e2 : cnt Y 1 = Y.card := by
    unfold cnt
    rw [Finset.filter_true_of_mem]
    intro y hy
    have := (H.Y_sub y hy).1
    have : y ≠ 0 := fun e => h0 (e ▸ hy)
    omega
  have := H.card_eq
  omega

theorem Heights.top_mem (H : Heights X Y m) (hm : 1 ≤ m) : m ∈ X := by
  by_contra h0
  have hp := H.pos m hm le_rfl
  have e1 : cnt X m = 0 := by
    unfold cnt
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro y hy
    have := (H.X_sub y hy).2
    have : y ≠ m := fun e => h0 (e ▸ hy)
    omega
  omega

/-- The hypotheses of `lem:column-extension`: the pair `(E, F)` on one core with the contact
`(m, t)`, a column `v` with `t < v ≤ m` that is not a column of either diagram. -/
structure ExtStanding (X Y ZE ZF : Finset ℤ) (m t v : ℤ) : Prop where
  S : StandingF X Y ZE ZF m m t
  tv : t < v
  vm : v ≤ m
  hvY : v ∉ Y
  hvE : v ∉ ZE
  hvF : v ∉ ZF

section Anchors

variable {ρ0 : ℤ}

theorem ext_rows (dXY : Disjoint X Y) (dEX : Disjoint ZE X) (dEY : Disjoint ZE Y)
    (h0Y : 0 ∈ Y) (hvY : v ∉ Y) (hvE : v ∉ ZE) (hv0 : v ≠ 0)
    (hρX : ρ0 ∉ X) (hρY : ρ0 ∉ Y) (hρE : ρ0 ∉ ZE) (hρv : ρ0 ≠ v) :
    anchorRows (insert ρ0 (X ∪ ZE)) (insert v (Y ∪ ZE)) ρ0 0 = X.erase v := by
  ext a
  have hEX := Finset.disjoint_left.mp dEX
  have hEY := Finset.disjoint_left.mp dEY
  have hXY := Finset.disjoint_left.mp dXY
  have hYX : ∀ ⦃a : ℤ⦄, a ∈ Y → a ∉ X := fun a h1 h2 => hXY h2 h1
  rw [mem_anchorRows, mem_nonanchor]
  simp only [mem_insert, mem_union, mem_erase]
  by_cases haX : a ∈ X <;> by_cases haY : a ∈ Y <;> by_cases haE : a ∈ ZE <;>
    by_cases hav : a = v <;> by_cases haρ : a = ρ0 <;> by_cases ha0 : a = 0 <;>
    simp_all [hEX, hEY, hXY, hYX]

theorem ext_cols (dXY : Disjoint X Y) (dEX : Disjoint ZE X) (dEY : Disjoint ZE Y)
    (h0Y : 0 ∈ Y) (hvY : v ∉ Y) (hvE : v ∉ ZE) (hv0 : v ≠ 0)
    (hρX : ρ0 ∉ X) (hρY : ρ0 ∉ Y) (hρE : ρ0 ∉ ZE) (hρv : ρ0 ≠ v) :
    anchorCols (insert ρ0 (X ∪ ZE)) (insert v (Y ∪ ZE)) ρ0 0 = extC X Y v := by
  ext a
  have hEX := Finset.disjoint_left.mp dEX
  have hEY := Finset.disjoint_left.mp dEY
  have hXY := Finset.disjoint_left.mp dXY
  have hYX : ∀ ⦃a : ℤ⦄, a ∈ Y → a ∉ X := fun a h1 h2 => hXY h2 h1
  rw [mem_anchorCols, mem_nonanchor]
  unfold extC
  simp only [mem_insert, mem_union, mem_erase]
  by_cases hvX : v ∈ X <;> by_cases haX : a ∈ X <;> by_cases haY : a ∈ Y <;>
    by_cases haE : a ∈ ZE <;> by_cases hav : a = v <;> by_cases haρ : a = ρ0 <;>
    by_cases ha0 : a = 0 <;> simp_all [hEX, hEY, hXY, hYX]

end Anchors

namespace ExtStanding

variable (S : ExtStanding X Y ZE ZF m t v)

include S in
theorem one_le_m : 1 ≤ m := by
  have := S.S.t0
  have := S.tv
  have := S.vm
  omega

include S in
theorem zero_mem' : 0 ∈ Y := S.S.H.zero_mem S.one_le_m

include S in
theorem zero_notin_X : 0 ∉ X := fun h => by have := (S.S.H.X_sub 0 h).1; omega

include S in
theorem zero_notin_C1 : 0 ∉ extC X Y v := by
  unfold extC
  have hv : v ≠ 0 := by have := S.S.t0; have := S.tv; omega
  split_ifs <;> simp [mem_insert, mem_erase, hv.symm]

include S in
theorem cnt_I1 (x : ℤ) : (cnt (X.erase v) x : ℤ) =
    cnt X x - (if v ∈ X ∧ x ≤ v then 1 else 0) := cnt_erase' v x

include S in
theorem cnt_C1 (x : ℤ) : (cnt (extC X Y v) x : ℤ) =
    cnt Y x - (if x ≤ 0 then 1 else 0) + (if v ∈ X then 0 else if x ≤ v then 1 else 0) := by
  have h0 := S.zero_mem'
  have e := cnt_erase' (S := Y) 0 x
  simp only [h0, true_and] at e
  unfold extC
  by_cases hv : v ∈ X
  · simp only [hv, ↓reduceIte]
    omega
  · have hn : v ∉ Y.erase 0 := fun h => S.hvY (mem_of_mem_erase h)
    simp only [hv, ↓reduceIte]
    rw [cnt_insert' hn]
    omega

include S in
theorem card_I1_C1 : (extC X Y v).card = (X.erase v).card := by
  have h0 := S.zero_mem'
  have hc := S.S.H.card_eq
  have hY : (Y.erase 0).card = Y.card - 1 := card_erase_of_mem h0
  have hYp := card_pos.mpr ⟨0, h0⟩
  unfold extC
  by_cases hv : v ∈ X
  · have hX : (X.erase v).card = X.card - 1 := card_erase_of_mem hv
    have hXp := card_pos.mpr ⟨v, hv⟩
    simp only [hv, ↓reduceIte]
    omega
  · have hn : v ∉ Y.erase 0 := fun h => S.hvY (mem_of_mem_erase h)
    simp only [hv, ↓reduceIte]
    rw [card_insert_of_notMem hn, Finset.erase_eq_of_notMem hv]
    omega

include S in
theorem feas_D1 : Feas (X.erase v) (extC X Y v) := by
  refine ⟨S.card_I1_C1, fun x => ?_⟩
  have e1 := S.cnt_I1 x
  have e2 := S.cnt_C1 x
  have hle := S.S.H.le x
  have hp : (1 ≤ x → x ≤ v → cnt Y x + 1 ≤ cnt X x) := fun h1 h2 =>
    S.S.H.pos x h1 (by have := S.vm; omega)
  have := S.S.t0
  have := S.tv
  show cnt (extC X Y v) x ≤ cnt (X.erase v) x
  split_ifs at e1 e2 <;> first | omega | (exfalso; tauto)

include S in
theorem feas_numA1 {z : ℤ} (h0 : 0 ≤ z) (hzv : z < v) (hz : z ∉ X.erase v) :
    Feas (numA (X.erase v) (extC X Y v) 0 z).1 (numA (X.erase v) (extC X Y v) 0 z).2 := by
  have hc := card_diff_numA S.zero_notin_C1 hz
  have hd := S.card_I1_C1
  refine ⟨by omega, fun x => ?_⟩
  have e := cnt_diff_numA S.zero_notin_C1 hz x
  have e1 := S.cnt_I1 x
  have e2 := S.cnt_C1 x
  have hle := S.S.H.le x
  have hp : (1 ≤ x → x ≤ v → z < x → cnt Y x + 1 ≤ cnt X x) := fun h1 h2 h3 =>
    S.S.H.pos x h1 (by have := S.vm; omega)
  have := S.S.t0
  have := S.tv
  show cnt (numA (X.erase v) (extC X Y v) 0 z).2 x ≤ cnt (numA (X.erase v) (extC X Y v) 0 z).1 x
  split_ifs at e e1 e2 <;> first | omega | (exfalso; tauto)

end ExtStanding

end Contacts

end SkewRibbonPeriod
