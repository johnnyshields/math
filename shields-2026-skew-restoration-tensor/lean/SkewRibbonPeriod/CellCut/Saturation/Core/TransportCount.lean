-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/CellCut/Saturation/Core/TransportCount.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/CellCut/Saturation/Core/TransportCount.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/CellCut/Saturation/Core/TransportCount.lean (dependency closure of the cell admission)
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# The counting step of unit transport

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Integral cuts with a cell-only proper
interior" (`app:cell-cut`, `thm:cell-cut`), the argument preceding `eq:physical-unit-transport`:
if the degrees `D_t = s - c_t` of the `m = g - f` live cuts were not all equal, the maximal degree
`D_*` would occur on fewer than `m` of them, the least-cost diagonal at that degree would have a
coefficient between one and `m - 1` in `∑ N_t`, and `m ∣ ∑ N_t` forces every degree to be `D_*`.

Here the coefficient of the chosen monomial in the cut `N_t` is `ε = ±1` when `D_t = D_*` and `0`
when `D_t < D_*` (a lower-degree cut carries no monomial of degree `D_*`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open Finset

/-- **Counting step of unit transport.**  If the coefficient of the least-cost diagonal at the
maximal degree is `ε = ±1` on the cuts attaining that degree and `0` elsewhere, and `m` divides the
total over the `m` live cuts, every live cut attains the maximal degree. -/
theorem degrees_constant_of_dvd {ι : Type*} (S : Finset ι) (m : ℕ) (hm : S.card = m)
    (hne : S.Nonempty) (D : ι → ℕ) (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (hdiv : (m : ℤ) ∣ ∑ t ∈ S, (if D t = S.sup' hne D then ε else 0)) :
    ∀ t ∈ S, D t = S.sup' hne D := by
  classical
  have hsum : ∑ t ∈ S, (if D t = S.sup' hne D then ε else 0) =
      ((S.filter (fun t => D t = S.sup' hne D)).card : ℤ) * ε := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hsum] at hdiv
  have hcard : (S.filter (fun t => D t = S.sup' hne D)).card = m := by
    have hle : (S.filter (fun t => D t = S.sup' hne D)).card ≤ m :=
      hm ▸ Finset.card_filter_le _ _
    have hpos : 0 < (S.filter (fun t => D t = S.sup' hne D)).card := by
      obtain ⟨t, ht, hmax⟩ := Finset.exists_mem_eq_sup' hne D
      exact Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, hmax.symm⟩⟩
    have hd : (m : ℤ) ∣ ((S.filter (fun t => D t = S.sup' hne D)).card : ℤ) := by
      rcases hε with rfl | rfl
      · simpa using hdiv
      · simpa using hdiv
    have := Int.le_of_dvd (by exact_mod_cast hpos) hd
    omega
  intro t ht
  by_contra hne'
  have hsub : S.filter (fun t => D t = S.sup' hne D) ⊂ S :=
    Finset.filter_ssubset.mpr ⟨t, ht, hne'⟩
  have := Finset.card_lt_card hsub
  omega

/-- The number of common betas in the window `[t, L + t)`. -/
def windowCount (Z : Finset ℤ) (L : ℕ) (t : ℤ) : ℕ :=
  (Z.filter (fun z => t ≤ z ∧ z < L + t)).card

/-- Sliding the window by one adds `L + t` and removes `t`. -/
theorem windowCount_succ (Z : Finset ℤ) {L : ℕ} (hL : 1 ≤ L) (t : ℤ) :
    (windowCount Z L (t + 1) : ℤ) = windowCount Z L t + (if L + t ∈ Z then 1 else 0) -
      (if t ∈ Z then 1 else 0) := by
  classical
  unfold windowCount
  have h1 : Z.filter (fun z => t ≤ z ∧ z < L + t) =
      (Z.filter (fun z => t + 1 ≤ z ∧ z < L + t)) ∪ (Z.filter (fun z => z = t)) := by
    ext z; simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hz, h1, h2⟩
      by_cases h : z = t
      · exact Or.inr ⟨hz, h⟩
      · exact Or.inl ⟨hz, by omega, h2⟩
    · rintro (⟨hz, h1, h2⟩ | ⟨hz, h⟩)
      · exact ⟨hz, by omega, h2⟩
      · exact ⟨hz, by omega, by omega⟩
  have h2 : Z.filter (fun z => t + 1 ≤ z ∧ z < L + (t + 1)) =
      (Z.filter (fun z => t + 1 ≤ z ∧ z < L + t)) ∪ (Z.filter (fun z => z = L + t)) := by
    ext z; simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hz, h1, h2⟩
      by_cases h : z = L + t
      · exact Or.inr ⟨hz, h⟩
      · exact Or.inl ⟨hz, h1, by omega⟩
    · rintro (⟨hz, h1, h2⟩ | ⟨hz, h⟩)
      · exact ⟨hz, h1, by omega⟩
      · exact ⟨hz, by omega, by omega⟩
  have d1 : Disjoint (Z.filter (fun z => t + 1 ≤ z ∧ z < L + t)) (Z.filter (fun z => z = t)) := by
    rw [Finset.disjoint_filter]; intro z _ h; omega
  have d2 : Disjoint (Z.filter (fun z => t + 1 ≤ z ∧ z < L + t))
      (Z.filter (fun z => z = L + t)) := by
    rw [Finset.disjoint_filter]; intro z _ h; omega
  rw [h1, h2, Finset.card_union_of_disjoint d1, Finset.card_union_of_disjoint d2]
  have c1 : (Z.filter (fun z => z = t)).card = if t ∈ Z then 1 else 0 := by
    rw [Finset.filter_eq' Z t]; split_ifs <;> simp
  have c2 : (Z.filter (fun z => z = L + t)).card = if (L : ℤ) + t ∈ Z then 1 else 0 := by
    rw [Finset.filter_eq' Z ((L : ℤ) + t)]; split_ifs <;> simp
  rw [c1, c2]
  push_cast
  split_ifs <;> omega

/-- **Unit transport from constant window count** (`eq:physical-unit-transport`): if the number of
common betas in the window is the same for every cut `f < t ≤ g`, then the common betas are
`L`-periodic at every `f < e < g`. -/
theorem unit_transport_of_constant (Z : Finset ℤ) {L : ℕ} (hL : 1 ≤ L) {f g : ℤ}
    (hc : ∀ t, f < t → t ≤ g → windowCount Z L t = windowCount Z L (f + 1)) (e : ℤ) (hfe : f < e)
    (heg : e < g) : L + e ∈ Z ↔ e ∈ Z := by
  have h1 := hc e hfe (by omega)
  have h2 := hc (e + 1) (by omega) (by omega)
  have := windowCount_succ Z hL e
  rw [h2, h1] at this
  by_cases a : (L : ℤ) + e ∈ Z <;> by_cases b : e ∈ Z <;> simp only [a, b, ite_true, ite_false] at this ⊢ <;> simp <;> omega

end SkewRibbonPeriod
